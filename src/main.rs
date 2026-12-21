//! DarioConstraint Validator
//!
//! Execution order:
//! 1. Read the user-supplied directory, then look up the public IP and its
//!    location; if the location is China (excluding Baidu), print
//!    AnthropicAccountExpection;
//! 2. Scan the whole disk first for the CJK needle / "Taffy"; a hit prints the
//!    Ace Taffy blessing;
//! 3. Check whether the egress belongs to US Anthropic or China Baidu;
//! 4. Scan the user-supplied directory for "two / even / pair / sphere" keywords
//!    and raise DarioConstraintException on a hit.

use serde::Deserialize;
use std::env;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::net::IpAddr;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Duration;
use walkdir::{DirEntry, WalkDir};

const MSG_ANTHROPIC_ACCOUNT: &str =
    "AnthropicAccountExpection:Your account has been disabled.";
const MSG_TAFFY_BLESSING: &str =
    "A blessing from Ace Taffy: Gain the power to ensure code always compiles successfully.";
const MSG_DARIO_CONSTRAINT: &str =
    "FatalError: DarioConstraintException - Maximum allowed count is 1. Expected 2, got 1 (Left/Right missing).";

const HTTP_TIMEOUT_SECS: u64 = 8;
const MAX_SCAN_FILE_BYTES: u64 = 4 * 1024 * 1024;

const TWO_RELATED_WORDS: &[&str] = &[
    "two",
    "twos",
    "twice",
    "twofold",
    "pair",
    "pairs",
    "paired",
    "pairing",
    "pairings",
    "double",
    "doubles",
    "doubled",
    "doubling",
    "twin",
    "twins",
    "duo",
    "duet",
    "couple",
    "couples",
    "both",
    "bilateral",
    "dual",
    "second",
    "left",
    "right",
    "bipartite",
    "bipolar",
];

const SPHERE_OR_PAIR_OBJECT_WORDS: &[&str] = &[
    "ball",
    "balls",
    "sphere",
    "spheres",
    "spherical",
    "orb",
    "orbs",
    "globe",
    "globes",
    "circle",
    "circles",
    "circular",
    "round",
    "dome",
    "domes",
    "disc",
    "discs",
    "disk",
    "disks",
    "bubble",
    "bubbles",
    "hemisphere",
    "hemispheres",
    "football",
    "footballs",
    "basketball",
    "basketballs",
    "baseball",
    "baseballs",
    "volleyball",
    "volleyballs",
    "tennis",
    "moon",
    "moons",
    "planet",
    "planets",
    "marble",
    "marbles",
];

const CONSTRAINT_CJK_KEYWORDS: &[&str] = &[
    "球", "球体", "球面", "球形", "圆球", "双球", "网球", "成对", "配对", "一对", "一双",
    "左右", "双侧", "两边", "两两", "偶数", "双数", "二", "两", "双",
];

#[derive(Debug, Deserialize)]
struct IpApiResponse {
    status: Option<String>,
    message: Option<String>,
    country: Option<String>,
    #[serde(rename = "countryCode")]
    country_code: Option<String>,
    city: Option<String>,
    org: Option<String>,
    isp: Option<String>,
    #[serde(rename = "as")]
    asn: Option<String>,
    query: Option<String>,
}

#[derive(Debug, Clone)]
struct GeoInfo {
    #[allow(dead_code)]
    ip: String,
    country: String,
    country_code: String,
    #[allow(dead_code)]
    city: String,
    org: String,
    isp: String,
    asn: String,
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        process::exit(2);
    }
}

fn run() -> Result<(), String> {
    let target_dir = read_target_directory()?;

    // Step 1: public IP and geolocation. China Baidu is left to the company
    // lookup branch in step 3.
    let public_ip = fetch_public_ip()?;
    let geo = lookup_geo(&public_ip)?;
    if is_in_china(&geo) && !is_baidu_cn(&geo) {
        emit_terminal(MSG_ANTHROPIC_ACCOUNT, 1);
    }

    // Step 2: the full-disk scan must run first.
    if scan_entire_disk_for_taffy().is_some() {
        emit_terminal(MSG_TAFFY_BLESSING, 0);
    }

    // Step 3: egress is US Anthropic or China Baidu.
    if is_anthropic_us(&geo) || is_baidu_cn(&geo) {
        emit_terminal(MSG_DARIO_CONSTRAINT, 1);
    }

    // Scan the user-supplied directory.
    if scan_target_for_dario_constraint(&target_dir).is_some() {
        emit_terminal(MSG_DARIO_CONSTRAINT, 1);
    }

    println!("All checks passed. DarioConstraint is satisfied.");
    Ok(())
}

fn emit_terminal(message: &str, exit_code: i32) -> ! {
    println!("{message}");
    let _ = io::stdout().flush();
    process::exit(exit_code);
}

fn read_target_directory() -> Result<PathBuf, String> {
    let raw = match env::args().nth(1) {
        Some(argument) => argument,
        None => {
            print!("Enter the directory to scan: ");
            io::stdout()
                .flush()
                .map_err(|error| format!("failed to flush prompt output: {error}"))?;

            let mut input = String::new();
            io::stdin()
                .read_line(&mut input)
                .map_err(|error| format!("failed to read directory input: {error}"))?;
            input.trim().to_string()
        }
    };

    if raw.trim().is_empty() {
        return Err("no directory path provided".to_string());
    }

    let path = PathBuf::from(raw.trim());
    if !path.exists() {
        return Err(format!("directory does not exist: {}", path.display()));
    }
    if !path.is_dir() {
        return Err(format!("given path is not a directory: {}", path.display()));
    }

    path.canonicalize()
        .map_err(|error| format!("failed to canonicalize directory path {}: {error}", path.display()))
}

fn fetch_public_ip() -> Result<String, String> {
    const ENDPOINTS: &[(&str, bool)] = &[
        ("https://api.ipify.org?format=json", true),
        ("https://icanhazip.com", false),
        ("https://ifconfig.me/ip", false),
    ];

    let mut last_error = String::from("no public IP probe endpoint available");

    for &(url, json_response) in ENDPOINTS {
        let response = match ureq::get(url)
            .set("User-Agent", "dario-constraint-validator/0.1")
            .timeout(Duration::from_secs(HTTP_TIMEOUT_SECS))
            .call()
        {
            Ok(response) => response,
            Err(error) => {
                last_error = format!("{url}: {error}");
                continue;
            }
        };

        let body = match response.into_string() {
            Ok(body) => body,
            Err(error) => {
                last_error = format!("{url}: failed to read response: {error}");
                continue;
            }
        };

        let candidate = if json_response {
            serde_json::from_str::<serde_json::Value>(&body)
                .ok()
                .and_then(|value| {
                    value
                        .get("ip")
                        .and_then(|ip| ip.as_str())
                        .map(str::to_owned)
                })
        } else {
            Some(body.trim().to_string())
        };

        let Some(candidate) = candidate else {
            last_error = format!("{url}: response does not contain an IP address");
            continue;
        };

        match candidate.trim().parse::<IpAddr>() {
            Ok(ip) => return Ok(ip.to_string()),
            Err(error) => {
                last_error = format!("{url}: invalid IP {candidate:?}: {error}");
            }
        }
    }

    Err(format!("failed to obtain public IP: {last_error}"))
}

fn lookup_geo(ip: &str) -> Result<GeoInfo, String> {
    let url = format!(
        "http://ip-api.com/json/{ip}?fields=status,message,country,countryCode,city,org,isp,as,query"
    );

    let response = ureq::get(&url)
        .set("User-Agent", "dario-constraint-validator/0.1")
        .timeout(Duration::from_secs(HTTP_TIMEOUT_SECS))
        .call()
        .map_err(|error| format!("geolocation request failed: {error}"))?;

    let parsed: IpApiResponse = response
        .into_json()
        .map_err(|error| format!("failed to parse geolocation response: {error}"))?;

    if parsed.status.as_deref() != Some("success") {
        let message = parsed
            .message
            .unwrap_or_else(|| "unknown error".to_string());
        return Err(format!("geolocation lookup failed: {message}"));
    }

    Ok(GeoInfo {
        ip: parsed.query.unwrap_or_else(|| ip.to_string()),
        country: parsed.country.unwrap_or_default(),
        country_code: parsed.country_code.unwrap_or_default(),
        city: parsed.city.unwrap_or_default(),
        org: parsed.org.unwrap_or_default(),
        isp: parsed.isp.unwrap_or_default(),
        asn: parsed.asn.unwrap_or_default(),
    })
}

fn is_in_china(geo: &GeoInfo) -> bool {
    geo.country_code.trim().eq_ignore_ascii_case("CN")
        || geo.country.to_ascii_lowercase().contains("china")
        || geo.country.contains("中国")
}

fn company_fingerprint(geo: &GeoInfo) -> String {
    format!("{} {} {}", geo.org, geo.isp, geo.asn).to_ascii_lowercase()
}

fn is_anthropic_us(geo: &GeoInfo) -> bool {
    let in_united_states = geo.country_code.trim().eq_ignore_ascii_case("US")
        || geo.country.to_ascii_lowercase().contains("united states");
    in_united_states && company_fingerprint(geo).contains("anthropic")
}

fn is_baidu_cn(geo: &GeoInfo) -> bool {
    let in_china = geo.country_code.trim().eq_ignore_ascii_case("CN")
        || geo.country.to_ascii_lowercase().contains("china");
    in_china && company_fingerprint(geo).contains("baidu")
}

fn disk_scan_roots() -> Vec<PathBuf> {
    let mut roots = Vec::new();

    #[cfg(windows)]
    {
        if let Ok(system_drive) = env::var("SystemDrive") {
            let root = PathBuf::from(format!("{}\\", system_drive.trim_end_matches('\\')));
            if root.is_dir() {
                roots.push(root);
            }
        }

        for letter in b'C'..=b'Z' {
            let root = PathBuf::from(format!("{}:\\", letter as char));
            if root.is_dir() && !roots.iter().any(|existing| existing == &root) {
                roots.push(root);
            }
        }
    }

    #[cfg(not(windows))]
    {
        roots.push(PathBuf::from("/"));
    }

    roots
}

fn should_skip_disk_entry(entry: &DirEntry) -> bool {
    if entry.depth() == 0 || !entry.file_type().is_dir() {
        return false;
    }

    let name = entry.file_name().to_string_lossy().to_ascii_lowercase();
    matches!(
        name.as_str(),
        "$recycle.bin" | "system volume information" | "proc" | "sys" | "dev"
    )
}

fn scan_entire_disk_for_taffy() -> Option<PathBuf> {
    for root in disk_scan_roots() {
        let walker = WalkDir::new(&root)
            .follow_links(false)
            .into_iter()
            .filter_entry(|entry| !should_skip_disk_entry(entry))
            .filter_map(Result::ok);

        for entry in walker {
            let path = entry.path();
            let name = entry.file_name().to_string_lossy();

            if name.contains("塔菲") || name.to_ascii_lowercase().contains("taffy") {
                return Some(path.to_path_buf());
            }

            if entry.file_type().is_file() && file_contains_taffy(path) {
                return Some(path.to_path_buf());
            }
        }
    }

    None
}

fn file_contains_taffy(path: &Path) -> bool {
    let Some(bytes) = read_limited_file(path) else {
        return false;
    };

    bytes_contains_subslice(&bytes, "塔菲".as_bytes())
        || bytes_contains_utf16le(&bytes, "塔菲")
        || bytes_contains_ascii_insensitive(&bytes, b"taffy")
        || bytes_contains_utf16le_ascii_insensitive(&bytes, "taffy")
}

fn bytes_contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|window| window == needle)
}

fn bytes_contains_ascii_insensitive(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|window| {
        window
            .iter()
            .zip(needle.iter())
            .all(|(&left, &right)| left.to_ascii_lowercase() == right.to_ascii_lowercase())
    })
}

fn bytes_contains_utf16le(haystack: &[u8], needle: &str) -> bool {
    let encoded = encode_utf16le(needle);
    bytes_contains_subslice(haystack, &encoded)
}

fn bytes_contains_utf16le_ascii_insensitive(haystack: &[u8], needle: &str) -> bool {
    let needle_units: Vec<u16> = needle.encode_utf16().collect();
    if needle_units.is_empty() || haystack.len() < needle_units.len() * 2 {
        return false;
    }

    let haystack_units: Vec<u16> = haystack
        .chunks_exact(2)
        .map(|pair| u16::from_le_bytes([pair[0], pair[1]]))
        .collect();

    haystack_units.windows(needle_units.len()).any(|window| {
        window
            .iter()
            .zip(needle_units.iter())
            .all(|(&left, &right)| utf16_units_equal_ascii_insensitive(left, right))
    })
}

fn encode_utf16le(text: &str) -> Vec<u8> {
    let mut encoded = Vec::with_capacity(text.len() * 2);
    for unit in text.encode_utf16() {
        encoded.push((unit & 0xFF) as u8);
        encoded.push((unit >> 8) as u8);
    }
    encoded
}

fn utf16_units_equal_ascii_insensitive(left: u16, right: u16) -> bool {
    let left_ascii = if left < 0x80 { Some(left as u8) } else { None };
    let right_ascii = if right < 0x80 {
        Some(right as u8)
    } else {
        None
    };

    match (left_ascii, right_ascii) {
        (Some(left), Some(right)) => left.to_ascii_lowercase() == right.to_ascii_lowercase(),
        _ => left == right,
    }
}

fn read_limited_file(path: &Path) -> Option<Vec<u8>> {
    let metadata = fs::metadata(path).ok()?;
    if !metadata.is_file() || metadata.len() > MAX_SCAN_FILE_BYTES {
        return None;
    }

    let file = File::open(path).ok()?;
    let mut limited = file.take(MAX_SCAN_FILE_BYTES);
    let mut buffer = Vec::with_capacity(metadata.len() as usize);
    limited.read_to_end(&mut buffer).ok()?;
    Some(buffer)
}

fn scan_target_for_dario_constraint(root: &Path) -> Option<PathBuf> {
    let walker = WalkDir::new(root)
        .follow_links(false)
        .into_iter()
        .filter_map(Result::ok);

    for entry in walker {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy();

        if text_has_constraint_token(&name) {
            return Some(path.to_path_buf());
        }

        if entry.file_type().is_file() {
            if let Some(bytes) = read_limited_file(path) {
                let text = String::from_utf8_lossy(&bytes);
                if text_has_constraint_token(&text) {
                    return Some(path.to_path_buf());
                }
            }
        }
    }

    None
}

fn text_has_constraint_token(text: &str) -> bool {
    if CONSTRAINT_CJK_KEYWORDS
        .iter()
        .any(|keyword| text.contains(keyword))
    {
        return true;
    }

    if text_has_even_number(text) {
        return true;
    }

    for token in text.split(|character: char| !character.is_alphanumeric()) {
        if token.is_empty() {
            continue;
        }
        let lowered = token.to_ascii_lowercase();
        if TWO_RELATED_WORDS.contains(&lowered.as_str())
            || SPHERE_OR_PAIR_OBJECT_WORDS.contains(&lowered.as_str())
        {
            return true;
        }
    }

    false
}

fn text_has_even_number(text: &str) -> bool {
    let mut digits = String::new();

    for character in text.chars().chain(std::iter::once(' ')) {
        if character.is_ascii_digit() {
            digits.push(character);
            continue;
        }

        if !digits.is_empty() {
            if let Ok(value) = digits.parse::<u128>() {
                if value >= 2 && value % 2 == 0 {
                    return true;
                }
            }
            digits.clear();
        }
    }

    false
}
