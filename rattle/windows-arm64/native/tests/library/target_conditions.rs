pub fn check() {
    assert!(cfg!(windows));
    assert!(cfg!(target_os = "windows"));
    assert!(cfg!(target_arch = "aarch64"));
    assert!(!cfg!(unix));
}
