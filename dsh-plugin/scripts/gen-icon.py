#!/usr/bin/env python3
"""把一张源图压成插件图标 icon.png。

插件图标有两道限制，这个脚本同时满足它们：

- DSH 插件清单接受 SVG / PNG / JPEG / WebP，单文件不超过 256 KiB；
- 市场索引 market/index.json 把图标写成 data URL，超过 32 KiB 会被拒绝。

32 KiB 的 data URL 意味着原始字节要在 24 KiB 以内，所以这里把图缩到 256 像素、
量化成 256 色调色板（保留 alpha），输出通常在 7 KiB 上下。

用法：
    python3 scripts/gen-icon.py <源图> [输出，默认 icon.png]

需要 Pillow（`python3 -c "import PIL"` 能导入即可）。
"""
from __future__ import annotations

import base64
import sys
from pathlib import Path

from PIL import Image

SIZE = 256
COLORS = 256
MAX_RAW_BYTES = 24 * 1024  # 32 KiB 的 base64 上限对应的原始字节数


def main(argv: list[str]) -> int:
    if not 1 <= len(argv) <= 2:
        print(__doc__.strip().splitlines()[-2].strip(), file=sys.stderr)
        return 2
    source = Path(argv[0])
    target = Path(argv[1]) if len(argv) == 2 else Path(__file__).resolve().parent.parent / "icon.png"

    image = Image.open(source).convert("RGBA").resize((SIZE, SIZE), Image.LANCZOS)
    # 调色板 + 抖动：这个 logo 的大色块本来就是平涂，抖动只影响橙色渐变那一条。
    palette = image.quantize(colors=COLORS, method=Image.FASTOCTREE, dither=Image.FLOYDSTEINBERG)
    palette.save(target, "PNG", optimize=True)

    raw = target.read_bytes()
    encoded = len(base64.b64encode(raw))
    print(f"{source} -> {target}（{SIZE}x{SIZE}，{len(raw)} 字节，data URL {encoded} 字节）")
    if len(raw) > MAX_RAW_BYTES:
        print(f"!! 原始字节超过 {MAX_RAW_BYTES}，市场索引的 32 KiB data URL 限制会被突破", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))