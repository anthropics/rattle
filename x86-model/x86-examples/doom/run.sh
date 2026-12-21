#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
cd "$(dirname "$0")" || exit
. ../common.sh
prepare
ln -sf pulseaudio/libpulsecommon-17.0.so "$root/usr/lib/x86_64-linux-gnu"
cd "$work/out"

# The game's first recording starts at byte 10629037. We keep a 13-byte header
# and 4 bytes of input per frame, and add an end mark.
frames=70 wad=$root/usr/share/games/doom/freedoom1.wad
{ tail -c +10629037 "$wad" | head -c $((13 + 4 * (frames + 1))); printf '\200'; } > demo.lmp

# Draws a frame at a quarter of its size, two rows per line. The file lists rows from the bottom.
draw() {
  od -An -v -tu1 -j54 -w960 "$1" | tac | awk '
    { for (i = 0; i < NF; i++) c[int(i / 12), (NR - 1) % 8 < 4, i % 3] += $(i + 1) / 16 }
    NR % 8 == 0 {
      for (x = 0; x < 80; x++)
        printf "\033[38;2;%d;%d;%d;48;2;%d;%d;%dm▀",
          c[x, 1, 2], c[x, 1, 1], c[x, 1, 0], c[x, 0, 2], c[x, 0, 1], c[x, 0, 0]
      print "\033[0m"
      split("", c)
    }'
}

