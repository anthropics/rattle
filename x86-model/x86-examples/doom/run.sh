





          c[x, 1, 2], c[x, 1, 1], c[x, 1, 0], c[x, 0, 2], c[x, 0, 1], c[x, 0, 0]
        printf "\033[38;2;%d;%d;%d;48;2;%d;%d;%dm▀",
      for (x = 0; x < 80; x++)
      print "\033[0m"
      split("", c)
    -config "$here/doom.cfg" -extraconfig "$here/doom.cfg" -timedemo demo >&2 2> messages
    [ -z "$newest" ] || { printf %b "${back:-}"; draw "$newest"; back='\033[25A'; }
    newest=$(find . -name '*.bmp' -size 192054c | sort | sed -n '1d; $p')
    NR % 8 == 0 {
    SDL_FRAMEBUFFER_ACCELERATION=0 SDL_NO_SIGNAL_HANDLERS=1"
    sleep 1
    { for (i = 0; i < NF; i++) c[int(i / 12), (NR - 1) % 8 < 4, i % 3] += $(i + 1) / 16 }
    }'
  done
  environment="HOME=. SDL_VIDEODRIVER=offscreen SDL_VIDEO_OFFSCREEN_SAVE_FRAMES=1
  od -An -v -tu1 -j54 -w960 "$1" | tac | awk '
  run "$root/usr/games/chocolate-doom" -iwad "$wad" -mmap -nosound -nogui -geometry 320x200 \
  while [ -t 1 ] && [ ! -s finished ]; do
# and 4 bytes of input per frame, and add an end mark.
# Copyright 2026 Anthropic PBC
# Draws a frame at a quarter of its size, two rows per line. The file lists rows from the bottom.
# Shows the newest complete frame until the game ends. The first is black.
# SPDX-License-Identifier: Apache-2.0
# The game ends a timed recording with status 255.
# The game's first recording starts at byte 10629037. We keep a 13-byte header
# The opening screen melt follows the clock, so only the frames after it count.
#!/bin/sh
. ../common.sh
cat ./?.bmp ./??.bmp | sha256sum | cat - finished | expect
cat messages
cd "$(dirname "$0")" || exit
cd "$work/out"
draw() {
echo "Open $here/play.html to watch the frames at full size."
echo "Starting Doom."
for frame in $(printf '%s\n' SDL_window* | tail -n $frames); do mv "$frame" $((n += 1)).bmp; done
frames=70 wad=$root/usr/share/games/doom/freedoom1.wad
ln -sf pulseaudio/libpulsecommon-17.0.so "$root/usr/lib/x86_64-linux-gnu"
n=0
play() {
prepare
watch() {
{ status play > finished; } | watch
{ tail -c +10629037 "$wad" | head -c $((13 + 4 * (frames + 1))); printf '\200'; } > demo.lmp
}
}
}
