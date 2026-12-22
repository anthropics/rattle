






    d[i] = min(min(ring, ball), y + 2);
    float ring = sqrtf(r * r + u * u) - .35f, ball = sqrtf(x * x + y * y + z * z) - 1;
    float shade = (dark[i] + 1) * (t[i] * slope < 4.9f ? 12 : 2 + 2 * tile);
    float u = .8f * y - .6f * z, v = .6f * y + .8f * z, r = sqrtf(x * x + v * v) - 2;
    float x = t[i] * (i - 35) / 115 - .6f * s;
    float y = 3 - t[i] * slope + .7f * s, z = t[i] - 9 - .38f * s;
    for (int i = 0; i < WIDTH; i++) dark[i] = min(dark[i], d[i] / min(s, .3f + s / 8) - 1);
    for (int i = 0; i < WIDTH; i++) t[i] += .85f * d[i];
    if (thrd_create(&threads[row], render, (void *)row) != thrd_success) return 1;
    if (thrd_join(threads[row], 0) != thrd_success || puts(image[row]) < 0) return 1;
    image[row][i] = " .'^:+icoxXNM"[shade > 0 ? (int)(shade + .9f) : 0];
    int tile = ((int)(t[i] * (i - 35) / 115 + 99) + (int)t[i]) & 1;
    measure(d, t, slope, 0);
    measure(d, t, slope, s);
    sum[row] += (double)t[i] + shade;
   that is t[i] along ray i of the row and then s towards the light. */
  double total = 0;
  float slope = (row + 4) / 55.f, t[WIDTH] = {0}, dark[WIDTH] = {0}, d[WIDTH];
  for (float s = .05f; s < 9; s *= 1.3f) {
  for (int i = 0; i < WIDTH; i++) {
  for (int i = 0; i < WIDTH; i++) {
  for (int step = 0; step < 99; step++) {
  for (long row = 0; row < HEIGHT; row++)
  for (long row = 0; row < HEIGHT; total += sum[row++])
  long row = (long)argument;
  return 0;
  return printf("%a\n", total) < 0 || fflush(0) != 0;
  thrd_t threads[HEIGHT];
  }
  }
  }
  }
#include <threads.h>
/* Marches the rays of a row into the scene, then from where they end towards the light. */
/* Printed in hex, so that a change in rounding shows even where the picture does not. */
/* Sets d[i] to the distance to the scene (a ball, a tilted ring and the floor) from the point
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
enum { WIDTH = 80, HEIGHT = 36 };
float sqrtf(float);
int main(void) {
int puts(const char *), printf(const char *, ...), fflush(void *);
static char image[HEIGHT][WIDTH + 1];
static double sum[HEIGHT];
static float min(float a, float b) { return a < b ? a : b; }
static int render(void *argument) {
static void measure(float *restrict d, const float *t, float slope, float s) {
}
}
}
