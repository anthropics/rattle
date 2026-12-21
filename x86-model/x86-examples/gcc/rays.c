// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
#include <threads.h>

float sqrtf(float);
int puts(const char *), printf(const char *, ...), fflush(void *);

enum { WIDTH = 80, HEIGHT = 36 };

static char image[HEIGHT][WIDTH + 1];
/* Printed in hex, so that a change in rounding shows even where the picture does not. */
static double sum[HEIGHT];

static float min(float a, float b) { return a < b ? a : b; }

/* Sets d[i] to the distance to the scene (a ball, a tilted ring and the floor) from the point
   that is t[i] along ray i of the row and then s towards the light. */
static void measure(float *restrict d, const float *t, float slope, float s) {
  for (int i = 0; i < WIDTH; i++) {
    float x = t[i] * (i - 35) / 115 - .6f * s;
    float y = 3 - t[i] * slope + .7f * s, z = t[i] - 9 - .38f * s;
    float u = .8f * y - .6f * z, v = .6f * y + .8f * z, r = sqrtf(x * x + v * v) - 2;
    float ring = sqrtf(r * r + u * u) - .35f, ball = sqrtf(x * x + y * y + z * z) - 1;
    d[i] = min(min(ring, ball), y + 2);
  }
}

/* Marches the rays of a row into the scene, then from where they end towards the light. */
static int render(void *argument) {
