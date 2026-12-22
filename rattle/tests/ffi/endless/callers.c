

    frame[0] = 1;
    return descend() + frame[0];
    volatile char frame[20000];
// Copyright 2026 Anthropic PBC
// Its frame is large, so that it is C which passes the stack's limit.
// SPDX-License-Identifier: Apache-2.0
int descend(void);
int descend_in_c(void) {
}
