# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh that hand a promise to a thread.

check_promised() {
    edit promised/src/main.rt 'promise.notify_all(&mut inside.flag);' 'std::slot::from_array([promise]);'
    fails promised "a child that doesn't keep the promise" exchange-closure-1 'goal returns'

    edit promised/src/main.rt 'specs.paying promise.debt account ≡ account_after' '⊤'
    fails promised "a child that doesn't say that it will" 'goal spawn-requires'

