# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# The cases of variants.sh for imports that give terms.

check_importing() {
    local source=importing/src/main.rt

    edit $source 'Room 50' 'Room (25 + 25)'
    proves importing 'an equal term'

    edit $source 'Room 50' 'Room 51'
    fails importing "another term in main's claim" '`main` has goals'

    edit $source 'Room N' 'Room (N + 1)'
    fails importing "another term in a method's contract" 'spare` has goals'

    edit $source '{ result ≡ left' '{ let N = used in result ≡ left'
    proves importing "a clause that binds the generic's name"

