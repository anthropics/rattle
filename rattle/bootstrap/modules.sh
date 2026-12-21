# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Steps that run antt, each in a process of its own. The folder is a project named Build, and each module
# begins with the file that `imports` names.

export LC_ALL=C ANTT=${ANTT:-antt} JOBS=${JOBS:-8}

# define NAME TYPE [MODULE...]: makes the term on the standard input the value of a module.
define() {
  local name=$1 type=$2
  shift 2
  { cat "$imports"
    for module; do echo "from Build.$module use value as $module"; done
    printf 'abbrev pub value : %s\nvalue = ' "$type"; tr -d '\n'; echo
  } > "$name.new"
  mv "$name.new" "src/$name.antt"
  grep -qx "pub mod $name" src/Lib.antt || echo "pub mod $name" >> src/Lib.antt
}

# evaluate NAME TYPE [MODULE...]: prints the value of the term on the standard input to NAME.
evaluate() {
  if [ -e "$1" ]; then cat > /dev/null; return; fi
