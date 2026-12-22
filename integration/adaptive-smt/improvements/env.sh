# Source this in an environment where extraction/requirements.txt is installed.
# Lets the Rust `z3` crate link the exact libz3 that the pinned Python wheel ships.
_z3=$(python3 -c 'import os, z3; print(os.path.dirname(z3.__file__))')
export Z3_SYS_Z3_HEADER="$_z3/include/z3.h"
export Z3_LIBRARY_PATH_OVERRIDE="$_z3/lib"
export LD_LIBRARY_PATH="$_z3/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export RUSTFLAGS="-L $_z3/lib${RUSTFLAGS:+ $RUSTFLAGS}"
unset _z3
