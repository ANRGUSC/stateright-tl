"""Fail unless the crate compiles kernel.rs unconditionally, from its usual path."""
import re
import sys

source = open(sys.argv[1]).read()
source = re.sub(r"//[^\n]*", "", source)
items = re.findall(r"((?:#!?\[[^\]]*\]\s*)*)mod kernel;", source)
if len(items) != 1 or not re.fullmatch(r"(#\[allow\([\w:,\s]*\)\]\s*)?", items[0]):
    sys.exit("`mod kernel;` must appear once, with no attribute but allowed lints.")
