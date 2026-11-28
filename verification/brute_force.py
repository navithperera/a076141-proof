"""Directly check a(n) <= 1 (OEIS A076141) for all 1 <= n < 2^K.

a(n) = number of positions where the binary string of n occurs in the binary
string of n^2 (overlapping occurrences counted separately).
Usage: python3 brute_force.py [K]   (default K = 20, takes about a minute)
"""
import sys

K = int(sys.argv[1]) if len(sys.argv) > 1 else 20
with_copy = 0
for n in range(1, 1 << K):
    L = n.bit_length()
    sq = n * n
    mask = (1 << L) - 1
    hits = sum(1 for i in range(sq.bit_length() - L + 1) if (sq >> i) & mask == n)
    if hits > 1:
        raise SystemExit(f"COUNTEREXAMPLE: n = {n} occurs {hits} times in n^2")
    with_copy += hits
print(f"a(n) <= 1 for all 1 <= n < 2^{K}; {with_copy} values of n have exactly one copy.")
