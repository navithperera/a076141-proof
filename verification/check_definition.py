"""Check that the arithmetic definition used in the Lean file,

    OccursAt L n i  :=  n^2 / 2^i % 2^L = n      (L = bit length of n),

agrees with plain substring search on binary strings, for every 1 <= n < N
and every starting position i.
Usage: python3 check_definition.py [N]   (default N = 8192)
"""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 8192
mismatches = 0
for n in range(1, N):
    L = n.bit_length()
    s, t = bin(n)[2:], bin(n * n)[2:]
    T = len(t)
    for i in range(2 * L + 3):
        arithmetic = (n * n >> i) % (1 << L) == n
        string = i + L <= T and t[T - i - L:T - i] == s
        mismatches += arithmetic != string
print(f"Definition mismatches for 1 <= n < {N}: {mismatches}")
assert mismatches == 0
