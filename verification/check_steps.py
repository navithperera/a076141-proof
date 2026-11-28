"""Numerically check every identity and bound used in Stage 3 of the proof,
for all s-periodic n with bit length L <= LMAX and every admissible i.

Notation as in the paper: M = 2^s, g = M - 1, t = top s bits, u = bottom s bits,
nu = n mod 2^(L-s), R = n^2 mod 2^i, tu = a*M + b, E = u(n - 2^i) + g*R,
S = b*2^(L-s) + u(nu - 2^i) + g*R.
Usage: python3 check_steps.py [LMAX]   (default LMAX = 20, a few minutes)
"""
import sys

LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
checked = divisible = 0
for L in range(2, LMAX + 1):
    for s in range(1, L):
        M = 1 << s
        g = M - 1
        for u in range(1, M):
            # the s-periodic L-bit number with bottom block u
            n = sum(((u >> (k % s)) & 1) << k for k in range(L))
            if n < (1 << (L - 1)):
                continue  # top bit must be 1
            t = n >> (L - s)
            nu = n % (1 << (L - s))
            a, b = divmod(t * u, M)
            assert nu == n >> s                      # Lemma 4 consequence: nu = floor(n / 2^s)
            assert M * n + u == t * (1 << L) + n     # Lemma 5 (key identity)
            assert 0 <= a <= M - 2                   # bound on a
            for i in range(0, L - s):                # i + s <= L - 1
                R = (n * n) % (1 << i)
                E = u * (n - (1 << i)) + g * R
                S = b * (1 << (L - s)) + u * (nu - (1 << i)) + g * R
                assert E == a * (1 << L) + S         # Step B identity
                assert 0 <= S < (1 << (L + 1))       # Step B bound
                checked += 1
                if E % (1 << L) == 0:                # (E) needs 2^L | E
                    divisible += 1
                    e = E >> L
                    assert e - a in (0, 1)           # e is a or a + 1
                    if i >= 1:                       # (D) must fail
                        assert (g * e + t * u) % (1 << (i + s)) != 0
print(f"All Stage 3 checks passed: {checked} (n, s, i) cases, {divisible} with 2^L | E.")
