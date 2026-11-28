# OEIS A076141: `n` occurs at most once in the binary expansion of `n²`

**Theorem.** For every integer `n ≥ 1`, the binary representation of `n` occurs at most once as a block of consecutive bits in the binary representation of `n²`. In other words, `a(n) ≤ 1` for all `n`, where `a` is [OEIS A076141](https://oeis.org/A076141).

The OEIS entry asks *"is a(n) ≤ 1 for all n?"* and records a computer check for `n ≤ 10⁶`.

**Prior work.** This question was first settled by KitaKen1, who published a complete Lean 4 proof on 21 August 2026 ([KitaKen1/oeis-a076141-binary-word](https://github.com/KitaKen1/oeis-a076141-binary-word), developed with OpenAI Codex). The [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/76141.lean) project marked A076141 as solved on 16 September 2026, citing that proof. This repository gives an **independent** proof, found without knowledge of that work. Both proofs begin by showing that two occurrences force the binary word of `n` to be periodic; they differ in the final contradiction, and this formalization uses only Lean's core library (no Mathlib).

This repository contains:

- a short elementary proof ([`paper/A076141_proof.pdf`](paper/A076141_proof.pdf), LaTeX source alongside);
- a complete formal proof in Lean 4 ([`A076141.lean`](A076141.lean)), using only Lean's core library (no Mathlib), with no `sorry` and only Lean's three standard axioms;
- Python scripts that independently check the definition, the conjecture and every step of the argument.

> **Status:** Fully machine-checked in Lean 4 (no `sorry`, standard axioms only), but not yet reviewed by a mathematician. Shared as a student project, so I may not be able to respond to issues. Corrections are still welcome.

## Authorship and use of AI

The proof and its Lean formalization were produced by **Claude** (Anthropic's AI model) in a session directed by **Navith Perera**. Navith selected the problem area, guided the work, and is responsible for this repository. A simplification of the first lemma was suggested in a review by Gemini (Google). The Lean proof was checked by the Lean kernel, not by the AI.

## The idea in five lines

1. A copy of `n` at bit `i` means `n·2^i ≤ n²`, so `2^i ≤ n < 2^L` (`L` = bit length of `n`). Two copies therefore overlap, at bits `i` and `i + s` with `1 ≤ s ≤ L − 1`.
2. Overlapping copies force the bit string of `n` to repeat with period `s`. This gives `(2^s − 1)·n = t·2^L − u`, where `t` and `u` are the top and bottom `s`-bit blocks.
3. The two copies determine every bit of `n²` across a window, giving an exact formula for `n²`.
4. That formula yields an integer `e` with `e ∈ {a, a+1}`, where `t·u = a·2^s + b`, and also `2^(i+s) | (2^s − 1)·e + t·u`.
5. Both choices of `e` contradict the divisibility: one forces `2^s | a < 2^s`, the other forces the even number `2^i` to divide the odd number `2a + 1`.

## Checking the Lean proof

You need [elan](https://github.com/leanprover/elan) (Lean's version manager). The VS Code extension *Lean 4* installs it for you. Then:

```bash
lake build                          # compiles A076141.lean with the pinned Lean version (4.33.1)
lake env lean Check.lean            # prints the statement and the axioms used
```

Expected output of the second command:

```
A076141.a076141_le_one : ∀ (n : Nat),
  1 ≤ n → ∀ (i j : Nat), A076141.OccursAt (n.log2 + 1) n i → A076141.OccursAt (n.log2 + 1) n j → i = j
'A076141.a076141_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

GitHub Actions re-runs this check on every push (see `.github/workflows/lean.yml`).

**What to read.** Lean guarantees the proof of the theorem *as stated*. The two things a reader should check by hand are:

- the definition `OccursAt L n i := n ^ 2 / 2 ^ i % 2 ^ L = n` ("bits `i … i+L−1` of `n²` spell `n`"), and
- the final statement `a076141_le_one`, where `L = Nat.log2 n + 1` is the bit length of `n`.

`verification/check_definition.py` confirms that `OccursAt` agrees with ordinary substring search for every `n < 8192`.

## Numerical checks

```bash
python3 verification/check_definition.py   # OccursAt == substring search, n < 8192
python3 verification/brute_force.py 20     # a(n) <= 1 for all n < 2^20
python3 verification/check_steps.py 20     # every identity/bound of the proof, all periodic n with L <= 20
```

## Map from paper to Lean

| Paper | Lean |
| --- | --- |
| Lemma 1 (copies start below bit `L`) | `start_lt` |
| Lemma 2 (copy at bit 0 ⇒ `n = 1`) | `no_copy_at_zero` |
| Lemma 3 (no disjoint copies) | `no_disjoint_copies` |
| Lemma 4 (periodicity) | `periodic_of_two_copies` |
| Lemma 5 (key identity) | `key_identity` |
| Lemma 6 (window formula) | `window_of_two_copies` |
| Lemma 7 (bounds) | inside `no_overlapping_copies` |
| Section 4 (the contradiction) | `core_int` |
| Theorem 1 | `conjecture_true`, `a076141_le_one` |

## Citing

See [`CITATION.cff`](CITATION.cff).

## License

Code (`*.lean`, `*.py`, workflow files): MIT, see [`LICENSE`](LICENSE). Paper (`paper/`): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
