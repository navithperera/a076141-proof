/-!
# OEIS A076141: a(n) ≤ 1 for all n (core Lean 4, no Mathlib)

`a(n)` = number of times the binary representation of `n` occurs in that of `n^2`.
OEIS asks: is `a(n) ≤ 1` for all `n`? This file proves YES: see `conjecture_true`
and `a076141_le_one` at the end. A human-readable version is in `paper/A076141_proof.pdf`;
each lemma there names the theorem it corresponds to here.

Conventions. `L` is the bit length of `n`, given by the hypotheses
`2^L ≤ 2*n` and `n < 2^L` (so `2^(L-1) ≤ n < 2^L` and `n > 0`).
Bits are counted from the least significant end, starting at 0.
"`n` occurs in `n^2` starting at bit `i`" is the arithmetic statement
`n^2 / 2^i % 2^L = n`. This is exactly the bit-string condition: bits `i .. i+L-1`
of `n^2` spell `n`, and since the top bit of `n` is 1 the copy really lies inside `n^2`.
-/

namespace A076141

/-- `n` (of bit length `L`) occurs in `n^2` starting at bit `i`. -/
def OccursAt (L n i : Nat) : Prop := n ^ 2 / 2 ^ i % 2 ^ L = n

/-! ## Basic facts -/

theorem pos_of_bitlen {L n : Nat} (hL : 2 ^ L ≤ 2 * n) : 0 < n := by
  have : 0 < 2 ^ L := Nat.two_pow_pos L
  omega

/-- A copy at bit `i` means `n * 2^i ≤ n^2`. -/
theorem mul_pow_le_sq {L n i : Nat} (h : OccursAt L n i) : n * 2 ^ i ≤ n ^ 2 := by
  unfold OccursAt at h
  have h1 : n ≤ n ^ 2 / 2 ^ i := by
    calc n = n ^ 2 / 2 ^ i % 2 ^ L := h.symm
      _ ≤ n ^ 2 / 2 ^ i := Nat.mod_le _ _
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mp h1

/-- Every copy starts at bit `i < L`: dividing `n * 2^i ≤ n^2` by `n` gives `2^i ≤ n < 2^L`. -/
theorem start_lt {L n i : Nat} (hL : 2 ^ L ≤ 2 * n) (hn : n < 2 ^ L)
    (h : OccursAt L n i) : i < L := by
  have hpos := pos_of_bitlen hL
  have h1 := mul_pow_le_sq h
  rw [Nat.pow_two, Nat.mul_comm n (2 ^ i)] at h1
  have h2 : 2 ^ i ≤ n := Nat.le_of_mul_le_mul_right h1 hpos
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h2 hn)

/-! ## Two copies cannot sit side by side without overlapping -/

theorem no_disjoint_copies {L n i j : Nat} (hL : 2 ^ L ≤ 2 * n) (hn : n < 2 ^ L)
    (_hi : OccursAt L n i) (hj : OccursAt L n j) (hij : i + L ≤ j) : False := by
  have := start_lt hL hn hj
  omega

/-! ## Overlapping copies force `n` to be periodic -/

/-- Two copies at bits `i` and `i + s` (with `s ≤ L`) force the bit string of `n` to have
period `s`: bits `s .. L-1` of `n` equal bits `0 .. L-s-1`. -/
theorem periodic_of_two_copies {L n i s : Nat} (hs : s ≤ L)
    (hi : OccursAt L n i) (hj : OccursAt L n (i + s)) :
    n / 2 ^ s % 2 ^ (L - s) = n % 2 ^ (L - s) := by
  unfold OccursAt at hi hj
  generalize hF : n ^ 2 / 2 ^ i = F at hi
  have hj' : F / 2 ^ s % 2 ^ L = n := by
    rw [← hF, Nat.div_div_eq_div_mul, ← Nat.pow_add]; exact hj
  have hsplit : 2 ^ L = 2 ^ s * 2 ^ (L - s) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdvd : 2 ^ (L - s) ∣ 2 ^ L := ⟨2 ^ s, by rw [hsplit, Nat.mul_comm]⟩
  calc n / 2 ^ s % 2 ^ (L - s)
      = F % 2 ^ L / 2 ^ s % 2 ^ (L - s) := by rw [hi]
    _ = F / 2 ^ s % 2 ^ (L - s) % 2 ^ (L - s) := by
        rw [hsplit, Nat.mod_mul_right_div_self]
    _ = F / 2 ^ s % 2 ^ (L - s) := Nat.mod_mod _ _
    _ = F / 2 ^ s % 2 ^ L % 2 ^ (L - s) := (Nat.mod_mod_of_dvd _ hdvd).symm
    _ = n % 2 ^ (L - s) := by rw [hj']

/-! ## The key identity `(2^s - 1) n = t 2^L - u` -/

/-- If `n` (with `n < 2^L`) has period `s`, then, writing `t = n / 2^(L-s)` (top `s` bits)
and `u = n % 2^s` (bottom `s` bits), we have `2^s * n + u = t * 2^L + n`,
i.e. `(2^s - 1) * n = t * 2^L - u`. -/
theorem key_identity {L n s : Nat} (hs : s ≤ L) (hn : n < 2 ^ L)
    (hper : n / 2 ^ s % 2 ^ (L - s) = n % 2 ^ (L - s)) :
    2 ^ s * n + n % 2 ^ s = n / 2 ^ (L - s) * 2 ^ L + n := by
  have hsplit : 2 ^ L = 2 ^ s * 2 ^ (L - s) := by
    rw [← Nat.pow_add]; congr 1; omega
  -- q = n / 2^s already has fewer than L - s bits
  have hq : n / 2 ^ s < 2 ^ (L - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← hsplit]; exact hn
  rw [Nat.mod_eq_of_lt hq] at hper
  -- n = q * 2^s + u   and   n = t * 2^(L-s) + q
  have e1 := Nat.div_add_mod n (2 ^ s)
  have e2 := Nat.div_add_mod n (2 ^ (L - s))
  rw [← hper] at e2
  -- 2^s n + u = 2^s (t 2^(L-s) + q) + u = t 2^L + (2^s q + u) = t 2^L + n
  calc 2 ^ s * n + n % 2 ^ s
      = 2 ^ s * (2 ^ (L - s) * (n / 2 ^ (L - s)) + n / 2 ^ s) + n % 2 ^ s := by
        rw [e2]
    _ = n / 2 ^ (L - s) * (2 ^ s * 2 ^ (L - s)) + (2 ^ s * (n / 2 ^ s) + n % 2 ^ s) := by
        rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ s * 2 ^ (L - s))]
    _ = n / 2 ^ (L - s) * 2 ^ L + n := by rw [← hsplit, e1]

/-- The window spelled by two overlapping copies: bits `i .. i+L+s-1` of `n^2`
read `2^s * n + u`, which by the key identity equals `t * 2^L + n`. -/
theorem window_of_two_copies {L n i s : Nat}
    (hi : OccursAt L n i) (hj : OccursAt L n (i + s)) (hs : s ≤ L) :
    n ^ 2 / 2 ^ i % 2 ^ (L + s) = 2 ^ s * n + n % 2 ^ s := by
  unfold OccursAt at hi hj
  generalize hF : n ^ 2 / 2 ^ i = F at hi
  have hj' : F / 2 ^ s % 2 ^ L = n := by
    rw [← hF, Nat.div_div_eq_div_mul, ← Nat.pow_add]; exact hj
  have hdvd : 2 ^ s ∣ 2 ^ L := Nat.pow_dvd_pow 2 hs
  -- F % 2^(s+L) = 2^s * (F / 2^s % 2^L) + F % 2^s
  have hmod : F % (2 ^ s * 2 ^ L) = 2 ^ s * (F / 2 ^ s % 2 ^ L) + F % 2 ^ s := by
    rw [Nat.mod_mul, Nat.add_comm]
  have hlow : F % 2 ^ s = n % 2 ^ s := by
    rw [← hi, Nat.mod_mod_of_dvd _ hdvd]
  rw [Nat.add_comm L s, Nat.pow_add, hmod, hj', hlow]

/-! ## The full proof

The rest of the file proves the conjecture. Outline:

* `no_copy_at_zero`: a copy at bit `0` forces `n = 1`.
* `core_int`: the arithmetic heart. For two overlapping copies at bits `i` and `i + s`
  (with `i ≥ 1`, `i + s ≤ L - 1`), the window identity produces an integer `e` with
  `2^L (e - a) = b·2^(L-s) + u(ν - 2^i) + (2^s-1) R ∈ [0, 2^(L+1))`, so `e - a ∈ {0, 1}`,
  and also `2^(i+s) ∣ (2^s - 1) e + t u`. Both cases are contradictory.
-/

/-- `2^k` is coprime to every odd number. -/
theorem coprime_two_pow_of_odd {m : Nat} (k : Nat) (h : m % 2 = 1) : Nat.Coprime (2 ^ k) m := by
  apply Nat.Coprime.pow_left
  unfold Nat.Coprime
  have h1 : Nat.gcd 2 m ∣ 2 := Nat.gcd_dvd_left 2 m
  have h2 : Nat.gcd 2 m ∣ m := Nat.gcd_dvd_right 2 m
  have h3 : Nat.gcd 2 m ≤ 2 := Nat.le_of_dvd (by decide) h1
  have h4 : 0 < Nat.gcd 2 m := Nat.gcd_pos_of_pos_left _ (by decide)
  rcases (by omega : Nat.gcd 2 m = 1 ∨ Nat.gcd 2 m = 2) with h5 | h5
  · exact h5
  · rw [h5] at h2
    obtain ⟨c, hc⟩ := h2
    omega

/-- A copy at bit `0` means `n^2 ≡ n (mod 2^L)`, which forces `n = 1`. -/
theorem no_copy_at_zero {L n : Nat} (hL : 2 ^ L ≤ 2 * n) (hn : n < 2 ^ L)
    (h : OccursAt L n 0) : n = 1 := by
  have hpos := pos_of_bitlen hL
  unfold OccursAt at h
  rw [Nat.pow_zero, Nat.div_one] at h
  have hd := Nat.div_add_mod (n ^ 2) (2 ^ L)
  rw [h] at hd
  -- n * (n - 1) = 2^L * q
  have hprod : n * (n - 1) = 2 ^ L * (n ^ 2 / 2 ^ L) := by
    have e1 : n * (n - 1) + n = n ^ 2 := by
      rw [Nat.pow_two, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self n)]
    omega
  have hdvd : 2 ^ L ∣ n * (n - 1) := ⟨_, hprod⟩
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · -- n even: then n - 1 is odd, so 2^L ∣ n, impossible
    have hodd : (n - 1) % 2 = 1 := by omega
    have : 2 ^ L ∣ n :=
      (coprime_two_pow_of_odd L hodd).dvd_of_dvd_mul_left (by rw [Nat.mul_comm]; exact hdvd)
    have := Nat.le_of_dvd hpos this
    omega
  · -- n odd: 2^L ∣ n - 1 < 2^L, so n - 1 = 0
    have : 2 ^ L ∣ n - 1 := (coprime_two_pow_of_odd L hpar).dvd_of_dvd_mul_left hdvd
    rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 this
      omega


/-! Small algebraic identities (each proved by `grind` from just the facts it needs). -/

theorem idE (n t u M X P A R : Int) (key : M * n + u = t * (M * X) + n)
    (win : n ^ 2 = P * (A * (M * X * M) + (M * n + u)) + R) :
    u * (n - P) + (M - 1) * R = (M * X) * (n * t - ((M - 1) * A + t) * P * M) := by grind

theorem idR1 (n t u M X P R a b ν e : Int) (hE : u * (n - P) + (M - 1) * R = (M * X) * e)
    (htu : t * u = M * a + b) (hn : n = X * t + ν) :
    (M * X) * (e - a) = b * X + u * (ν - P) + (M - 1) * R := by grind

theorem idR2 (n t u M X P Y A : Int) (key : M * n + u = t * (M * X) + n)
    (hY : M * X = P * M * Y) :
    (M - 1) * (n * t - ((M - 1) * A + t) * P * M) + t * u
      = P * M * (t ^ 2 * Y - (M - 1) * ((M - 1) * A + t)) := by grind

theorem idSum (M X P : Int) : (M - 1) * X + (M - 1) * (X - 1 - P) + (M - 1) * (P - 1)
    = 2 * (M * X) - 2 * M - 2 * X + 2 := by grind

theorem idSq (M : Int) : (M - 1) * (M - 1) = M * M - 2 * M + 1 := by grind
theorem idSq2 (M : Int) : (M - 1) * M = M * M - M := by grind

theorem idCase0 (M P a k : Int) (h : (M - 1) * a + M * a = P * M * k) :
    a = M * (2 * a - P * k) := by grind

theorem idCase1 (M P a b k : Int) (h : (M - 1) * (a + 1) + (M * a + b) = P * M * k) :
    b - a - 1 = M * (P * k - 2 * a - 1) := by grind

/-- The arithmetic heart of the proof, over `Int`.
Here `M = 2^s`, `X = 2^(L-s)` (so `M X = 2^L`), `P = 2^i`, `Y = 2^(L-i-s)`,
`t` = top block, `u` = bottom block, `ν = n mod 2^(L-s)`, `t u = a M + b`,
`A` = bits of `n^2` above the window, `R = n^2 mod 2^i`. -/
theorem core_int (n t u M X P P' Y A R a b ν : Int)
    (hM2 : 2 ≤ M) (hX : 1 ≤ X) (hP : P = 2 * P')
    (hu1 : 1 ≤ u) (huM : u ≤ M - 1) (ht1 : 1 ≤ t) (htM : t ≤ M - 1)
    (hb0 : 0 ≤ b) (hbM : b ≤ M - 1) (ha0 : 0 ≤ a)
    (hν1 : P ≤ ν) (hν2 : ν ≤ X - 1) (hR0 : 0 ≤ R) (hR1 : R ≤ P - 1)
    (key : M * n + u = t * (M * X) + n)
    (win : n ^ 2 = P * (A * (M * X * M) + (M * n + u)) + R)
    (htu : t * u = M * a + b)
    (hn : n = X * t + ν)
    (hY : M * X = P * M * Y) : False := by
  -- the integer e (it is E / 2^L in the written proof)
  have hE := idE n t u M X P A R key win
  have hR2 := idR2 n t u M X P Y A key hY
  generalize he : n * t - ((M - 1) * A + t) * P * M = e at hE hR2
  -- (R1): 2^L (e - a) = b X + u (ν - P) + (M - 1) R
  have hR1' := idR1 n t u M X P R a b ν e hE htu hn
  -- (R2): (M - 1) e + t u is a multiple of P M = 2^(i+s)
  generalize hk : t ^ 2 * Y - (M - 1) * ((M - 1) * A + t) = k at hR2
  -- bounds on the right-hand side of (R1)
  have n1 : 0 ≤ b * X := Int.mul_nonneg hb0 (by omega)
  have n2 : 0 ≤ u * (ν - P) := Int.mul_nonneg (by omega) (by omega)
  have n3 : 0 ≤ (M - 1) * R := Int.mul_nonneg (by omega) hR0
  have b1 : b * X ≤ (M - 1) * X := Int.mul_le_mul_of_nonneg_right hbM (by omega)
  have b2 : u * (ν - P) ≤ (M - 1) * (X - 1 - P) :=
    Int.mul_le_mul huM (by omega) (by omega) (by omega)
  have b3 : (M - 1) * R ≤ (M - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left hR1 (by omega)
  have bsum := idSum M X P
  have hMX : 2 ≤ M * X := by
    have := Int.mul_le_mul_of_nonneg_left hX (by omega : (0:Int) ≤ M); omega
  -- hence e - a ∈ {0, 1}
  have hd0 : 0 ≤ e - a := by
    apply Int.not_lt.mp; intro hlt
    have : (M * X) * (e - a) ≤ (M * X) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hd1 : e - a ≤ 1 := by
    apply Int.not_lt.mp; intro hlt
    have : (M * X) * 2 ≤ (M * X) * (e - a) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  -- t u ≤ (M - 1)^2
  have htu_le : t * u ≤ (M - 1) * (M - 1) := Int.mul_le_mul htM huM (by omega) (by omega)
  have htu_ge : 1 ≤ t * u := by
    have := Int.mul_le_mul ht1 hu1 (by decide) (by omega); omega
  have hMM := idSq M
  rcases (by omega : e - a = 0 ∨ e - a = 1) with hd | hd
  · -- Case e = a: then b = 0, so t u = a M, and M ∣ a, forcing a ≥ M: too big.
    have hb : b = 0 := by
      rw [hd, Int.mul_zero] at hR1'
      have : b ≤ b * X := by
        have := Int.mul_le_mul_of_nonneg_left hX hb0; omega
      omega
    subst hb
    have hea : e = a := by omega
    subst hea
    rw [htu] at hR2
    have hc : e = M * (2 * e - P * k) := idCase0 M P e k (by rw [Int.add_zero] at hR2; exact hR2)
    generalize hcd : 2 * e - P * k = c at hc
    have he1 : 1 ≤ e := by
      apply Int.not_lt.mp; intro hlt
      have : e = 0 := by omega
      subst this; omega
    have hc1 : 1 ≤ c := by
      apply Int.not_lt.mp; intro hlt
      have : M * c ≤ M * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have heM : M ≤ e := by
      have := Int.mul_le_mul_of_nonneg_left hc1 (by omega : (0:Int) ≤ M); omega
    have : M * M ≤ M * e := Int.mul_le_mul_of_nonneg_left heM (by omega)
    omega
  · -- Case e = a + 1: reducing mod M forces b = a + 1, then 2^i ∣ 2a + 1 with i ≥ 1.
    have hea : e = a + 1 := by omega
    subst hea
    rw [htu] at hR2
    have hlin : b - a - 1 = M * (P * k - 2 * a - 1) := idCase1 M P a b k hR2
    generalize hcd : P * k - 2 * a - 1 = c at hlin
    -- a ≤ M - 2
    have haM : a ≤ M - 2 := by
      apply Int.not_lt.mp; intro hlt
      have : M * (M - 1) ≤ M * a := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_comm M (M - 1)] at this
      have hMM2 := idSq2 M
      omega
    have hc0 : c = 0 := by
      rcases (by omega : c ≤ -1 ∨ c = 0 ∨ 1 ≤ c) with h | h | h
      · have : M * c ≤ M * (-1) := Int.mul_le_mul_of_nonneg_left h (by omega)
        omega
      · exact h
      · have : M * 1 ≤ M * c := Int.mul_le_mul_of_nonneg_left h (by omega)
        omega
    subst hc0
    -- P k = 2a + 1 with P even: impossible
    rw [hP, Int.mul_assoc] at hcd
    omega

/-- Two overlapping copies at bits `i ≥ 1` and `i + s` with `i + s + 1 ≤ L` are impossible. -/
theorem no_overlapping_copies {L n i s : Nat} (hL : 2 ^ L ≤ 2 * n) (hn : n < 2 ^ L)
    (hs1 : 1 ≤ s) (hi1 : 1 ≤ i) (hisL : i + s + 1 ≤ L)
    (hi : OccursAt L n i) (hj : OccursAt L n (i + s)) : False := by
  have hpos := pos_of_bitlen hL
  have hper := periodic_of_two_copies (by omega : s ≤ L) hi hj
  have key := key_identity (by omega : s ≤ L) hn hper
  have win := window_of_two_copies hi hj (by omega : s ≤ L)
  -- powers of two
  have hMX : 2 ^ L = 2 ^ s * 2 ^ (L - s) := by rw [← Nat.pow_add]; congr 1; omega
  have hLs : 2 ^ (L + s) = 2 ^ s * 2 ^ (L - s) * 2 ^ s := by
    rw [← hMX, ← Nat.pow_add]
  have hY : 2 ^ s * 2 ^ (L - s) = 2 ^ i * 2 ^ s * 2 ^ (L - i - s) := by
    rw [← hMX, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hP : 2 ^ i = 2 * 2 ^ (i - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hM2 : 2 ≤ 2 ^ s := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs1; simpa using this
  -- the decomposition n^2 = 2^i (A 2^(L+s) + (2^s n + u)) + R
  have hd1 := Nat.div_add_mod (n ^ 2) (2 ^ i)
  have hd2 := Nat.div_add_mod (n ^ 2 / 2 ^ i) (2 ^ (L + s))
  rw [win] at hd2
  have hwin : n ^ 2 = 2 ^ i * (n ^ 2 / 2 ^ i / 2 ^ (L + s) * 2 ^ (L + s)
      + (2 ^ s * n + n % 2 ^ s)) + n ^ 2 % 2 ^ i := by
    rw [Nat.mul_comm (n ^ 2 / 2 ^ i / 2 ^ (L + s)), hd2, hd1]
  generalize n ^ 2 / 2 ^ i / 2 ^ (L + s) = A at hwin
  rw [hLs] at hwin
  rw [hMX] at key
  -- the blocks
  have hdn := Nat.div_add_mod n (2 ^ (L - s))
  have hdtu := Nat.div_add_mod (n / 2 ^ (L - s) * (n % 2 ^ s)) (2 ^ s)
  -- ν = n mod 2^(L-s) = n / 2^s ≥ 2^i
  have hX0 : 0 < 2 ^ (L - s) := Nat.two_pow_pos _
  have hq : n / 2 ^ s < 2 ^ (L - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← hMX]; exact hn
  have hν : n % 2 ^ (L - s) = n / 2 ^ s := by rw [← hper, Nat.mod_eq_of_lt hq]
  have hν1 : 2 ^ i ≤ n / 2 ^ s := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos s)]
    have : 2 ^ (i + s + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hisL
    rw [Nat.pow_succ, Nat.pow_add] at this
    omega
  -- t bounds: 1 ≤ t ≤ 2^s - 1
  have ht1 : 1 ≤ n / 2 ^ (L - s) := by
    rw [Nat.le_div_iff_mul_le hX0, Nat.one_mul]
    have : 2 ^ (L - s + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at this
    omega
  have htM : n / 2 ^ (L - s) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul hX0, ← hMX]; exact hn
  -- u ≥ 1
  have hu1 : 1 ≤ n % 2 ^ s := by
    apply Nat.pos_of_ne_zero; intro hu0
    rw [hu0, Nat.add_zero] at key
    -- (2^s - 1) n = t 2^L, so 2^L ∣ n
    have h1 : (2 ^ s - 1) * n = n / 2 ^ (L - s) * 2 ^ L := by
      rw [Nat.sub_one_mul, hMX]; omega
    have hodd : (2 ^ s - 1) % 2 = 1 := by
      have : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      omega
    have : 2 ^ L ∣ n :=
      (coprime_two_pow_of_odd L hodd).dvd_of_dvd_mul_left ⟨_, by rw [h1, Nat.mul_comm]⟩
    have := Nat.le_of_dvd hpos this
    omega
  have huM : n % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
  have hbM := Nat.mod_lt (n / 2 ^ (L - s) * (n % 2 ^ s)) (Nat.two_pow_pos s)
  have hνM := Nat.mod_lt n hX0
  have hRM := Nat.mod_lt (n ^ 2) (Nat.two_pow_pos i)
  -- name everything and pass to the integer core
  generalize n / 2 ^ (L - s) = t at *
  generalize n % 2 ^ s = u at *
  generalize n ^ 2 % 2 ^ i = R at *
  generalize t * u / 2 ^ s = a at *
  generalize t * u % 2 ^ s = b at *
  generalize n % 2 ^ (L - s) = ν at *
  generalize 2 ^ (L - i - s) = Y at *
  generalize 2 ^ (i - 1) = P' at *
  generalize 2 ^ i = P at *
  generalize 2 ^ (L - s) = X at *
  generalize 2 ^ s = M at *
  apply core_int n t u M X P P' Y A R a b ν
    (by omega) (by omega) (by exact_mod_cast hP)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast key) (by exact_mod_cast hwin)
    (by exact_mod_cast hdtu.symm) (by exact_mod_cast hdn.symm)
    (by exact_mod_cast hY)

/-! ## The main theorem -/

/-- OEIS A076141 conjecture: `n` never occurs twice in `n^2`. -/
def Conjecture : Prop :=
  ∀ L n i j : Nat, 2 ^ L ≤ 2 * n → n < 2 ^ L →
    OccursAt L n i → OccursAt L n j → i = j

/-- **Theorem (A076141).** The binary representation of `n` occurs at most once
in the binary representation of `n^2`. -/
theorem conjecture_true : Conjecture := by
  intro L n i j hL hn hi hj
  have main : ∀ i j, i < j → OccursAt L n i → OccursAt L n j → False := by
    intro i j hij hi hj
    by_cases hd : i + L ≤ j
    · exact no_disjoint_copies hL hn hi hj hd
    · have hjL := start_lt hL hn hj
      have hi0 : i ≠ 0 := by
        intro h0; subst h0
        have h1 := no_copy_at_zero hL hn hi
        subst h1
        have : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hj' : OccursAt L n (i + (j - i)) := by
        rw [show i + (j - i) = j by omega]; exact hj
      exact no_overlapping_copies hL hn (by omega) (by omega) (by omega) hi hj'
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (main i j h hi hj).elim
  · exact h
  · exact (main j i h hj hi).elim

/-- The same theorem with the bit length computed from `n` (`Nat.log2 n + 1`), for `n ≥ 1`. -/
theorem a076141_le_one (n : Nat) (hn : 1 ≤ n) (i j : Nat)
    (hi : OccursAt (n.log2 + 1) n i) (hj : OccursAt (n.log2 + 1) n j) : i = j := by
  apply conjecture_true (n.log2 + 1) n i j _ Nat.lt_log2_self hi hj
  have := Nat.log2_self_le (by omega : n ≠ 0)
  rw [Nat.pow_succ]; omega

/-! ## Sanity checks of the definition -/

-- n = 5 = 101₂, n^2 = 25 = 11001₂: no copy at bit 0 (001) or bit 2 (110); copy at bit 1? (100) no
example : ¬ OccursAt 3 5 0 ∧ ¬ OccursAt 3 5 1 ∧ ¬ OccursAt 3 5 2 := by unfold OccursAt; decide
-- n = 4 = 100₂, n^2 = 16 = 10000₂: copy at bit 2
example : OccursAt 3 4 2 := by unfold OccursAt; decide
-- n = 3 = 11₂, n^2 = 9 = 1001₂: no copy anywhere
example : ∀ i < 4, ¬ OccursAt 2 3 i := by unfold OccursAt; decide

end A076141
