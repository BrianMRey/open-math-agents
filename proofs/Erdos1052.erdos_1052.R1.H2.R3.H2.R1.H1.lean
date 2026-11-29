import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1

/-!
# Step H1 of `Erdos1052.erdos_1052.R1.H2.R3.H2.R1`

For an odd prime `p` and an exponent `e` with `e` even or `p ≡ 1 (mod 4)`, the number
`1 + p ^ e` is divisible by `2` but not by `4`, i.e. its `2`-adic valuation is exactly one.

Credit: @BrianMRey
-/

-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
--     (1 + p ^ e).factorization 2 = 1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1.H1 := by
  intro p e hp hp2 h
  -- `p` is odd, hence `p ≡ 1` or `p ≡ 3` modulo `4`.
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have hlt : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hmod : p % 4 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 4)
    have hpodd4 : p % 4 % 2 = 1 := by rw [hmod, hpodd]
    have hne0 : p % 4 ≠ 0 := by
      intro h0
      rw [h0] at hpodd4
      norm_num at hpodd4
    have hne2 : p % 4 ≠ 2 := by
      intro h2
      rw [h2] at hpodd4
      norm_num at hpodd4
    omega
  -- An odd square is `1` modulo `4`.
  have hsq : p ^ 2 ≡ 1 [MOD 4] := by
    rcases hp4 with h4 | h4
    · have h1 : p ≡ 1 [MOD 4] := by simpa [Nat.ModEq] using h4
      simpa using h1.pow 2
    · have h3 : p ≡ 3 [MOD 4] := by simpa [Nat.ModEq] using h4
      have h9 : (3 : ℕ) ^ 2 ≡ 1 [MOD 4] := by decide
      exact (h3.pow 2).trans h9
  -- So `p ^ e ≡ 1` modulo `4` under either hypothesis.
  have hpow : p ^ e ≡ 1 [MOD 4] := by
    rcases h with he | h1
    · obtain ⟨k, rfl⟩ := he
      have hk : p ^ (k + k) = (p ^ 2) ^ k := by rw [← two_mul, pow_mul]
      rw [hk]
      simpa using hsq.pow k
    · have h1' : p ≡ 1 [MOD 4] := by simpa [Nat.ModEq] using h1
      simpa using h1'.pow e
  -- Hence `1 + p ^ e ≡ 2` modulo `4`: divisible by `2` but not by `4`.
  have hpowe : p ^ e % 4 = 1 := by simpa [Nat.ModEq] using hpow
  have hm : (1 + p ^ e) % 4 = 2 := by omega
  have hne : 1 + p ^ e ≠ 0 := by positivity
  have hdvd2 : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hndvd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have k1 : (1 : ℕ) ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (p := 2) (k := 1) (n := 1 + p ^ e)
      Nat.prime_two hne).mp hdvd2
  have k2 : ¬ (2 : ℕ) ≤ (1 + p ^ e).factorization 2 := fun hle =>
    hndvd4 ((Nat.Prime.pow_dvd_iff_le_factorization (p := 2) (k := 2) (n := 1 + p ^ e)
      Nat.prime_two hne).mpr hle)
  omega
