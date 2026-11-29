import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3

/-!
# Step H1 of `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R3`

For any `p e : ℕ`, `1 + p ^ e` and `p ^ e` are coprime.

Credit: @BrianMRey
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3.H1 := by
  intro p e
  simp [Nat.Coprime, Nat.gcd]
