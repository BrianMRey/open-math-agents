import OMAStatements.S_mo_512051

theorem OMA.solution : type_of% @OMA.S_mo_512051.main := by
  intro n N _ r M hgen hrel hdet
  classical
  let ψ : (Fin N → ℤ) →+ Additive (ZMod n)ˣ :=
    { toFun := fun e => Additive.ofMul (∏ i, r i ^ e i)
      map_zero' := by simp
      map_add' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hsurj : Function.Surjective ψ := by
    intro y; obtain ⟨e, he⟩ := hgen (Additive.toMul y)
    exact ⟨e, by simpa [ψ] using congrArg Additive.ofMul he⟩
  have hL : ψ.ker.index = n.totient := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top]
    change Nat.card (ZMod n)ˣ = _
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  let Hsp : Submodule ℤ (Fin N → ℤ) := Submodule.span ℤ (Set.range fun i => M i)
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hidx : Hsp.toAddSubgroup.index = M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin N)) Hsp.toAddSubgroup
      (Module.Basis.span hli), Pi.basisFun_det, funext (Module.Basis.coe_span_apply hli)]
    rfl
  have hle : Hsp.toAddSubgroup ≤ ψ.ker := by
    change Hsp ≤ ψ.ker.toIntSubmodule
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact hrel j
  apply Int.natCast_dvd.mpr
  rw [← hL, ← hidx]
  exact AddSubgroup.index_dvd_of_le hle