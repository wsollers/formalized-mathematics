import Abbott.UnderstandingAnalysis.Chapter01.Cardinality

namespace Abbott.UnderstandingAnalysis.Chapter01

noncomputable def UnitReciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem UnitReciprocalBounds (n : ℕ) : UnitReciprocal n ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp [UnitReciprocal]
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).2
    have hn : (0 : ℝ) ≤ n := by positivity
    linarith

theorem UnitReciprocalInjective : Function.Injective UnitReciprocal := by
  intro m n h
  have h' : (m : ℝ) + 2 = (n : ℝ) + 2 := by
    apply inv_injective
    simpa [UnitReciprocal, one_div] using h
  exact Nat.cast_injective (add_right_cancel h')

/-- Hilbert's hotel on the reciprocals; all other points stay fixed. -/
noncomputable def HalfOpenToOpenUnitInterval : Set.Ico (0 : ℝ) 1 ≃ Set.Ioo (0 : ℝ) 1 := by
  classical
  let S := Set.range UnitReciprocal
  have hS : S ⊆ Set.Ioo (0 : ℝ) 1 := by
    rintro x ⟨n, rfl⟩; exact UnitReciprocalBounds n
  have h0 : (0 : ℝ) ∉ S := by
    rintro ⟨n, hn⟩
    have hp := (UnitReciprocalBounds n).1
    rw [hn] at hp; exact lt_irrefl 0 hp
  let e : S ≃ ℕ := (Equiv.ofInjective UnitReciprocal UnitReciprocalInjective).symm
  let shift : ↥(insert 0 S) ≃ S :=
    (Equiv.Set.insert h0).trans ((Equiv.sumCongr e (Equiv.refl PUnit)).trans
      (Equiv.natEquivNatSumPUnit.symm.trans e.symm))
  have hSi : insert 0 S ⊆ Set.Ico (0 : ℝ) 1 := by
    intro x hx
    rcases hx with rfl | hx
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨(hS hx).1.le, (hS hx).2⟩
  have he : Set.Ico (0 : ℝ) 1 \ insert 0 S = Set.Ioo (0 : ℝ) 1 \ S := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_insert_iff, Set.mem_Ioo, not_or]
    constructor
    · rintro ⟨⟨h0x,hx1⟩,hx0,hxs⟩; exact ⟨⟨lt_of_le_of_ne h0x (Ne.symm hx0),hx1⟩,hxs⟩
    · rintro ⟨⟨h0x,hx1⟩,hxs⟩; exact ⟨⟨h0x.le,hx1⟩,ne_of_gt h0x,hxs⟩
  exact (Equiv.Set.sumDiffSubset hSi).symm.trans
    ((Equiv.sumCongr shift (Equiv.setCongr he)).trans (Equiv.Set.sumDiffSubset hS))

theorem exercise_1_5_4_c : Function.Bijective HalfOpenToOpenUnitInterval :=
  HalfOpenToOpenUnitInterval.bijective
abbrev ExplicitHalfOpenOpenIntervalBijection := exercise_1_5_4_c

end Abbott.UnderstandingAnalysis.Chapter01
