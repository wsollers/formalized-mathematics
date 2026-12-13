import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.GapSubdivision

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem theorem_6_10 (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (E : Finset ℝ)
    (C : ∀ t ∈ Icc a b, t ∉ E → ContinuousWithinAt f (Icc a b) t)
    (D : ∀ t ∈ Icc a b, t ∈ E → ContinuousWithinAt α (Icc a b) t) :
    RSIntegrable f α a b := by
  classical
  induction E using Finset.induction_on generalizing a b with
  | empty => exact theorem_6_8 hab hα fun t ht => C t ht (by simp)
  | @insert t E ht ih =>
    have J (x y : ℝ) (l : a ≤ x) (r : y ≤ b) (p : x ≤ y)
        (h : t ∉ Icc x y) : RSIntegrable f α x y := by
      have S := Icc_subset_Icc l r
      apply ih p (hα.mono S) (helper_restrict B l r)
      · intro u hu he
        exact (C u (S hu) (by simp [he,show u ≠ t from fun e => h (e ▸ hu)])).mono S
      exact fun u hu he => (D u (S hu) (Finset.mem_insert_of_mem he)).mono S
    by_cases T : t ∈ Icc a b
    · apply (theorem_6_6 hab hα B).mpr
      intro ε he
      have he' : 0 < ε/3 := by positivity
      obtain ⟨K,H⟩ := B
      have hK := (abs_nonneg _).trans (H t T)
      obtain ⟨η,hη,U⟩ := helper_budget (2*K) he'
      obtain ⟨l,r,A,L,R,Z,X,Y,V⟩ := helper_near T (D t T (by simp)) hη
      have B : BoundedOnInterval f a b := ⟨K,H⟩
      obtain ⟨P,hP⟩ : ∃ P, Gap f α a l P < ε/3 := by
        rcases X with e|e
        · subst l; exact ⟨[],by simpa [Gap,helper_gap_size,UpperSum,LowerSum,
            definition_6_2_upper,definition_6_2_lower,CellSum,helper_sum] using he'⟩
        exact helper_gap_small (J a l le_rfl (L.trans T.2) A (fun h => e.not_ge h.2)) he'
      obtain ⟨Q,hQ⟩ : ∃ Q, Gap f α r b Q < ε/3 := by
        rcases Y with e|e
        · subst r; exact ⟨[],by simpa [Gap,helper_gap_size,UpperSum,LowerSum,
            definition_6_2_upper,definition_6_2_lower,CellSum,helper_sum] using he'⟩
        exact helper_gap_small (J r b (T.1.trans R) le_rfl Z (fun h => e.not_ge h.1)) he'
      have G := helper_short (f := f) (L.trans R) (hα.mono (Icc_subset_Icc A Z))
        (fun u hu => H u (Icc_subset_Icc A Z hu))
      have I := G.trans_lt ((mul_le_mul_of_nonneg_right V.le (by positivity : 0 ≤ 2*K)).trans_lt U)
      obtain ⟨P',G'⟩ := helper_gap_join A (L.trans R) (hα.mono (Icc_subset_Icc le_rfl Z))
        (helper_restrict B le_rfl Z) P []
      obtain ⟨Q',F'⟩ := helper_gap_join (T.1.trans R) Z hα B P' Q
      exact ⟨Q',show Gap f α a b Q' < ε by linarith⟩
    exact J a b le_rfl le_rfl hab T
noncomputable abbrev IntegrabilityWithFinitelyManyExceptionalPoints := @theorem_6_10

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
