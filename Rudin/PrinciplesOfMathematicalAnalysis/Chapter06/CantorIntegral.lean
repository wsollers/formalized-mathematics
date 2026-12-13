import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.DenseValues
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.PerfectSets

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_cantor_gap (n : ℕ) (hab : a < b) (hM : ∀ t ∈ Icc a b, |f t| ≤ M)
    (C : ∀ t ∈ Ioo a b, (¬∃ u ∈ cantorSet, t = a+(b-a)*u) → ContinuousAt f t)
    (he : 0 < ε) :
    ∃ P, Gap f id a b P < (2/3:ℝ)^n*(b-a)*(2*M)+ε := by
  induction n generalizing a b ε with
  | zero =>
    have A := helper_short hab.le (monotone_id.monotoneOn _) hM
    rw [pow_zero,one_mul]
    exact ⟨[],lt_of_le_of_lt A (lt_add_of_pos_right _ he)⟩
  | succ n ih =>
    let l := a+(b-a)/3
    let r := b-(b-a)/3
    have L : a < l := by unfold l; linarith
    have R : r < b := by unfold r; linarith
    have T : l < r := by unfold l r; linarith
    have D (t : ℝ) (h : ∃ u ∈ cantorSet, t = a+(b-a)*u) :
        (t ≤ l ∧ ∃ u ∈ cantorSet, t = a+(l-a)*u) ∨
        (r ≤ t ∧ ∃ u ∈ cantorSet, t = r+(b-r)*u) := by
      obtain ⟨u,hu,e⟩ := h
      rw [cantorSet_eq_union_halves] at hu
      rcases hu with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
      · left
        have A := mul_le_mul_of_nonneg_left (cantorSet_subset_unitInterval hv).2
          (sub_nonneg.mpr hab.le)
        unfold l
        exact ⟨by linarith, v,hv,by rw [e]; ring⟩
      right
      have A := mul_nonneg (sub_nonneg.mpr hab.le) (cantorSet_subset_unitInterval hv).1
      unfold r
      exact ⟨by linarith,v,hv,by rw [e]; ring⟩
    have E : 0 < ε/3 := by positivity
    have B : BoundedOnInterval f a b := ⟨M,hM⟩
    have S := Icc_subset_Icc (le_refl a) (T.trans R).le
    have U := Icc_subset_Icc (L.trans T).le (le_refl b)
    obtain ⟨P,A⟩ := ih L (fun t ht => hM t (S ht)) (fun t ht h =>
      C t ⟨ht.1,ht.2.trans (T.trans R)⟩ (fun g =>
        h ((D t g).resolve_right (fun p => (ht.2.trans T).not_ge p.1)).2)) E
    obtain ⟨Q,F⟩ := ih R (fun t ht => hM t (U ht)) (fun t ht h =>
      C t ⟨(L.trans T).trans ht.1,ht.2⟩ (fun g =>
        h ((D t g).resolve_left (fun p => (T.trans ht.1).not_ge p.1)).2)) E
    have K : RiemannIntegrable f l r := by
      apply theorem_6_10 T.le (monotone_id.monotoneOn _) (helper_restrict B L.le R.le) {l,r}
      · intro t ht h
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
        have p := lt_of_le_of_ne ht.1 (Ne.symm h.1)
        have q := lt_of_le_of_ne ht.2 h.2
        exact (C t ⟨L.trans p,q.trans R⟩ (fun j =>
          (D t j).elim (fun k => p.not_ge k.1) (fun k => q.not_ge k.1))).continuousWithinAt
      exact fun _ _ _ => continuousWithinAt_id
    obtain ⟨V,G⟩ := helper_gap_small K E
    obtain ⟨W,J⟩ := helper_gap_join L.le T.le (monotone_id.monotoneOn _)
      (helper_restrict B le_rfl R.le) P V
    obtain ⟨Z,N⟩ := helper_gap_join (L.trans T).le R.le (monotone_id.monotoneOn _) B W Q
    refine ⟨Z,?_⟩
    rw [pow_succ]
    unfold l r at *
    linarith
noncomputable abbrev GeometricDarbouxBoundForCantorStages := @helper_cantor_gap

theorem exercise_6_6 (B : BoundedOnInterval f 0 1)
    (C : ∀ t ∈ Icc (0:ℝ) 1, t ∉ Chapter02.definition_2_44 → ContinuousAt f t) :
    RiemannIntegrable f 0 1 := by
  apply (theorem_6_6 zero_le_one (monotone_id.monotoneOn _) B).mpr
  intro ε he
  obtain ⟨M,H⟩ := B
  have T := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ)<1)).mul_const (2*M)
  rw [zero_mul] at T
  obtain ⟨n,hn⟩ := (T.eventually (gt_mem_nhds (half_pos he))).exists
  rw [Chapter02.helper_cantor_eq] at C
  obtain ⟨P,A⟩ := helper_cantor_gap n zero_lt_one H (fun t ht h =>
    C t (Ioo_subset_Icc_self ht) (fun p => h ⟨t,p,by ring⟩)) (half_pos he)
  refine ⟨P,show Gap f id 0 1 P < ε from A.trans ?_⟩
  simp only [sub_zero,mul_one]
  linarith
noncomputable abbrev RiemannIntegrableOffCantorSet := @exercise_6_6

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
