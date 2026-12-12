import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Rearrangements
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

noncomputable def theorem_3_54_positive (a : ℕ → ℝ) (n : ℕ) : ℝ := (|a n|+a n)/2
noncomputable abbrev PositivePartTerms := @theorem_3_54_positive
noncomputable def theorem_3_54_negative (a : ℕ → ℝ) (n : ℕ) : ℝ := (|a n|-a n)/2
noncomputable abbrev NegativePartMagnitudes := @theorem_3_54_negative

theorem theorem_3_54_parts (a : ℕ → ℝ) (n : ℕ) :
    0 ≤ theorem_3_54_positive a n ∧ 0 ≤ theorem_3_54_negative a n ∧
    theorem_3_54_positive a n-theorem_3_54_negative a n=a n ∧
    theorem_3_54_positive a n+theorem_3_54_negative a n=|a n| := by
  dsimp [theorem_3_54_positive,theorem_3_54_negative]
  constructor
  · linarith [neg_abs_le (a n)]
  constructor
  · linarith [le_abs_self (a n)]
  constructor <;> ring
abbrev PositiveNegativePartsIdentities := @theorem_3_54_parts

theorem theorem_3_54_parts_diverge (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) :
    definition_3_21_diverges (theorem_3_54_positive a) ∧
    definition_3_21_diverges (theorem_3_54_negative a) := by
  obtain ⟨⟨s,hs⟩,habs⟩ := ha
  have ht := (helper_series_limit_iff _ _).mp hs
  constructor
  · rintro ⟨p,hp⟩
    apply habs
    refine ⟨2*p-s,(helper_series_limit_iff _ _).mpr ?_⟩
    have he (n : ℕ) : (∑ i ∈ Finset.range n, ‖a i‖) =
        2*(∑ i ∈ Finset.range n, theorem_3_54_positive a i)-(∑ i ∈ Finset.range n,a i) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.norm_eq_abs]
      dsimp [theorem_3_54_positive]
      ring
    simpa only [he] using (((helper_series_limit_iff _ _).mp hp).const_mul 2).sub ht
  · rintro ⟨q,hq⟩
    apply habs
    refine ⟨2*q+s,(helper_series_limit_iff _ _).mpr ?_⟩
    have he (n : ℕ) : (∑ i ∈ Finset.range n, ‖a i‖) =
        2*(∑ i ∈ Finset.range n, theorem_3_54_negative a i)+(∑ i ∈ Finset.range n,a i) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.norm_eq_abs]
      dsimp [theorem_3_54_negative]
      ring
    simpa only [he] using (((helper_series_limit_iff _ _).mp hq).const_mul 2).add ht
abbrev ConditionalSeriesHasDivergentPositiveAndNegativeParts := @theorem_3_54_parts_diverge

theorem theorem_3_54_parts_unbounded (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, theorem_3_54_positive a i) atTop atTop ∧
    Tendsto (fun n => ∑ i ∈ Finset.range n, theorem_3_54_negative a i) atTop atTop := by
  have hd := theorem_3_54_parts_diverge a ha
  constructor
  · apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (theorem_3_54_parts a n).1)).mp
    intro h
    exact hd.1 ((helper_nonnegative_series_iff _ (fun n => (theorem_3_54_parts a n).1)).mpr h)
  · apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (theorem_3_54_parts a n).2.1)).mp
    intro h
    exact hd.2 ((helper_nonnegative_series_iff _ (fun n => (theorem_3_54_parts a n).2.1)).mpr h)
abbrev ConditionalPositiveAndNegativePartialSumsGrowWithoutBound := @theorem_3_54_parts_unbounded

theorem theorem_3_54_parts_vanish (a : ℕ → ℝ) (ha : definition_3_21_converges a) :
    definition_3_1 (theorem_3_54_positive a) 0 ∧ definition_3_1 (theorem_3_54_negative a) 0 := by
  have ht := (helper_limit_iff _ _).mp (theorem_3_23_terms _ ha)
  constructor
  · apply (helper_limit_iff _ _).mpr
    change Tendsto (fun n => (|a n|+a n)/2) atTop (𝓝 0)
    simpa using (ht.abs.add ht).div_const 2
  · apply (helper_limit_iff _ _).mpr
    change Tendsto (fun n => (|a n|-a n)/2) atTop (𝓝 0)
    simpa using (ht.abs.sub ht).div_const 2
abbrev PositiveAndNegativePartTermsVanish := @theorem_3_54_parts_vanish


theorem helper_first_crossing (p : ℕ → ℝ) (hp : Tendsto (fun n => ∑ i ∈ Finset.range n,p i) atTop atTop)
    (c β : ℝ) (hc : c ≤ β) : ∃ m : ℕ, 0<m ∧
      β < c+(∑ i ∈ Finset.range m,p i) ∧
      |c+(∑ i ∈ Finset.range m,p i)-β| ≤ p (m-1) := by
  classical
  have hex : ∃ m : ℕ, β < c+(∑ i ∈ Finset.range m,p i) := by
    obtain ⟨m,hm⟩ := (hp.eventually_gt_atTop (β-c)).exists
    exact ⟨m,by linarith⟩
  let m := Nat.find hex
  have hm : β < c+(∑ i ∈ Finset.range m,p i) := Nat.find_spec hex
  have hm0 : 0<m := by
    by_contra h
    have hz : m=0 := by omega
    simp only [hz,Finset.sum_range_zero,add_zero] at hm
    linarith
  have hprev : c+(∑ i ∈ Finset.range (m-1),p i) ≤ β := by
    have h := Nat.find_min hex (show m-1<m by omega)
    exact le_of_not_gt h
  refine ⟨m,hm0,hm,?_⟩
  rw [abs_of_pos (sub_pos.mpr hm)]
  have hs : (∑ i ∈ Finset.range m,p i) = (∑ i ∈ Finset.range (m-1),p i)+p (m-1) := by
    conv_lhs => rw [show m=(m-1)+1 by omega]
    exact Finset.sum_range_succ _ _
  rw [hs]
  linarith
abbrev FirstThresholdCrossingOvershootBound := @helper_first_crossing

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
