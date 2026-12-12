import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.LimitEstimates
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set

def definition_3_15 (u : ℕ → ℝ) : Prop := ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M ≤ u n
abbrev DivergenceToPositiveAndNegativeInfinity := @definition_3_15

def definition_3_15_negative (u : ℕ → ℝ) : Prop := ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, u n ≤ M
abbrev DivergenceToNegativeInfinity := @definition_3_15_negative

theorem helper_positive_infinity_iff (u : ℕ → ℝ) :
    definition_3_15 u ↔ Tendsto (fun n => (u n : EReal)) atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_coe_nhds_top_iff,tendsto_atTop]
  simp only [definition_3_15,eventually_atTop]
abbrev PositiveInfiniteLimitAgreesWithExtendedTopology := @helper_positive_infinity_iff

theorem helper_negative_infinity_iff (u : ℕ → ℝ) :
    definition_3_15_negative u ↔ Tendsto (fun n => (u n : EReal)) atTop (𝓝 ⊥) := by
  rw [EReal.tendsto_coe_nhds_bot_iff,tendsto_atBot]
  simp only [definition_3_15_negative,eventually_atTop]
abbrev NegativeInfiniteLimitAgreesWithExtendedTopology := @helper_negative_infinity_iff

def definition_3_16 (u : ℕ → ℝ) : Set EReal :=
  {p | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (u (φ n) : EReal)) atTop (𝓝 p)}
abbrev UpperAndLowerLimitsOfRealSequences := @definition_3_16

noncomputable def definition_3_16_upper (u : ℕ → ℝ) : EReal := sSup (definition_3_16 u)
noncomputable abbrev UpperLimitAsSupremumOfSubsequentialLimits := @definition_3_16_upper

noncomputable def definition_3_16_lower (u : ℕ → ℝ) : EReal := sInf (definition_3_16 u)
noncomputable abbrev LowerLimitAsInfimumOfSubsequentialLimits := @definition_3_16_lower

theorem helper_extended_subsequential_iff (u : ℕ → ℝ) (p : EReal) :
    p ∈ definition_3_16 u ↔ MapClusterPt p atTop (fun n => (u n : EReal)) := by
  constructor
  · rintro ⟨φ,hφ,hp⟩
    exact hp.mapClusterPt.of_comp hφ.tendsto_atTop
  · intro hp
    exact hp.tendsto_subseq
abbrev ExtendedSubsequentialLimitsAreClusterPoints := @helper_extended_subsequential_iff

theorem helper_upper_eq_limsup (u : ℕ → ℝ) :
    definition_3_16_upper u = limsup (fun n => (u n : EReal)) atTop := by
  have he : definition_3_16 u = {p | MapClusterPt p atTop (fun n => (u n : EReal))} :=
    Set.ext (helper_extended_subsequential_iff u)
  rw [definition_3_16_upper,he]
  exact (isGreatest_mapClusterPt_limsup (u := fun n => (u n : EReal)) (f := atTop)).csSup_eq
abbrev SourceUpperLimitAgreesWithFilterLimsup := @helper_upper_eq_limsup

theorem helper_lower_eq_liminf (u : ℕ → ℝ) :
    definition_3_16_lower u = liminf (fun n => (u n : EReal)) atTop := by
  have he : definition_3_16 u = {p | MapClusterPt p atTop (fun n => (u n : EReal))} :=
    Set.ext (helper_extended_subsequential_iff u)
  rw [definition_3_16_lower,he]
  exact (isLeast_mapClusterPt_liminf (u := fun n => (u n : EReal)) (f := atTop)).csInf_eq
abbrev SourceLowerLimitAgreesWithFilterLiminf := @helper_lower_eq_liminf

theorem theorem_3_17 (u : ℕ → ℝ) :
    (definition_3_16_upper u ∈ definition_3_16 u ∧
      ∀ x > definition_3_16_upper u, ∃ N : ℕ, ∀ n ≥ N, (u n : EReal) < x) ∧
    (definition_3_16_lower u ∈ definition_3_16 u ∧
      ∀ x < definition_3_16_lower u, ∃ N : ℕ, ∀ n ≥ N, x < (u n : EReal)) := by
  simp only [helper_extended_subsequential_iff,helper_upper_eq_limsup,helper_lower_eq_liminf]
  exact ⟨⟨MapClusterPt.limsup,fun x hx => eventually_atTop.mp (eventually_lt_of_limsup_lt hx)⟩,
    ⟨MapClusterPt.liminf,fun x hx => eventually_atTop.mp (eventually_lt_of_lt_liminf hx)⟩⟩
abbrev CharacterizationOfUpperAndLowerLimits := @theorem_3_17

theorem theorem_3_17_upper_unique (u : ℕ → ℝ) (p : EReal)
    (hp : p ∈ definition_3_16 u)
    (hb : ∀ x > p, ∃ N : ℕ, ∀ n ≥ N, (u n : EReal) < x) :
    p = definition_3_16_upper u := by
  rw [helper_upper_eq_limsup]
  apply le_antisymm ((helper_extended_subsequential_iff _ _).mp hp).le_limsup
  by_contra! h
  obtain ⟨q,hpq,hql⟩ := exists_between h
  have he : ∀ᶠ n in atTop, (u n : EReal) ≤ q :=
    (eventually_atTop.mpr (hb q hpq)).mono (fun _ h => h.le)
  exact (not_le_of_gt hql) (limsup_le_of_le (by isBoundedDefault) he)
abbrev UpperLimitCharacterizationIsUnique := @theorem_3_17_upper_unique

theorem theorem_3_17_lower_unique (u : ℕ → ℝ) (p : EReal)
    (hp : p ∈ definition_3_16 u)
    (hb : ∀ x < p, ∃ N : ℕ, ∀ n ≥ N, x < (u n : EReal)) :
    p = definition_3_16_lower u := by
  rw [helper_lower_eq_liminf]
  apply le_antisymm ?_ ((helper_extended_subsequential_iff _ _).mp hp).liminf_le
  by_contra! h
  obtain ⟨q,hlq,hqp⟩ := exists_between h
  have he : ∀ᶠ n in atTop, q ≤ (u n : EReal) :=
    (eventually_atTop.mpr (hb q hqp)).mono (fun _ h => h.le)
  exact (not_le_of_gt hlq) (le_liminf_of_le (by isBoundedDefault) he)
abbrev LowerLimitCharacterizationIsUnique := @theorem_3_17_lower_unique

theorem examples_3_18c (u : ℕ → ℝ) (s : ℝ) :
    definition_3_1 u s ↔ definition_3_16_upper u = (s:EReal) ∧ definition_3_16_lower u = (s:EReal) := by
  rw [helper_limit_iff,← EReal.tendsto_coe,helper_upper_eq_limsup,helper_lower_eq_liminf]
  exact ⟨fun h => ⟨h.limsup_eq,h.liminf_eq⟩,fun h => tendsto_of_liminf_eq_limsup h.2 h.1⟩
abbrev FiniteConvergenceEquivalentToEqualUpperAndLowerLimits := @examples_3_18c

theorem theorem_3_19 (u v : ℕ → ℝ) (N : ℕ) (h : ∀ n ≥ N, u n ≤ v n) :
    definition_3_16_lower u ≤ definition_3_16_lower v ∧
    definition_3_16_upper u ≤ definition_3_16_upper v := by
  have he : ∀ᶠ n in atTop, (u n:EReal) ≤ (v n:EReal) :=
    (eventually_ge_atTop N).mono (fun n hn => EReal.coe_le_coe_iff.mpr (h n hn))
  simpa only [helper_lower_eq_liminf,helper_upper_eq_limsup] using
    And.intro (liminf_le_liminf he) (limsup_le_limsup he)
abbrev EventualOrderPreservesUpperAndLowerLimits := @theorem_3_19

theorem squeeze_zero (u v : ℕ → ℝ) (N : ℕ) (h : ∀ n ≥ N, 0 ≤ u n ∧ u n ≤ v n)
    (hv : definition_3_1 v 0) : definition_3_1 u 0 := by
  apply (helper_limit_iff _ _).mpr
  exact squeeze_zero' ((eventually_ge_atTop N).mono (fun n hn => (h n hn).1))
    ((eventually_ge_atTop N).mono (fun n hn => (h n hn).2)) ((helper_limit_iff _ _).mp hv)
abbrev NonnegativeSqueezeToZero := @squeeze_zero

theorem examples_3_18a (u : ℕ → ℝ) (h : ∀ q : ℚ, ∃ n, u n = q) :
    (∀ p : ℝ, (p:EReal) ∈ definition_3_16 u) ∧
    definition_3_16_upper u = ⊤ ∧ definition_3_16_lower u = ⊥ := by
  have hall : ∀ p : ℝ, (p:EReal) ∈ definition_3_16 u := by
    intro p
    have hp : Chapter02.definition_2_18b (Set.range u) p := by
      intro r hr
      obtain ⟨q,hpq,hqr⟩ := exists_rat_btwn (show p < p+r by linarith)
      obtain ⟨n,hn⟩ := h q
      refine ⟨q,⟨n,hn⟩,ne_of_gt hpq,?_⟩
      rw [Real.dist_eq,abs_of_nonpos (by linarith)]
      linarith
    obtain ⟨φ,hφ,hpφ⟩ := subsequence_selection u p hp
    refine ⟨φ,hφ,EReal.tendsto_coe.mpr ?_⟩
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0)) ε hε
    refine ⟨N,fun n hn => (hpφ n).trans ?_⟩
    have hh := hN n hn
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (by positivity)] at hh
    exact hh
  refine ⟨hall,?_,?_⟩
  · apply (EReal.eq_top_iff_forall_lt _).mpr
    intro x
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (show x<x+1 by linarith))
      (le_sSup (hall (x+1)))
  · apply (EReal.eq_bot_iff_forall_lt _).mpr
    intro x
    exact lt_of_le_of_lt (sInf_le (hall (x-1)))
      (EReal.coe_lt_coe_iff.mpr (show x-1<x by linarith))
abbrev RationalEnumerationsHaveAllRealSubsequentialLimits := @examples_3_18a

noncomputable def examples_3_18_sequence (n : ℕ) : ℝ := (-1:ℝ)^(n+1)/(1+1/((n:ℝ)+1))
noncomputable abbrev AlternatingSequenceForUpperLowerLimits := @examples_3_18_sequence

theorem examples_3_18b : definition_3_16_upper examples_3_18_sequence = 1 ∧
    definition_3_16_lower examples_3_18_sequence = -1 := by
  have hbase : Tendsto (fun n : ℕ => 1+1/((n:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have he : StrictMono (fun n : ℕ => 2*n+1) := by intro m n h; dsimp; omega
  have ho : StrictMono (fun n : ℕ => 2*n) := by intro m n h; dsimp; omega
  have hpos : (1:EReal) ∈ definition_3_16 examples_3_18_sequence := by
    refine ⟨fun n => 2*n+1,he,EReal.tendsto_coe.mpr ?_⟩
    have ht := (tendsto_const_nhds (x := (1:ℝ))).div (hbase.comp he.tendsto_atTop) (by norm_num : (1:ℝ)≠0)
    change Tendsto (fun n : ℕ => (1:ℝ)/(1+1/(((2*n+1:ℕ):ℝ)+1))) atTop (𝓝 (1/1)) at ht
    simpa [examples_3_18_sequence,Function.comp_def,pow_add,pow_mul] using ht
  have hneg : (-1:EReal) ∈ definition_3_16 examples_3_18_sequence := by
    refine ⟨fun n => 2*n,ho,EReal.tendsto_coe.mpr ?_⟩
    have ht := (tendsto_const_nhds (x := (-1:ℝ))).div (hbase.comp ho.tendsto_atTop) (by norm_num : (1:ℝ)≠0)
    change Tendsto (fun n : ℕ => (-1:ℝ)/(1+1/(((2*n:ℕ):ℝ)+1))) atTop (𝓝 (-1/1)) at ht
    simpa [examples_3_18_sequence,Function.comp_def,pow_add,pow_mul] using ht
  have hb : ∀ n, |examples_3_18_sequence n| ≤ 1 := by
    intro n
    unfold examples_3_18_sequence
    rw [abs_div,abs_pow]
    norm_num only [abs_neg,abs_one,one_pow]
    rw [abs_of_pos (by positivity)]
    apply (div_le_one (by positivity)).mpr
    have hnon : 0 ≤ (1:ℝ)/((n:ℝ)+1) := by positivity
    linarith
  constructor
  · apply le_antisymm ?_ (le_sSup hpos)
    change definition_3_16_upper examples_3_18_sequence ≤ 1
    rw [helper_upper_eq_limsup]
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall (fun n => by exact_mod_cast (abs_le.mp (hb n)).2))
  · apply le_antisymm (sInf_le hneg) ?_
    change -1 ≤ definition_3_16_lower examples_3_18_sequence
    rw [helper_lower_eq_liminf]
    exact le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall (fun n => by simpa only [EReal.coe_neg,EReal.coe_one] using (EReal.coe_le_coe_iff.mpr (abs_le.mp (hb n)).1)))
abbrev AlternatingExampleHasUpperOneAndLowerNegativeOne := @examples_3_18b

theorem examples_3_18 (u : ℕ → ℝ) (h : ∀ q : ℚ, ∃ n, u n = q) :
    ((∀ p : ℝ, (p:EReal) ∈ definition_3_16 u) ∧
      definition_3_16_upper u = ⊤ ∧ definition_3_16_lower u = ⊥) ∧
    (definition_3_16_upper examples_3_18_sequence = 1 ∧
      definition_3_16_lower examples_3_18_sequence = -1) ∧
    (∀ v : ℕ → ℝ, ∀ s : ℝ, definition_3_1 v s ↔
      definition_3_16_upper v = (s:EReal) ∧ definition_3_16_lower v = (s:EReal)) :=
  ⟨examples_3_18a u h,examples_3_18b,examples_3_18c⟩
abbrev ExamplesOfUpperAndLowerLimits := @examples_3_18

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
