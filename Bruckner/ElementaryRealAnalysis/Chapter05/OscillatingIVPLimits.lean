import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! §5.4.1, PDF 329. Uniform convergence distinguishes the two classes.
For the counterexample, label dense rational translates by real numbers.
Delete the value zero, then shift the positive values down by a vanishing
amount to restore every missing crossing. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

theorem p329_l10 {A : Set ℝ} {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hu : ∀ n, ContinuousOn (u n) A) (h : TendstoUniformlyOn u f atTop A) :
    ContinuousOn f A := by
  exact h.continuousOn (Eventually.of_forall hu).frequently

abbrev UniformLimitsPreserveContinuity := @p329_l10

private theorem denseRealLevels :
    ∃ g : ℝ → ℝ, ∀ a b : ℝ, a < b → ∀ d : ℝ, ∃ x ∈ Ioo a b, g x = d := by
  let S : Setoid ℝ := {
    r := fun x y => ∃ q : ℚ, x + q = y
    iseqv := by
      constructor
      · exact fun x => ⟨0, by simp⟩
      · rintro x y ⟨q, hq⟩
        exact ⟨-q, by rw [Rat.cast_neg]; linarith⟩
      · rintro x y z ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, by rw [Rat.cast_add]; linarith⟩ }
  have hs : Function.Surjective (fun p : Quotient S × ℚ => p.1.out + p.2) := by
    intro x
    obtain ⟨q, hq⟩ : ∃ q : ℚ, (Quotient.mk S x).out + q = x :=
      Quotient.mk_out (s := S) x
    exact ⟨(Quotient.mk S x, q), hq⟩
  have hcard := Cardinal.mk_le_of_surjective hs
  simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mkRat] at hcard
  have hle : Cardinal.mk ℝ ≤ Cardinal.mk (Quotient S) :=
    (le_max_iff.mp (hcard.trans (Cardinal.mul_le_max_of_aleph0_le_right le_rfl))).resolve_right
      (Cardinal.aleph0_lt_mk (α := ℝ)).not_ge
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  refine ⟨fun x => Function.invFun e (Quotient.mk S x), ?_⟩
  intro a b hab d
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_sub_right hab (e d).out)
  have heq : Quotient.mk S ((e d).out + q) = e d := by
    refine Eq.trans ?_ (Quotient.out_eq (e d))
    symm
    apply Quotient.sound
    exact ⟨q, rfl⟩
  refine ⟨(e d).out + q, ⟨by linarith, by linarith⟩, ?_⟩
  dsimp only
  rw [heq]
  exact Function.leftInverse_invFun e.injective d

theorem p329_l11 :
    ∃ (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, IntermediateValueOn (u n) (Set.univ : Set ℝ)) ∧
      TendstoUniformly u f atTop ∧ ¬ IntermediateValueOn f (Set.univ : Set ℝ) := by
  obtain ⟨g, hg⟩ := denseRealLevels
  let f : ℝ → ℝ := fun x => if g x = 0 then 1 else g x
  have hf (a b : ℝ) (hab : a < b) (d : ℝ) (hd : d ≠ 0) : ∃ x ∈ Ioo a b, f x = d := by
    obtain ⟨x, hx, hxd⟩ := hg a b hab d
    exact ⟨x, hx, by simp [f, hxd, hd]⟩
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let u : ℕ → ℝ → ℝ := fun n x => if 0 < f x then f x - r n else f x
  refine ⟨u, f, ?_, ?_, ?_⟩
  · intro n a _ b _ hab d _
    rcases lt_or_ge d 0 with hd | hd
    · obtain ⟨x, hx, hxd⟩ := hf a b hab d hd.ne
      exact ⟨x, hx, by simp [u, hxd, hd.le.not_gt]⟩
    · have hp := add_pos_of_nonneg_of_pos hd (hr n)
      obtain ⟨x, hx, hxd⟩ := hf a b hab (d + r n) hp.ne'
      exact ⟨x, hx, by simp [u, hxd, hp]⟩
  · have h : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    refine (h.eventually (gt_mem_nhds hε)).mono fun n hn x => ?_
    rw [Real.dist_eq]
    by_cases hx : 0 < f x
    · simpa only [u, if_pos hx, sub_sub_cancel, abs_of_pos (hr n)] using hn
    · simpa [u, hx] using hε
  · intro h
    obtain ⟨a, ha, ha'⟩ := hf (-1) 0 (by norm_num) (-1) (by norm_num)
    obtain ⟨b, hb, hb'⟩ := hf 0 1 zero_lt_one 1 one_ne_zero
    have hd : (0 : ℝ) ∈ uIoo (f a) (f b) := by
      rw [ha', hb', uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      norm_num
    obtain ⟨c, _, hc⟩ := h a (mem_univ _) b (mem_univ _) (ha.2.trans hb.1) 0 hd
    by_cases hgc : g c = 0 <;> simp [f, hgc] at hc

abbrev UniformLimitCanLoseIntermediateValues := p329_l11

theorem p329_l14 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) : ContinuousAt f x ↔ Tendsto f (𝓝[≠] x) (𝓝 (f x)) := by
  exact continuousAt_iff_punctured_nhds

abbrev PointLimitCriterionInTopologicalSpaces := @p329_l14

theorem p329_l15 {X Y : Type*} [TopologicalSpace X] [LinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {A : Set X} (hA : IsPreconnected A)
    {f : X → Y} (hf : ContinuousOn f A) {a b : X} (ha : a ∈ A) (hb : b ∈ A) :
    uIoo (f a) (f b) ⊆ f '' A := by
  rcases le_total (f a) (f b) with h | h
  · rw [uIoo_of_le h]
    exact Ioo_subset_Icc_self.trans (hA.intermediate_value ha hb hf)
  · rw [uIoo_of_ge h]
    exact Ioo_subset_Icc_self.trans (hA.intermediate_value hb ha hf)

abbrev IntermediateValuesOnPreconnectedSpaces := @p329_l15

end Bruckner.ElementaryRealAnalysis.Chapter05
