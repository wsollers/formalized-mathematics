import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §§13.10–11. An equation represented by a fixed point, the scalar
linear example, and the iteration for a zero on a closed interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Function Set
open scoped NNReal Topology

section Representation

theorem p890_l07 {E : Type*} [AddCommGroup E] (g : E → E) (b x : E) :
    g x = b ↔ IsFixedPt (fun y => y - g y + b) x := by
  change g x = b ↔ x - g x + b = x
  constructor
  · rintro rfl
    exact sub_add_cancel _ _
  · intro h
    exact add_left_cancel ((sub_add_cancel x (g x)).trans h.symm)

abbrev EquationAsFixedPointByResidualCorrection := @p890_l07

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  {A : X → X} {k : ℝ≥0} {P : X → Prop}

theorem p893_l13 (h : ∀ x, P x ↔ IsFixedPt A x) (hk : ContractingWith k A) :
    ∃! x, P x :=
  ⟨ContractingWith.fixedPoint A hk, (h _).mpr hk.fixedPoint_isFixedPt,
    fun x hx => hk.fixedPoint_unique ((h x).mp hx)⟩

abbrev UniqueSolutionByFixedPointRepresentation := @p893_l13

theorem p894_l08 (h : ∀ x, P x ↔ IsFixedPt A x) (hk : ContractingWith k A)
    {y : X} (hy : P y) (x : X) : Tendsto (fun m => A^[m] x) atTop (𝓝 y) := by
  rw [hk.fixedPoint_unique ((h y).mp hy)]
  exact hk.tendsto_iterate_fixedPoint x

abbrev SuccessiveApproximationsConvergeToSolution := @p894_l08

end Representation

def p890_l19 (a b x : ℝ) : ℝ := (1 - a) * x + b

abbrev ScalarEquationStep := p890_l19

theorem example_13_78 (a b x : ℝ) :
    a * x = b ↔ IsFixedPt (ScalarEquationStep a b) x := by
  have he : ScalarEquationStep a b = fun y => y - a * y + b := by
    funext y
    change (1 - a) * y + b = _
    ring
  rw [he]
  exact p890_l07 (fun y => a * y) b x

abbrev ScalarEquationAsFixedPoint := example_13_78

theorem p894_l19 (a b x y : ℝ) :
    dist (ScalarEquationStep a b x) (ScalarEquationStep a b y) = |1 - a| * dist x y := by
  rw [Real.dist_eq, Real.dist_eq, ← abs_mul]
  congr 1
  change (1 - a) * x + b - ((1 - a) * y + b) = (1 - a) * (x - y)
  ring

abbrev ScalarStepDistanceFactor := p894_l19

theorem p894_l23 (a b : ℝ) :
    (∃ k : ℝ≥0, ContractingWith k (ScalarEquationStep a b)) ↔ |1 - a| < 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have h := hk.dist_le_mul 1 0
    rw [p894_l19] at h
    have h' : |1 - a| ≤ (k : ℝ) := by simpa [Real.dist_eq] using h
    exact h'.trans_lt (NNReal.coe_lt_one.mpr hk.1)
  · intro h
    exact ⟨_, Real.toNNReal_lt_one.mpr h,
      LipschitzWith.of_dist_le' fun x y => (p894_l19 a b x y).le⟩

abbrev ScalarStepContractsIffSlopeSmall := p894_l23

theorem example_13_83 (a b : ℝ) :
    ((∃ k : ℝ≥0, ContractingWith k (ScalarEquationStep a b)) ↔ 0 < a ∧ a < 2) ∧
      (0 < a → a < 2 → ∃! x : ℝ, a * x = b) := by
  have h : |1 - a| < 1 ↔ 0 < a ∧ a < 2 := by
    rw [abs_lt]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  refine ⟨(p894_l23 a b).trans h, fun ha ha' => ?_⟩
  obtain ⟨k, hk⟩ := (p894_l23 a b).mpr (h.mpr ⟨ha, ha'⟩)
  exact p893_l13 (example_13_78 a b) hk

abbrev ScalarBanachRangeAndUniqueSolution := example_13_83

theorem p894_l25 (a b : ℝ) :
    (a ≠ 0 → ∀ x : ℝ, a * x = b ↔ x = b / a) ∧
    (a = 0 → b ≠ 0 → ¬ ∃ x : ℝ, a * x = b) ∧
    (a = 0 → b = 0 → ∀ x : ℝ, a * x = b) := by
  refine ⟨fun ha x => ?_, ?_, ?_⟩
  · rw [eq_div_iff ha, mul_comm a x]
  · rintro rfl hb ⟨x, hx⟩
    exact hb (hx.symm.trans (zero_mul _))
  · rintro rfl rfl x
    exact zero_mul _

abbrev AllCasesOfTheScalarEquation := p894_l25

theorem p895_l04 : (∃! x : ℝ, IsFixedPt (ScalarEquationStep 2 0) x) ∧
    ¬ ∃ k : ℝ≥0, ContractingWith k (ScalarEquationStep 2 0) := by
  constructor
  · refine ⟨0, (example_13_78 _ _ _).mp (mul_zero _), fun x hx => ?_⟩
    linarith [(example_13_78 _ _ _).mpr hx]
  · rw [p894_l23]
    norm_num

abbrev UniqueFixedPointNeedNotRequireContraction := p895_l04

theorem exercise_13_10_1 (a b : ℝ) :
    ((∃ k : ℝ≥0, ContractingWith k (ScalarEquationStep a b)) ↔ 0 < a ∧ a < 2) ∧
    (0 < a → a < 2 → ∀ x : ℝ,
      (∀ n : ℕ, (ScalarEquationStep a b)^[n] x = b / a + (1 - a) ^ n * (x - b / a)) ∧
      Tendsto (fun n => (ScalarEquationStep a b)^[n] x) atTop (𝓝 (b / a))) := by
  refine ⟨(example_13_83 a b).1, fun ha ha' x => ?_⟩
  obtain ⟨k, hk⟩ := (example_13_83 a b).1.mpr ⟨ha, ha'⟩
  have hs := ((p894_l25 a b).1 ha.ne' (b / a)).mpr rfl
  refine ⟨?_, p894_l08 (example_13_78 a b) hk hs x⟩
  intro n
  induction n with
  | zero => rw [iterate_zero_apply, pow_zero]; ring
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ]
    change (1 - a) * _ + b = _
    linear_combination -hs

abbrev ScalarContractionAndExactIterates := exercise_13_10_1

/- The two vertices of each step of the graphical construction are on
the graph and the diagonal, with the same second coordinate. -/
theorem note_351 (a b x : ℝ) :
    ((∃ k : ℝ≥0, ContractingWith k (ScalarEquationStep a b)) ↔ |1 - a| < 1) ∧
    (|1 - a| < 1 →
      let u := fun n : ℕ => (ScalarEquationStep a b)^[n] x
      (∀ n, u (n + 1) = (1 - a) * u n + b) ∧
      Tendsto (fun n => (u n, u (n + 1))) atTop (𝓝 (b / a, b / a)) ∧
      Tendsto (fun n => (u (n + 1), u (n + 1))) atTop (𝓝 (b / a, b / a))) := by
  refine ⟨p894_l23 a b, fun h => ?_⟩
  obtain ⟨ha, ha'⟩ := (example_13_83 a b).1.mp ((p894_l23 a b).mpr h)
  have ht := ((exercise_13_10_1 a b).2 ha ha' x).2
  have hs := (tendsto_add_atTop_iff_nat (f := fun n => (ScalarEquationStep a b)^[n] x) 1).mpr ht
  exact ⟨fun n => iterate_succ_apply' _ n x, ht.prodMk_nhds hs, hs.prodMk_nhds hs⟩

abbrev ScalarCobwebConvergesToDiagonalIntersection := note_351

section Interval

variable {a b c C : ℝ} {f D : ℝ → ℝ}

def p893_l29 (f : ℝ → ℝ) (C x : ℝ) := x - f x / C

abbrev ZeroFindingStep := p893_l29

theorem note_353 (hab : a < b) (ha : f a < 0) (hb : 0 < f b) (hc : 0 < c)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    (hD : ∀ x ∈ Icc a b, c ≤ D x ∧ D x ≤ C) :
    ∃ hs : MapsTo (ZeroFindingStep f C) (Icc a b) (Icc a b),
      ContractingWith (1 - c / C).toNNReal
        (hs.restrict (ZeroFindingStep f C) (Icc a b) (Icc a b)) ∧
      ∀ x, IsFixedPt (ZeroFindingStep f C) x ↔ f x = 0 := by
  have hca := hD a (left_mem_Icc.mpr hab.le)
  have hC : 0 < C := hc.trans_le (hca.1.trans hca.2)
  have dF : ∀ x ∈ Icc a b, HasDerivWithinAt (ZeroFindingStep f C)
      (1 - D x / C) (Icc a b) x :=
    fun x hx => (hasDerivWithinAt_id x _).sub ((hd x hx).div_const C)
  have hpos : ∀ x ∈ Icc a b, 0 ≤ 1 - D x / C :=
    fun x hx => sub_nonneg.mpr ((div_le_one hC).mpr (hD x hx).2)
  have hmono : MonotoneOn (ZeroFindingStep f C) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 - D x / C) (convex_Icc _ _)
      (fun x hx => (dF x hx).continuousWithinAt)
      (fun x hx => (dF x (interior_subset hx)).mono interior_subset)
      (fun x hx => hpos x (interior_subset hx))
  have hs : MapsTo (ZeroFindingStep f C) (Icc a b) (Icc a b) := by
    intro x hx
    have hl : a ≤ ZeroFindingStep f C a := by
      change a ≤ a - f a / C
      linarith [div_neg_of_neg_of_pos ha hC]
    have hr : ZeroFindingStep f C b ≤ b := sub_le_self _ (div_pos hb hC).le
    exact ⟨hl.trans (hmono (left_mem_Icc.mpr hab.le) hx hx.1),
      (hmono hx (right_mem_Icc.mpr hab.le) hx.2).trans hr⟩
  refine ⟨hs, ⟨Real.toNNReal_lt_one.mpr (sub_lt_self _ (div_pos hc hC)), ?_⟩, ?_⟩
  · have hnorm : ∀ x ∈ Icc a b, ‖1 - D x / C‖ ≤ 1 - c / C := by
      intro x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos x hx)]
      exact sub_le_sub_left (div_le_div_of_nonneg_right (hD x hx).1 hC.le) _
    apply LipschitzWith.of_dist_le'
    intro x y
    change dist (ZeroFindingStep f C x.val) (ZeroFindingStep f C y.val) ≤
      (1 - c / C) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => 1 - D t / C) dF hnorm (convex_Icc _ _) y.property x.property
  · intro x
    change x - f x / C = x ↔ f x = 0
    constructor
    · intro h
      exact (div_eq_zero_iff.mp (show f x / C = 0 by linarith)).resolve_right hC.ne'
    · intro h
      rw [h, zero_div, sub_zero]

abbrev ZeroFindingStepContractsTheClosedInterval := @note_353

theorem exercise_13_10_3 (hab : a < b) (ha : f a < 0) (hb : 0 < f b) (hc : 0 < c)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    (hD : ∀ x ∈ Icc a b, c ≤ D x ∧ D x ≤ C) :
    ∃ z ∈ Icc a b, f z = 0 ∧ (∀ y ∈ Icc a b, f y = 0 → y = z) ∧
      ∀ x ∈ Icc a b, Tendsto (fun n => (ZeroFindingStep f C)^[n] x) atTop (𝓝 z) := by
  obtain ⟨hs, hk, he⟩ := note_353 hab ha hb hc hd hD
  have hcomp : IsComplete (Icc a b) := isClosed_Icc.isComplete
  obtain ⟨z, hz, hfz, _, _⟩ := hk.exists_fixedPoint' hcomp hs
    (left_mem_Icc.mpr hab.le) (edist_ne_top _ _)
  have hu (y : ℝ) (hy : y ∈ Icc a b) (hfy : IsFixedPt (ZeroFindingStep f C) y) :
      y = z := by
    have eq := hk.fixedPoint_unique' (x := ⟨y, hy⟩) (y := ⟨z, hz⟩)
      (Subtype.ext hfy.eq) (Subtype.ext hfz.eq)
    exact congrArg Subtype.val eq
  refine ⟨z, hz, (he z).mp hfz, fun y hy hy0 => hu y hy ((he y).mpr hy0), ?_⟩
  intro x hx
  obtain ⟨y, hy, hfy, ht, _⟩ := hk.exists_fixedPoint' hcomp hs hx (edist_ne_top _ _)
  rwa [hu y hy hfy] at ht

abbrev UniqueZeroByClosedIntervalIteration := @exercise_13_10_3

end Interval
end Bruckner.ElementaryRealAnalysis.Chapter13
