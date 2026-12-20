import Lebl.BasicAnalysis1.Chapter01.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

theorem p036_l08 (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
  split
  · exact abs_of_nonneg ‹_›
  · exact abs_of_neg (lt_of_not_ge ‹_›)
abbrev AbsoluteValueBySign := p036_l08

theorem proposition_1_3_1 (x y : ℝ) :
    (0 ≤ |x| ∧ (|x| = 0 ↔ x = 0)) ∧ |-x| = |x| ∧ |x * y| = |x| * |y| ∧
    |x| ^ 2 = x ^ 2 ∧ (|x| ≤ y ↔ -y ≤ x ∧ x ≤ y) ∧ -|x| ≤ x ∧ x ≤ |x| :=
  ⟨⟨abs_nonneg _, abs_eq_zero⟩, abs_neg _, abs_mul _ _, sq_abs _, abs_le, abs_le.mp le_rfl⟩
abbrev AbsoluteValueLaws := proposition_1_3_1

theorem proposition_1_3_2 (x y : ℝ) : |x + y| ≤ |x| + |y| := abs_add_le _ _
abbrev TriangleInequality := proposition_1_3_2

theorem corollary_1_3_3 (x y : ℝ) : abs (|x| - |y|) ≤ |x - y| ∧ |x - y| ≤ |x| + |y| :=
  ⟨abs_abs_sub_abs_le_abs_sub _ _, by simpa [sub_eq_add_neg] using abs_add_le x (-y)⟩
abbrev ReverseAndDifferenceTriangles := corollary_1_3_3

theorem corollary_1_3_4 (x : ℕ → ℝ) (n : ℕ) :
    |∑ i ∈ Finset.range n, x (i + 1)| ≤ ∑ i ∈ Finset.range n, |x (i + 1)| :=
  Finset.abs_sum_le_sum_abs _ _
abbrev FiniteTriangleInequality := corollary_1_3_4

def quad (x : ℝ) := x ^ 2 - 9 * x + 1
abbrev Segment := Icc (-1 : ℝ) 5

theorem p037_l43 {x y : ℝ} (h : |x| ≤ |y|) :
    |x| ^ 2 + 9 * |x| + 1 ≤ |y| ^ 2 + 9 * |y| + 1 := by
  nlinarith [abs_nonneg x]
abbrev QuadraticMajorantIncreases := @p037_l43

theorem example_1_3_5 {x : ℝ} (h : x ∈ Segment) :
    |quad x| ≤ |x| ^ 2 + 9 * |x| + 1 ∧ |x| ≤ 5 ∧ |quad x| ≤ 71 := by
  have hu : |quad x| ≤ |x| ^ 2 + 9 * |x| + 1 := by
    apply (abs_add_le (x ^ 2 - 9 * x) 1).trans
    have ht := (corollary_1_3_3 (x ^ 2) (9 * x)).2
    rw [abs_of_nonneg (sq_nonneg x), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at ht
    rw [abs_one, sq_abs]; linarith
  have ha : |x| ≤ 5 := abs_le.mpr ⟨by linarith [h.1], h.2⟩
  refine ⟨hu, ha, hu.trans ?_⟩
  simpa using (show |x| ^ 2 + 9 * |x| + 1 ≤ 71 by
    have := p037_l43 (y := 5) (by simpa using ha : |x| ≤ |(5 : ℝ)|)
    norm_num at this; rw [sq_abs]; linarith)
abbrev QuadraticTriangleEstimate := @example_1_3_5

variable {D : Type*} {f g : D → ℝ}

def definition_1_3_6 (f : D → ℝ) : Prop := ∃ M : ℝ, ∀ x, |f x| ≤ M
abbrev BoundedFunction := @definition_1_3_6

theorem p038_l12 :
    definition_1_3_6 (fun x : Segment => quad x) ∧ ¬ definition_1_3_6 quad := by
  refine ⟨⟨71, fun x => (example_1_3_5 x.property).2.2⟩, ?_⟩
  rintro ⟨M, h⟩
  have := (le_abs_self _).trans (h (-|M|))
  unfold quad at this
  nlinarith [le_abs_self M, abs_nonneg M, sq_nonneg |M|]
abbrev BoundednessDependsOnDomain := p038_l12

theorem rangeBounds (h : definition_1_3_6 f) : p024_l10 (range f) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨⟨M, ?_⟩, ⟨-M, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · exact (abs_le.mp (hM x)).2
  · exact (abs_le.mp (hM x)).1

theorem p038_l15 [Nonempty D] {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    -M ≤ iInf f ∧ iInf f ≤ iSup f ∧ iSup f ≤ M := by
  obtain ⟨hu, hl⟩ := rangeBounds (f := f) ⟨M, h⟩
  exact ⟨le_ciInf fun x => (abs_le.mp (h x)).1, ciInf_le_ciSup hl hu,
    ciSup_le fun x => (abs_le.mp (h x)).2⟩
abbrev RangeBetweenSymmetricBounds := @p038_l15

theorem p038_l22 (f : D → ℝ) : iSup f = sSup (range f) ∧ iInf f = sInf (range f) :=
  ⟨rfl, rfl⟩
abbrev FunctionExtremaNotation := @p038_l22

theorem p038_l30 :
    IsGreatest (quad '' Segment) 11 ∧ IsLeast (quad '' Segment) (-77 / 4) ∧
    IsGreatest ((fun x => |quad x|) '' Segment) (77 / 4) := by
  have hl (x : ℝ) : -77 / 4 ≤ quad x := by unfold quad; nlinarith [sq_nonneg (x - 9/2)]
  have hu {x : ℝ} (hx : x ∈ Segment) : quad x ≤ 11 := by
    unfold quad; nlinarith [hx.1, hx.2]
  refine ⟨⟨⟨-1, by norm_num [Segment], by norm_num [quad]⟩, ?_⟩,
    ⟨⟨9/2, by norm_num [Segment], by norm_num [quad]⟩, ?_⟩,
    ⟨⟨9/2, by norm_num [Segment], by norm_num [quad]⟩, ?_⟩⟩ <;>
    rintro _ ⟨x, hx, rfl⟩
  · exact hu hx
  · exact hl x
  · exact abs_le.mpr ⟨by linarith [hl x], by linarith [hu hx]⟩
abbrev ExactQuadraticExtrema := p038_l30

theorem proposition_1_3_7 [Nonempty D] (hf : definition_1_3_6 f) (hg : definition_1_3_6 g)
    (h : ∀ x, f x ≤ g x) : iSup f ≤ iSup g ∧ iInf f ≤ iInf g :=
  ⟨ciSup_le fun x => (h x).trans (le_ciSup (rangeBounds hg).1 x),
    le_ciInf fun x => (ciInf_le (rangeBounds hf).2 x).trans (h x)⟩
abbrev PointwiseComparisonOfBounds := @proposition_1_3_7

theorem p038_l63 (h : ∀ x, f x ≤ g x) :
    (⨆ x, (f x : EReal)) ≤ ⨆ x, (g x : EReal) ∧
    (⨅ x, (f x : EReal)) ≤ ⨅ x, (g x : EReal) :=
  ⟨iSup_mono fun x => EReal.coe_le_coe (h x), iInf_mono fun x => EReal.coe_le_coe (h x)⟩
abbrev ExtendedFunctionComparison := @p038_l63

theorem p039_l23 [Nonempty D] (h : ∀ x y, f x ≤ g y) :
    BddAbove (range f) ∧ BddBelow (range g) ∧ iSup f ≤ iInf g := by
  apply proposition_1_2_7 (range_nonempty _) (range_nonempty _)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact h x y
abbrev AllPairsComparison := @p039_l23

theorem exercise_1_3_1 (x y ε : ℝ) : |x - y| < ε ↔ x - ε < y ∧ y < x + ε := by
  rw [abs_lt]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
abbrev DistanceAsOpenInterval := exercise_1_3_1

theorem exercise_1_3_2_a (x y : ℝ) : max x y = (x + y + |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
abbrev MaxByAbsoluteValue := exercise_1_3_2_a

theorem exercise_1_3_2_b (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
abbrev MinByAbsoluteValue := exercise_1_3_2_b

theorem exercise_1_3_3 {x : ℝ} (h : x ∈ Icc (-2 : ℝ) 10) :
    |x ^ 3 - x ^ 2 + 8 * x| ≤ 1180 := by
  have hx : |x| ≤ 10 := abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) hx 3
  apply (abs_add_le _ _).trans
  apply (add_le_add (corollary_1_3_3 _ _).2 le_rfl).trans
  rw [abs_pow, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith
abbrev CubicEstimate := @exercise_1_3_3

theorem exercise_1_3_4 [Nonempty D] (hf : definition_1_3_6 f) (hg : definition_1_3_6 g)
    (h : ∀ x, f x ≤ g x) : iInf f ≤ iInf g := (proposition_1_3_7 hf hg h).2
abbrev PointwiseInfimumOrder := @exercise_1_3_4

theorem exercise_1_3_5_a [Nonempty D] (h : ∀ x y, f x ≤ g y) :
    iSup f ≤ iInf g := (p039_l23 h).2.2
abbrev AllPairsExtremaOrder := @exercise_1_3_5_a

def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem bitFacts : definition_1_3_6 bit ∧ iSup bit = 1 ∧ iInf bit = 0 := by
  have h : definition_1_3_6 bit := ⟨1, fun b => by cases b <;> norm_num [bit]⟩
  exact ⟨h, le_antisymm (ciSup_le fun b => by cases b <;> norm_num [bit])
    (le_ciSup (rangeBounds h).1 true),
    le_antisymm (ciInf_le (rangeBounds h).2 false)
      (le_ciInf fun b => by cases b <;> norm_num [bit])⟩

theorem exercise_1_3_5_b : definition_1_3_6 bit ∧ (∀ b, bit b ≤ bit b) ∧ iInf bit < iSup bit :=
  ⟨bitFacts.1, fun _ => le_rfl, by rw [bitFacts.2.1, bitFacts.2.2]; norm_num⟩
abbrev PointwiseOrderCounterexample := exercise_1_3_5_b

theorem exercise_1_3_6 (h : ∀ x, f x ≤ g x) :
    sSup (extended (range f)) ≤ sSup (extended (range g)) ∧
    sInf (extended (range f)) ≤ sInf (extended (range g)) := by
  simpa only [extended, ← Set.range_comp, Function.comp_def, iSup, iInf] using p038_l63 h
abbrev UnboundedFunctionComparison := @exercise_1_3_6

theorem exercise_1_3_8_a (α : ℝ) (hf : definition_1_3_6 f) :
    definition_1_3_6 (fun x => α * f x) := by
  obtain ⟨M, h⟩ := hf
  exact ⟨|α| * M, fun x => (abs_mul α (f x)).le.trans (mul_le_mul_of_nonneg_left (h x) (abs_nonneg _))⟩
abbrev BoundedScalarMultiple := @exercise_1_3_8_a

theorem exercise_1_3_8_b (hf : definition_1_3_6 f) (hg : definition_1_3_6 g) :
    definition_1_3_6 (f + g) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩
abbrev BoundedFunctionSum := @exercise_1_3_8_b

theorem exercise_1_3_7_a [Nonempty D] (hf : definition_1_3_6 f) (hg : definition_1_3_6 g) :
    iSup (f + g) ≤ iSup f + iSup g ∧ iInf f + iInf g ≤ iInf (f + g) :=
  ⟨ciSup_le fun x => add_le_add (le_ciSup (rangeBounds hf).1 x) (le_ciSup (rangeBounds hg).1 x),
    le_ciInf fun x => add_le_add (ciInf_le (rangeBounds hf).2 x) (ciInf_le (rangeBounds hg).2 x)⟩
abbrev BoundsOfPointwiseSums := @exercise_1_3_7_a

theorem exercise_1_3_7_b : ∃ f g : Bool → ℝ, definition_1_3_6 f ∧ definition_1_3_6 g ∧
    iSup (f + g) < iSup f + iSup g ∧ iInf f + iInf g < iInf (f + g) := by
  let g := fun b => bit (!b)
  have hg : definition_1_3_6 g := ⟨1, fun b => by cases b <;> norm_num [g, bit]⟩
  have h₁ : iSup (bit + g) ≤ 1 := ciSup_le fun b => by cases b <;> norm_num [g, bit]
  have h₂ : 1 ≤ iInf (bit + g) := le_ciInf fun b => by cases b <;> norm_num [g, bit]
  have h₃ : 1 ≤ iSup g := le_ciSup (rangeBounds hg).1 false
  have h₄ : iInf g ≤ 0 := ciInf_le (rangeBounds hg).2 true
  exact ⟨bit, g, bitFacts.1, hg, by linarith [bitFacts.2.1], by linarith [bitFacts.2.2]⟩
abbrev OppositeBitsStrictBounds := exercise_1_3_7_b

theorem exercise_1_3_9_a (hs : definition_1_3_6 (f + g)) (hg : definition_1_3_6 g) :
    definition_1_3_6 f := by
  obtain ⟨M, hM⟩ := hs
  obtain ⟨N, hN⟩ := hg
  refine ⟨M + N, fun x => ?_⟩
  simpa using ((corollary_1_3_3 ((f + g) x) (g x)).2.trans (add_le_add (hM x) (hN x)))
abbrev BoundedBySubtraction := @exercise_1_3_9_a

theorem exercise_1_3_9_b :
    ¬ definition_1_3_6 (id : ℝ → ℝ) ∧ ¬ definition_1_3_6 (fun x : ℝ => -x) ∧
      definition_1_3_6 (fun x : ℝ => x + -x) := by
  have hi : ¬ definition_1_3_6 (id : ℝ → ℝ) := by
    rintro ⟨M, h⟩
    have : |M + 1| ≤ M := h (M + 1)
    linarith [le_abs_self (M + 1)]
  exact ⟨hi, fun ⟨M, h⟩ => hi ⟨M, fun x => by simpa using h x⟩, 0, fun x => by simp⟩
abbrev CancellingUnboundedFunctions := exercise_1_3_9_b

theorem exercise_1_3_9_c (hf : definition_1_3_6 f) (hg : ¬ definition_1_3_6 g) :
    ¬ definition_1_3_6 (f + g) :=
  fun h => hg (exercise_1_3_9_a (by rw [add_comm]; exact h) hf)
abbrev UnboundedPlusBounded := @exercise_1_3_9_c

theorem exercise_1_3_9_d :
    ∃ (f : ℝ → ℝ) (α : ℝ), ¬ definition_1_3_6 f ∧ definition_1_3_6 (fun x => α * f x) :=
  ⟨id, 0, exercise_1_3_9_b.1, 0, fun x => by simp⟩
abbrev ZeroMultipleCounterexample := exercise_1_3_9_d

end Lebl.BasicAnalysis1.Chapter01
