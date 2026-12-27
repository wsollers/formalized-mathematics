import Tao.Analysis2.Chapter05.ComplexPrimitive
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Substitution in Remark 5.2.2 (PDF 110). Pull each cut of a lower
step function back through the monotone map. On each resulting cell
the integral of the scaled derivative is the height times the length
of the image. Apply the same comparison to the negative function. -/

namespace Tao.Analysis2.Chapter05

open Chapter03 Set

variable {a b x y m A B : ℝ} {φ D f : ℝ → ℝ}

private def LowerApproximation (f : ℝ → ℝ) (a b A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s, s > A - ε ∧ s ∈ minorantAreas f a b

private lemma LowerApproximation.join (left : LowerApproximation f a m A)
    (right : LowerApproximation f m b B) : LowerApproximation f a b (A+B) := by
  intro ε positive
  obtain ⟨s, nearLeft, u, first, belowLeft⟩ := left _ (half_pos positive)
  obtain ⟨t, nearRight, v, second, belowRight⟩ := right _ (half_pos positive)
  let w := fun z => if z ≤ m then u z else v z
  have start : StepArea w a m s := first.congrOpen fun z hz => (if_pos hz.2.le).symm
  have finish : StepArea w m b t := second.congrOpen fun z hz => (if_neg hz.1.not_ge).symm
  refine ⟨s+t, by linarith, w, start.join finish, fun z hz => ?_⟩
  unfold w
  split
  · exact belowLeft z ⟨hz.1, by assumption⟩
  · exact belowRight z ⟨by grind, hz.2⟩

/-- Cut an approximating lower step at x and y. Neither discarded
piece exceeds the corresponding increment of the primitive. -/
private lemma lowerOnSegment (area : RiemannArea D a b A)
    (primitive : IntervalPrimitive a b D φ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (ordered : x ≤ y) : LowerApproximation D x y (φ y - φ x) := by
  have total := componentEndDifference area.ordered
    (by simpa only [ClosedIntervalArea, if_pos area.ordered] using area :
      ClosedIntervalArea D a b A) primitive
  intro ε positive
  obtain ⟨s, ⟨g, step, below⟩, close⟩ :=
    (lt_isLUB_iff area.lower).mp (show A - ε < A by linarith)
  obtain ⟨l, rest, first, tailArea, sum⟩ := step.cut hx
  obtain ⟨t, r, middle, last, remainder⟩ := tailArea.cut (show y ∈ Icc x b from ⟨ordered, hy.2⟩)
  have start : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have finish : Icc y b ⊆ Icc a b := Icc_subset_Icc hy.1 le_rfl
  have before := (encloseIncrement first
    (fun z hz => (primitive z (start hz)).2.mono start)).1 fun z hz => below z (start hz)
  have after := (encloseIncrement last
    (fun z hz => (primitive z (finish hz)).2.mono finish)).1 fun z hz => below z (finish hz)
  exact ⟨t, by linarith, g, middle, fun z hz => below z (Icc_subset_Icc hx.1 hy.2 hz)⟩

/-- The derivative vanishes wherever an interior point maps to an endpoint
of the image interval. This includes constant portions of a nonstrict map. -/
private lemma imageCellBound {c : ℝ} (monotone : MonotoneOn φ (Icc a b))
    (primitive : IntervalPrimitive a b D φ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (below : ∀ u ∈ Ioo (φ x) (φ y), c ≤ f u) {z : ℝ} (inside : z ∈ Ioo x y) :
    c * D z ≤ f (φ z) * D z := by
  have subset : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have member : z ∈ Icc a b := subset ⟨inside.1.le, inside.2.le⟩
  have neighborhood := Icc_mem_nhds inside.1 inside.2
  have slope := (primitive z member).2.hasDerivAt (Filter.mem_of_superset neighborhood subset)
  rcases (monotone hx member inside.1.le).eq_or_lt with left | left
  · have minimum : IsMinOn φ (Icc x y) z := fun t ht => left ▸ monotone hx (subset ht) ht.1
    rw [(minimum.isLocalMin neighborhood).hasDerivAt_eq_zero slope, mul_zero, mul_zero]
  rcases (monotone member hy inside.2.le).eq_or_lt with right | right
  · have maximum : IsMaxOn φ (Icc x y) z := fun t ht => right.symm ▸ monotone (subset ht) hy ht.2
    rw [(maximum.isLocalMax neighborhood).hasDerivAt_eq_zero slope, mul_zero, mul_zero]
  have nonnegative := (primitive z member).2.nonneg_of_monotoneOn
    (accPt_principal_iff_clusterPt.mpr (mem_closure_iff_clusterPt.mp (primitive z member).1)) monotone
  exact mul_le_mul_of_nonneg_right (below _ ⟨left, right⟩) nonnegative

private lemma pullMinorant {l r s : ℝ} {g : ℝ → ℝ}
    (monotone : MonotoneOn φ (Icc a b)) (primitive : IntervalPrimitive a b D φ)
    (area : RiemannArea D a b A) (step : StepArea g l r s)
    (below : ∀ u ∈ Icc l r, g u ≤ f u)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ordered : x ≤ y)
    (firstValue : φ x = l) (lastValue : φ y = r) :
    LowerApproximation (fun t => f (φ t) * D t) x y s := by
  induction step generalizing x y with
  | @constant l r c _ value =>
    subst l r
    have bound : ∀ u ∈ Ioo (φ x) (φ y), c ≤ f u :=
      fun u hu => (value u hu).symm.trans_le (below u ⟨hu.1.le, hu.2.le⟩)
    have scaled : IntervalPrimitive a b (fun t => c * D t) (fun t => c * φ t) :=
      fun t ht => ⟨(primitive t ht).1, (primitive t ht).2.const_mul c⟩
    intro ε positive
    obtain ⟨t, close, p, step, minorant⟩ :=
      lowerOnSegment (area.scale c) scaled hx hy ordered ε positive
    let q := fun z => if z ∈ Ioo x y then p z else f (φ z) * D z
    have same : StepArea q x y t := step.congrOpen fun z hz => (if_pos hz).symm
    refine ⟨t, by simpa only [mul_sub] using close, q, same, ?_⟩
    intro z hz
    unfold q
    split
    · exact (minorant z hz).trans (imageCellBound monotone primitive hx hy bound (by assumption))
    · exact le_rfl
  | @join l r m left right start finish before after =>
    have subset : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have continuous : ContinuousOn φ (Icc x y) :=
      fun t ht => (primitive t (subset ht)).2.continuousWithinAt.mono subset
    have between : m ∈ Icc (φ x) (φ y) := by
      rw [firstValue, lastValue]
      exact ⟨start.ordered, finish.ordered⟩
    obtain ⟨z, hz, value⟩ := intermediate_value_Icc ordered continuous between
    exact (before (fun u hu => below u (Icc_subset_Icc le_rfl finish.ordered hu))
      hx (subset hz) hz.1 firstValue value).join
        (after (fun u hu => below u (Icc_subset_Icc start.ordered le_rfl hu))
          (subset hz) hy hz.2 value lastValue)

private lemma substituteLower (monotone : MonotoneOn φ (Icc a b))
    (primitive : IntervalPrimitive a b D φ) (area : RiemannArea D a b A)
    (integral : RiemannArea f (φ a) (φ b) B) :
    LowerApproximation (fun t => f (φ t) * D t) a b B := by
  intro ε positive
  obtain ⟨s, ⟨g, step, below⟩, close⟩ :=
    (lt_isLUB_iff integral.lower).mp (show B - ε/2 < B by linarith)
  obtain ⟨t, near, lower⟩ := pullMinorant monotone primitive area step below
    (left_mem_Icc.mpr area.ordered) (right_mem_Icc.mpr area.ordered) area.ordered
    rfl rfl _ (half_pos positive)
  exact ⟨t, by linarith, lower⟩

private lemma realIncreasingSubstitution (monotone : MonotoneOn φ (Icc a b))
    (primitive : IntervalPrimitive a b D φ) (area : RiemannArea D a b A)
    (integral : RiemannArea f (φ a) (φ b) B) :
    RiemannArea (fun t => f (φ t) * D t) a b B := by
  obtain ⟨M, boundF⟩ := integral.bounded
  obtain ⟨N, boundD⟩ := area.bounded
  have left := left_mem_Icc.mpr area.ordered
  have right := right_mem_Icc.mpr area.ordered
  have bounded : ∃ K, ∀ t ∈ Icc a b, |f (φ t) * D t| ≤ K := by
    refine ⟨M*N, fun t ht => ?_⟩
    have inside : φ t ∈ Icc (φ a) (φ b) := ⟨monotone left ht ht.1, monotone ht right ht.2⟩
    rw [abs_mul]
    exact mul_le_mul (boundF _ inside) (boundD t ht) (abs_nonneg _)
      ((abs_nonneg _).trans (boundF _ inside))
  obtain ⟨lower, upper, order⟩ :=
    darbouxBounds (f := fun t => f (φ t) * D t) area.ordered bounded
  have first : B ≤ lowerDarboux (fun t => f (φ t) * D t) a b := by
    apply le_of_forall_pos_le_add
    intro ε positive
    obtain ⟨s, close, step⟩ := substituteLower monotone primitive area integral ε positive
    linarith only [close, lower.1 step]
  have second : upperDarboux (fun t => f (φ t) * D t) a b ≤ B := by
    apply le_of_forall_pos_le_add
    intro ε positive
    obtain ⟨s, close, g, step, below⟩ :=
      substituteLower monotone primitive area (integral.scale (-1)) ε positive
    have estimate : upperDarboux (fun t => f (φ t) * D t) a b ≤ -1 * s := by
      apply upper.1
      refine ⟨_, step.scale (-1), fun t ht => ?_⟩
      linarith only [below t ht]
    linarith only [close, estimate]
  rw [le_antisymm (order.trans second) first] at lower
  rw [le_antisymm second (first.trans order)] at upper
  exact ⟨area.ordered, bounded, lower, upper⟩

theorem p110_l36_increasing {g : ℝ → ℂ} {z : ℂ} (ordered : a ≤ b)
    (monotone : MonotoneOn φ (Icc a b)) (primitive : IntervalPrimitive a b D φ)
    (area : ClosedIntervalArea D a b A) (integral : ComplexArea (φ a) (φ b) g z) :
    ComplexArea a b (fun t => g (φ t) * (D t : ℂ)) z := by
  have image := monotone (left_mem_Icc.mpr ordered) (right_mem_Icc.mpr ordered) ordered
  simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos ordered, if_pos image]
    at area integral ⊢
  constructor
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using! realIncreasingSubstitution monotone primitive area integral.1
  · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      using! realIncreasingSubstitution monotone primitive area integral.2

abbrev ComplexIncreasingSubstitution := @p110_l36_increasing

end Tao.Analysis2.Chapter05
