import Tao.Analysis2.Chapter08.NonnegativeAddition
import Mathlib.Data.EReal.Inv

/-! PDF 192. Use the nonnegative extended codomain for the
magnitude and for each of the two disjoint parts. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → EReal}

def magnitude (f : Coordinates n → EReal) (x : Coordinates n) := (f x).abs

structure definition_8_3_1 (Ω : Set (Coordinates n)) (f : Coordinates n → EReal) : Prop where
  domain : Lebesgue Ω
  measurable : ExtendedMeasurable Ω f
  finite : nonnegativeIntegral Ω (magnitude f) < ∞

abbrev AbsolutelyIntegrable (Ω : Set (Coordinates n)) (f : Coordinates n → EReal) :=
  definition_8_3_1 Ω f

def positivePart (f : Coordinates n → EReal) (x : Coordinates n) := (f x).toENNReal
def negativePart (f : Coordinates n → EReal) (x : Coordinates n) := (-f x).toENNReal

theorem p192_l42 (f : Coordinates n → EReal) (x : Coordinates n) :
    (positivePart f x:EReal) = max (f x) 0 ∧ (negativePart f x:EReal) = -min (f x) 0 := by
  unfold positivePart negativePart
  rw [EReal.coe_toENNReal_eq_max,EReal.coe_toENNReal_eq_max,max_comm 0 (f x)]
  rcases le_total (f x) 0 with h|h
  · rw [min_eq_left h,max_eq_right (EReal.neg_nonneg.mpr h)]
    exact ⟨rfl,rfl⟩
  · rw [min_eq_right h,max_eq_left (EReal.neg_le_zero.mpr h),neg_zero]
    exact ⟨rfl,rfl⟩

abbrev PositiveAndNegativePartDefinitions := @p192_l42

theorem extendedClosedRay (hf : ExtendedMeasurable Ω f) (a : ℝ) :
    Lebesgue {x ∈ Ω | (a:EReal) ≤ f x} := by
  let E (q : {q : ℚ // (q:ℝ) < a}) := Ω ∩ f ⁻¹' Ioi ((q.val : ℝ) : EReal)
  have he : {x ∈ Ω | (a:EReal) ≤ f x} = ⋂ q, E q := by
    ext x
    rw [mem_iInter]
    constructor
    · rintro ⟨hx,ht⟩ q
      exact ⟨hx,(EReal.coe_lt_coe_iff.mpr q.property).trans_le ht⟩
    · intro hx
      obtain ⟨q,hq⟩ := exists_rat_lt a
      refine ⟨(hx ⟨q,hq⟩).1,le_of_not_gt ?_⟩
      intro hlt
      obtain ⟨r,hr,hr'⟩ := EReal.exists_rat_btwn_of_lt hlt
      exact hr.not_ge (le_of_lt (hx ⟨r,EReal.coe_lt_coe_iff.mp hr'⟩).2)
  rw [he]
  exact (lemma_7_4_9 (E := E) fun q => hf q.val).2

theorem extendedMeasurableNeg (hΩ : Lebesgue Ω) (hf : ExtendedMeasurable Ω f) :
    ExtendedMeasurable Ω (fun x => -f x) := by
  intro a
  have he : Ω ∩ (fun x => -f x) ⁻¹' Ioi (a:EReal) =
      Ω \ {x ∈ Ω | ((-a:ℝ):EReal) ≤ f x} := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx,EReal.lt_neg_comm]
    · simp [hx]
  rw [he]
  exact measurableDifference hΩ (extendedClosedRay hf _)

theorem measurablePositive (hΩ : Lebesgue Ω) (hf : ExtendedMeasurable Ω f) :
    NonnegativeMeasurable Ω (positivePart f) := by
  intro a
  have he : (fun x => (positivePart f x:EReal)) = fun x => max (f x) 0 :=
    funext fun x => (p192_l42 f x).1
  rw [he]
  by_cases ha : (a:EReal) < 0
  · have eq : Ω ∩ (fun x => max (f x) 0) ⁻¹' Ioi (a:EReal) = Ω := by
      ext x
      exact ⟨fun hx => hx.1,fun hx => ⟨hx,ha.trans_le (le_max_right _ _)⟩⟩
    rw [eq]
    exact hΩ
  · have eq : Ω ∩ (fun x => max (f x) 0) ⁻¹' Ioi (a:EReal) = Ω ∩ f ⁻¹' Ioi (a:EReal) := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_Ioi,lt_max_iff,ha,or_false]
    rw [eq]
    exact hf a

theorem p192_l48 (f : Coordinates n → EReal) (x : Coordinates n) :
    0 ≤ positivePart f x ∧ 0 ≤ negativePart f x ∧
    f x = (positivePart f x:EReal) - (negativePart f x:EReal) ∧
    magnitude f x = positivePart f x + negativePart f x := by
  refine ⟨bot_le,bot_le,?_,?_⟩
  · rw [(p192_l42 f x).1,(p192_l42 f x).2]
    rcases le_total (f x) 0 with h|h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h]
  · unfold magnitude positivePart negativePart
    generalize f x = a
    induction a with
    | bot => simp
    | top => simp
    | coe r =>
      rw [EReal.abs_def,← EReal.coe_neg,EReal.real_coe_toENNReal,EReal.real_coe_toENNReal]
      rcases le_total 0 r with h|h
      · rw [abs_of_nonneg h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),add_zero]
      · rw [abs_of_nonpos h,ENNReal.ofReal_of_nonpos h,zero_add]

abbrev SignedAndAbsoluteDecomposition := @p192_l48

theorem p192_l46 (hΩ : Lebesgue Ω) (hf : ExtendedMeasurable Ω f) :
    NonnegativeMeasurable Ω (positivePart f) ∧ NonnegativeMeasurable Ω (negativePart f) ∧
    NonnegativeMeasurable Ω (magnitude f) := by
  have hp := measurablePositive hΩ hf
  have hn := measurablePositive hΩ (extendedMeasurableNeg hΩ hf)
  exact ⟨hp,hn,measurableCongr (measurableAdd hp hn) fun x _ => (p192_l48 f x).2.2.2.symm⟩

abbrev MeasurablePartsAndMagnitude := @p192_l46

end

end Tao.Analysis2.Chapter08
