import Tao.Analysis2.Chapter08.SquareSections

/-! PDF 202. A box is the product of two open sides. A section
is either the second side or empty. Integrate in either order. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Analysis1.Chapter11
open scoped Classical ENNReal

variable {n : ℕ} {Ω E : Set (Coordinates n)} {f : Coordinates n → ℝ≥0∞}

theorem measurableScale (hf : NonnegativeMeasurable Ω f) {a : ℝ} (ha : 0 ≤ a) :
    NonnegativeMeasurable Ω (fun x => ENNReal.ofReal a * f x) := by
  obtain ⟨s,hs⟩ := approximants hf
  apply Approximates.measurable (s := fun k x => a * s k x)
  refine ⟨fun k => (lemma_8_1_3 (hs.simple k) (hs.simple k) a).2,
    fun k x hx => mul_nonneg ha (hs.nonneg k x hx),
    fun x hx _ _ h => mul_le_mul_of_nonneg_left (hs.increasing x hx h) ha,?_⟩
  intro x hx
  dsimp only
  rw [← hs.limit hx,ENNReal.mul_iSup]
  exact iSup_congr fun _ => ENNReal.ofReal_mul ha

theorem scaleIntegral (hΩ : Lebesgue Ω) (f : Coordinates n → ℝ≥0∞)
    {a : ℝ} (ha : 0 ≤ a) :
    nonnegativeIntegral Ω (fun x => ENNReal.ofReal a * f x) =
      ENNReal.ofReal a * nonnegativeIntegral Ω f := by
  rcases ha.eq_or_lt with rfl|h
  · simp [integralZero hΩ]
  exact proposition_8_2_6_b Ω f h

theorem indicatorRestriction (hΩ : Lebesgue Ω) (he : Lebesgue E) :
    NonnegativeMeasurable Ω (indicatorValue E) ∧
    nonnegativeIntegral Ω (indicatorValue E) = outer (Ω ∩ E) := by
  obtain ⟨hm,hi⟩ := indicatorFacts hΩ (lemma_7_4_4_c hΩ he).1 inter_subset_left
  have eq : EqOn (indicatorValue (Ω ∩ E)) (indicatorValue E) Ω := by
    intro x hx
    by_cases he : x ∈ E <;> simp [indicatorValue,hx,he]
  exact ⟨measurableCongr hm eq,(integralCongr eq).symm.trans hi⟩

def axis (rev : Bool) : Fin 2 := if rev then 1 else 0
def openSide (rev : Bool) (B : BoxData 2) :=
  onLine (Ioo (B.lo (axis rev)) (B.hi (axis rev)))

def innerIntegral (rev : Bool) (X : Set Line) (f : Plane → ℝ≥0∞) (x : Line) :=
  nonnegativeIntegral X (fun y => f (pointInOrder rev x y))

def iterated (rev : Bool) (X : Set Line) (f : Plane → ℝ≥0∞) :=
  nonnegativeIntegral X (innerIntegral rev X f)

theorem sideMeasurable (rev : Bool) (B : BoxData 2) : Lebesgue (openSide rev B) :=
  (p197_l39 boxOO).1

theorem sideFinite (rev : Bool) (B : BoxData 2) : outer (openSide rev B) < ∞ :=
  (intervalCost (B.ordered (axis rev))).trans_lt ENNReal.ofReal_lt_top

theorem p202_l19 (rev : Bool) (B : BoxData 2) (x y : Line) :
    pointInOrder rev x y ∈ inside B ↔ x ∈ openSide rev B ∧ y ∈ openSide (!rev) B := by
  have h (p : Plane) : p ∈ inside B ↔
      p 0 ∈ Ioo (B.lo 0) (B.hi 0) ∧ p 1 ∈ Ioo (B.lo 1) (B.hi 1) := by
    constructor
    · exact fun hp => ⟨hp 0,hp 1⟩
    rintro ⟨ha,hb⟩ i
    fin_cases i
    · exact ha
    · exact hb
  rw [h]
  cases rev
  · rfl
  · exact and_comm

abbrev RectangleMembership := p202_l19

theorem p202_l23 (rev : Bool) (B : BoxData 2) :
    cost B = outer (openSide rev B) * outer (openSide (!rev) B) := by
  change cost B = outerLine _ * outerLine _
  rw [intervalCost (B.ordered (axis rev)),intervalCost (B.ordered (axis (!rev))),
    cost,p161_l42,ENNReal.ofReal_mul (sub_nonneg.mpr (B.ordered 0))]
  cases rev
  · rfl
  · exact mul_comm _ _

abbrev RectangleCostAsLengths := p202_l23

theorem p202_l29 (rev : Bool) (B : BoxData 2) :
    cost B = nonnegativeIntegral (openSide rev B) (fun _ =>
      nonnegativeIntegral (openSide (!rev) B) (fun _ => 1)) := by
  rw [p202_l23 rev,p159_l11_constructed (sideMeasurable (!rev) B)]
  have h := scaleIntegral (sideMeasurable rev B) (fun _ => 1)
    (show 0 ≤ (outer (openSide (!rev) B)).toReal from ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (sideFinite (!rev) B).ne,mul_one,
    p159_l11_constructed (sideMeasurable rev B)] at h
  exact (mul_comm _ _).trans h.symm

abbrev RectangleIteratedOverSides := p202_l29

end

end Tao.Analysis2.Chapter08
