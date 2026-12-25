import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Products

/-!
## Fubini's theorem for a product built from rectangle covers, pp. 231–232

The rectangle identities alone do not determine the product outside
the σ-finite case. Here we use the countable covers of finite price
provided by the construction of p. 231.

Cover each superlevel set of the absolute value of the integrand.
A rectangle of finite price either has both factors of finite measure
or lies in a null strip. After discarding those strips, restrict both
factors to the resulting countable unions. The product there is the
usual σ-finite product. This supplied argument uses no finiteness
assumption on the original spaces.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Set Filter
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

namespace RectangleProduct
open Function

variable {ρ : Measure (X × Y)} {f : X × Y → ℝ}

/-- Collect the finite-measure members of a countable family. -/
def finitePart {ι : Type} (μ : Measure X) (A : ι → Set X) :=
  ⋃ i, if μ (A i) < ∞ then A i else ∅

lemma finitePartProperties {ι : Type} [Countable ι] [Nonempty ι]
    (μ : Measure X) {A : ι → Set X} (meas : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (finitePart μ A) ∧ SigmaFinite (μ.restrict (finitePart μ A)) := by
  classical
  let B (i : ι) := if μ (A i) < ∞ then A i else ∅
  have m : MeasurableSet (finitePart μ A) := by
    apply MeasurableSet.iUnion
    intro i
    split_ifs
    · exact meas i
    exact MeasurableSet.empty
  refine ⟨m, Measure.sigmaFinite_of_countable
    (countable_range fun i => B i ∪ (finitePart μ A)ᶜ) ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [Measure.restrict_apply' m]
    apply lt_of_le_of_lt (measure_mono (show (B i ∪ (finitePart μ A)ᶜ) ∩ finitePart μ A ⊆ B i from
      fun _ h => h.1.resolve_right fun outside => outside h.2))
    unfold B
    split_ifs with h
    · exact h
    simp
  rw [sUnion_range]
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ finitePart μ A
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
  exact mem_iUnion.mpr ⟨Classical.arbitrary ι,Or.inr hx⟩

def nullPart {ι : Type} (μ : Measure X) (A : ι → Set X) :=
  ⋃ i, if μ (A i) = 0 then A i else ∅

lemma nullPartProperties {ι : Type} [Countable ι] (μ : Measure X)
    {A : ι → Set X} (meas : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (nullPart μ A) ∧ μ (nullPart μ A) = 0 := by
  constructor
  · apply MeasurableSet.iUnion
    intro i
    split_ifs
    · exact meas i
    exact MeasurableSet.empty
  exact measure_iUnion_null fun i => by split_ifs with h <;> simp [*]

lemma coverSupport (h : RectangleProduct μ ν ρ) (int : Integrable f ρ) :
    ∃ (A : ℕ × ℕ → Set X) (B : ℕ × ℕ → Set Y),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ μ (A i) * ν (B i) < ∞) ∧
      support f ⊆ ⋃ i, A i ×ˢ B i := by
  let s (n : ℕ) := {p | 1 / ((n : ℝ) + 1) < ‖f p‖}
  have finite (n) : ρ (s n) < ∞ := int.norm.measure_gt_lt_top (by positivity)
  choose A B meas covers using fun n => h.covers (s n) (finite n)
  refine ⟨fun i => A i.1 i.2, fun i => B i.1 i.2, fun i => meas _ _, ?_⟩
  intro p hp
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hp)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (covers n (show p ∈ s n from hn))
  exact mem_iUnion.mpr ⟨(n,i),hi⟩

/-- Both factors become σ-finite after removing the null strips
and restricting to the countably many contributing coordinates. -/
structure Localization (μ : Measure X) (ν : Measure Y) (f : X × Y → ℝ) where
  A : Set X
  B : Set Y
  U : Set X
  V : Set Y
  left : MeasurableSet A
  right : MeasurableSet B
  sigmaLeft : SigmaFinite (μ.restrict A)
  sigmaRight : SigmaFinite (ν.restrict B)
  stripLeft : MeasurableSet U
  stripRight : MeasurableSet V
  nullLeft : μ U = 0
  nullRight : ν V = 0
  supportOn : ∀ x ∉ U, ∀ y ∉ V, f (x,y) ≠ 0 → x ∈ A ∧ y ∈ B

lemma localization (h : RectangleProduct μ ν ρ) (int : Integrable f ρ) :
    Nonempty (Localization μ ν f) := by
  obtain ⟨A,B,meas,cov⟩ := h.coverSupport int
  obtain ⟨ma,sa⟩ := finitePartProperties μ (A := A) (fun i => (meas i).1)
  obtain ⟨mb,sb⟩ := finitePartProperties ν (A := B) (fun i => (meas i).2.1)
  obtain ⟨mu,zu⟩ := nullPartProperties μ (A := A) (fun i => (meas i).1)
  obtain ⟨mv,zv⟩ := nullPartProperties ν (A := B) (fun i => (meas i).2.1)
  refine ⟨⟨_,_,_,_,ma,mb,sa,sb,mu,mv,zu,zv,?_⟩⟩
  intro x hx y hy nz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov (show (x,y) ∈ support f from nz))
  have xa : x ∈ A i := hi.1
  have yb : y ∈ B i := hi.2
  have na : μ (A i) ≠ 0 := fun zero => hx (mem_iUnion.mpr ⟨i,by simpa [zero]⟩)
  have nb : ν (B i) ≠ 0 := fun zero => hy (mem_iUnion.mpr ⟨i,by simpa [zero]⟩)
  have small := (meas i).2.2.ne
  have fa : μ (A i) < ∞ :=
    lt_top_iff_ne_top.mpr fun top => small (ENNReal.mul_eq_top.mpr (Or.inr ⟨top,nb⟩))
  have fb : ν (B i) < ∞ :=
    lt_top_iff_ne_top.mpr fun top => small (ENNReal.mul_eq_top.mpr (Or.inl ⟨na,top⟩))
  exact ⟨mem_iUnion.mpr ⟨i,by simpa [fa]⟩, mem_iUnion.mpr ⟨i,by simpa [fb]⟩⟩

variable (L : Localization μ ν f)

lemma restrictEq (h : RectangleProduct μ ν ρ) :
    (μ.restrict L.A).prod (ν.restrict L.B) = ρ.restrict (L.A ×ˢ L.B) := by
  letI := L.sigmaLeft
  letI := L.sigmaRight
  apply Measure.prod_eq
  intro S T hs ht
  rw [Measure.restrict_apply (hs.prod ht), Measure.restrict_apply hs, Measure.restrict_apply ht,
    Set.prod_inter_prod, h.mass _ _ (hs.inter L.left) (ht.inter L.right)]

def Localization.swap : Localization ν μ (fun p => f (p.2,p.1)) where
  A := L.B
  B := L.A
  U := L.V
  V := L.U
  left := L.right
  right := L.left
  sigmaLeft := L.sigmaRight
  sigmaRight := L.sigmaLeft
  stripLeft := L.stripRight
  stripRight := L.stripLeft
  nullLeft := L.nullRight
  nullRight := L.nullLeft
  supportOn := fun y hy x hx nz => (L.supportOn x hx y hy nz).symm

/-- Except over the negligible left strip, the entire section is
supported in the right factor up to a null set. It vanishes almost
everywhere if the left coordinate lies outside the restriction. -/
lemma Localization.sections :
    ∀ᵐ x ∂μ, ((fun y => f (x,y)) =ᵐ[ν] L.B.indicator (fun y => f (x,y))) ∧
      (x ∉ L.A → (fun y => f (x,y)) =ᵐ[ν] 0) := by
  have left : ∀ᵐ x ∂μ, x ∉ L.U := by simpa [ae_iff] using L.nullLeft
  have right : ∀ᵐ y ∂ν, y ∉ L.V := by simpa [ae_iff] using L.nullRight
  filter_upwards [left] with x hx
  constructor
  · filter_upwards [right] with y hy
    by_cases inside : y ∈ L.B
    · exact (indicator_of_mem inside (fun t => f (x,t))).symm
    rw [indicator_of_notMem inside]
    exact not_ne_iff.mp (fun nz => inside (L.supportOn x hx y hy nz).2)
  intro outside
  filter_upwards [right] with y hy
  exact not_ne_iff.mp (fun nz => outside (L.supportOn x hx y hy nz).1)

lemma Localization.sectionIntegrable
    (int : ∀ᵐ x ∂μ.restrict L.A, Integrable (fun y => f (x,y)) (ν.restrict L.B)) :
    ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν := by
  filter_upwards [L.sections, (ae_restrict_iff' L.left).mp int] with x h good
  by_cases hx : x ∈ L.A
  · exact ((integrable_indicator_iff L.right).mpr (good hx)).congr h.1.symm
  exact (integrable_zero _ _ _).congr (h.2 hx).symm

lemma integrableRestriction (h : RectangleProduct μ ν ρ) (int : Integrable f ρ) :
    Integrable f ((μ.restrict L.A).prod (ν.restrict L.B)) := by
  rw [restrictEq L h]
  exact int.integrableOn

/-- Integrability already tests measurability up to null sets.
Passing to the completed product therefore gives the same L¹ class. -/
lemma integrableCompletion {g : X → ℝ} :
    Integrable (fun x : NullMeasurableSpace X μ => g x) μ.completion ↔ Integrable g μ := by
  let e : NullMeasurableSpace X μ → X := id
  have me : Measurable e := fun _ h => h.nullMeasurableSet
  have measure : MeasurePreserving e μ.completion μ := by
    refine ⟨me, ?_⟩
    ext s hs
    rw [Measure.map_apply me hs]
    rfl
  refine ⟨fun int => ?_, fun int => measure.integrable_comp_of_integrable int⟩
  obtain ⟨r,hr,eq⟩ := int.aemeasurable
  have null : NullMeasurable (fun x : X => r x) μ := fun _ h => hr h
  have regular : AEMeasurable g μ := null.aemeasurable.congr eq.symm
  exact (measure.integrable_comp regular.aestronglyMeasurable).mp int

end RectangleProduct

/-- Theorem E.1.6(i) for the rectangle-cover product of p. 231.
No finiteness assumption on either original factor is needed.
Integrability uses almost-everywhere measurability throughout. -/
theorem theorem_E_1_6_i_covers {ρ : Measure (X × Y)} (h : RectangleProduct μ ν ρ)
    {f : X × Y → ℝ} (int : Integrable (fun p : NullMeasurableSpace (X × Y) ρ => f p) ρ.completion) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) := by
  have int := (RectangleProduct.integrableCompletion (μ := ρ) (g := f)).mp int
  obtain ⟨L⟩ := h.localization int
  letI := L.sigmaLeft
  letI := L.sigmaRight
  have restricted := h.integrableRestriction L int
  exact ⟨L.sectionIntegrable restricted.prod_right_ae, L.swap.sectionIntegrable restricted.prod_left_ae⟩

abbrev RectangleCoverFubiniSections := @theorem_E_1_6_i_covers

namespace RectangleProduct.Localization

variable {f : X × Y → ℝ} (L : Localization μ ν f)

/-- After integration in the second variable, the result agrees
almost everywhere with the zero extension of the inner integral
on the σ-finite subproduct. -/
lemma innerAlmostEverywhere :
    (fun x => ∫ y, f (x,y) ∂ν) =ᵐ[μ]
      L.A.indicator (fun x => ∫ y in L.B, f (x,y) ∂ν) := by
  filter_upwards [L.sections] with x same
  by_cases hx : x ∈ L.A
  · rw [indicator_of_mem hx, ← integral_indicator L.right]
    exact integral_congr_ae same.1
  rw [indicator_of_notMem hx, integral_congr_ae (same.2 hx)]
  exact integral_zero _ _

lemma integrableInner
    (h : Integrable (fun x => ∫ y in L.B, f (x,y) ∂ν) (μ.restrict L.A)) :
    Integrable (fun x => ∫ y, f (x,y) ∂ν) μ :=
  ((integrable_indicator_iff L.left).mpr h).congr L.innerAlmostEverywhere.symm

end RectangleProduct.Localization

/-- Theorem E.1.6(ii) for the completed rectangle-cover product.
Integrability on the restricted factors passes to the original ones
by the almost-everywhere identities in both directions. -/
theorem theorem_E_1_6_ii_covers {ρ : Measure (X × Y)} (h : RectangleProduct μ ν ρ)
    {f : X × Y → ℝ} (int : Integrable (fun p : NullMeasurableSpace (X × Y) ρ => f p) ρ.completion) :
    Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧
    Integrable (fun x => ∫ y, f (x,y) ∂ν) μ := by
  have int := (RectangleProduct.integrableCompletion (μ := ρ) (g := f)).mp int
  obtain ⟨L⟩ := h.localization int
  letI := L.sigmaLeft
  letI := L.sigmaRight
  have restricted := h.integrableRestriction L int
  exact ⟨L.swap.integrableInner restricted.integral_prod_right,
    L.integrableInner restricted.integral_prod_left⟩

abbrev RectangleCoverIntegrableIntegrals := @theorem_E_1_6_ii_covers

namespace RectangleProduct

/-- Completing the measure does not change the integral. The
identity into the original measurable space preserves the measure. -/
lemma integralCompletion {g : X → ℝ} (int : Integrable g μ) :
    (∫ x : NullMeasurableSpace X μ, g x ∂μ.completion) = ∫ x, g x ∂μ := by
  let e : NullMeasurableSpace X μ → X := id
  have me : Measurable e := fun _ h => h.nullMeasurableSet
  have mapped : μ.completion.map e = μ := by
    ext s hs
    rw [Measure.map_apply me hs]
    rfl
  have h : AEStronglyMeasurable g (μ.completion.map e) := mapped.symm ▸ int.aestronglyMeasurable
  have eq := integral_map me.aemeasurable h
  rw [mapped] at eq
  exact eq.symm

variable {ρ : Measure (X × Y)} {f : X × Y → ℝ} (L : Localization μ ν f)

/-- The two omitted strips are product-null even when the other
factor has infinite mass. Thus restriction leaves the integral unchanged. -/
lemma integralRestriction (h : RectangleProduct μ ν ρ) :
    (∫ p, f p ∂ρ) = ∫ p, f p ∂((μ.restrict L.A).prod (ν.restrict L.B)) := by
  rw [restrictEq L h, ← integral_indicator (L.left.prod L.right)]
  have left : ∀ᵐ p ∂ρ, p ∉ L.U ×ˢ univ := by
    simp only [ae_iff, not_not, setOf_mem_eq]
    rw [h.mass _ _ L.stripLeft MeasurableSet.univ, L.nullLeft, zero_mul]
  have right : ∀ᵐ p ∂ρ, p ∉ univ ×ˢ L.V := by
    simp only [ae_iff, not_not, setOf_mem_eq]
    rw [h.mass _ _ MeasurableSet.univ L.stripRight, L.nullRight, mul_zero]
  apply integral_congr_ae
  filter_upwards [left, right] with p hx hy
  by_cases inside : p ∈ L.A ×ˢ L.B
  · exact (indicator_of_mem inside f).symm
  rw [indicator_of_notMem inside]
  exact not_ne_iff.mp fun nz => inside (L.supportOn p.1
    (fun h => hx ⟨h,mem_univ _⟩) p.2 (fun h => hy ⟨mem_univ _,h⟩) nz)

lemma Localization.iteratedRestriction :
    (∫ x, ∫ y, f (x,y) ∂ν ∂μ) = ∫ x in L.A, ∫ y in L.B, f (x,y) ∂ν ∂μ := by
  rw [integral_congr_ae L.innerAlmostEverywhere, integral_indicator L.left]

end RectangleProduct

/-- Theorem E.1.6(iii) for the completed rectangle-cover product.
All three integrals reduce to their counterparts on the same σ-finite
subproduct, so Fubini there gives both equalities. -/
theorem theorem_E_1_6_iii_covers {ρ : Measure (X × Y)} (h : RectangleProduct μ ν ρ)
    {f : X × Y → ℝ} (int : Integrable (fun p : NullMeasurableSpace (X × Y) ρ => f p) ρ.completion) :
    (∫ p : NullMeasurableSpace (X × Y) ρ, f p ∂ρ.completion) =
      (∫ y, ∫ x, f (x,y) ∂μ ∂ν) ∧
    (∫ p : NullMeasurableSpace (X × Y) ρ, f p ∂ρ.completion) =
      ∫ x, ∫ y, f (x,y) ∂ν ∂μ := by
  have int := (RectangleProduct.integrableCompletion (μ := ρ) (g := f)).mp int
  obtain ⟨L⟩ := h.localization int
  letI := L.sigmaLeft
  letI := L.sigmaRight
  have restricted := h.integrableRestriction L int
  have eq := (RectangleProduct.integralCompletion int).trans (h.integralRestriction L)
  exact ⟨eq.trans ((integral_prod_symm f restricted).trans L.swap.iteratedRestriction.symm),
    eq.trans ((integral_prod f restricted).trans L.iteratedRestriction.symm)⟩

abbrev RectangleCoverFubiniBothOrders := @theorem_E_1_6_iii_covers

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
