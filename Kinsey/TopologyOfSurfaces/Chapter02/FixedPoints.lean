import Kinsey.TopologyOfSurfaces.Chapter01.Globe
import Kinsey.TopologyOfSurfaces.Chapter02.Connectedness
import Mathlib.Dynamics.FixedPoints.Topology

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Function Metric
noncomputable section

abbrev Segment01 := ↥(Icc (0:ℝ) 1)

theorem theorem_2_30 (f : Segment01 → Segment01) (h : Continuous f) :
    ∃ t, f t = t := by
  let a : Segment01 := ⟨0,le_rfl,zero_le_one⟩
  let b : Segment01 := ⟨1,zero_le_one,le_rfl⟩
  letI : PreconnectedSpace Segment01 := Subtype.preconnectedSpace theorem_2_28
  obtain ⟨x,hx⟩ := intermediate_value_univ₂ (a := b) (b := a)
    (continuous_subtype_val.comp h) continuous_subtype_val (f b).property.2 (f a).property.1
  exact ⟨x,Subtype.ext hx⟩
abbrev IntervalFixedPoint := theorem_2_30

theorem p037_l31 (a : ℝ) : (0 < a → a / |a| = 1) ∧ (a < 0 → a / |a| = -1) := by
  constructor
  · intro h; rw [abs_of_pos h,div_self h.ne']
  · intro h; rw [abs_of_neg h,div_neg,div_self h.ne]
abbrev SignQuotient := p037_l31

theorem p038_l02 {X : Type*} [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) (a b : X) (ha : 0 < f a) (hb : f b < 0) :
    Continuous (fun x => f x / |f x|) ∧ range (fun x => f x / |f x|) = {(-1:ℝ),1} := by
  refine ⟨hf.div hf.abs (fun x => (abs_pos.mpr (hn x)).ne'),?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rcases lt_or_gt_of_ne (hn x) with h | h
    · exact Or.inl ((p037_l31 _).2 h)
    · exact Or.inr ((p037_l31 _).1 h)
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨b,(p037_l31 _).2 hb⟩
    · exact ⟨a,(p037_l31 _).1 ha⟩
abbrev TwoValuedSignMap := @p038_l02

theorem p038_l05 : ¬ IsPreconnected ({(-1:ℝ),1} : Set ℝ) := by
  intro h
  obtain ⟨x,hx,he⟩ := h.intermediate_value (a := -1) (b := 1)
    (by simp) (by simp) continuousOn_id (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)
  change x = 0 at he
  norm_num [he] at hx
abbrev TwoSignsDisconnected := p038_l05

abbrev p038_l12 {X : Type*} (f : X → X) (x : X) := IsFixedPt f x
abbrev FixedPoint := @p038_l12

theorem exercise_2_32 {n : ℕ} {f : Point n → Point n} (h : Continuous f) :
    IsClosed (fixedPoints f) := isClosed_fixedPoints h
abbrev ClosedFixedLocus := @exercise_2_32

def definition_2_31 (X : Type*) [TopologicalSpace X] :=
  ∀ f : X → X, Continuous f → ∃ x, f x = x
abbrev FixedPointProperty := definition_2_31

theorem p038_l18 : definition_2_31 Segment01 := theorem_2_30
abbrev IntervalHasFixedPointProperty := p038_l18

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exercise_2_33 (e : Y ≃ₜ X) (h : definition_2_31 X) (g : Y → Y) (hg : Continuous g) :
    ∃ y, g y = y := by
  obtain ⟨x,hx⟩ := h (e ∘ g ∘ e.symm) (e.continuous.comp (hg.comp e.symm.continuous))
  exact ⟨e.symm x,e.injective (hx.trans (e.apply_symm_apply x).symm)⟩
abbrev ConjugateBack := @exercise_2_33

theorem theorem_2_32 (e : X ≃ₜ Y) : definition_2_31 X ↔ definition_2_31 Y :=
  ⟨exercise_2_33 e.symm,exercise_2_33 e⟩
abbrev FixedPointPropertyInvariant := @theorem_2_32

theorem p038_l26 (z : ℂ) : ‖z‖ = 1 ↔ z.re^2 + z.im^2 = 1 := by
  rw [← Complex.sq_norm_sub_sq_re z]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]
abbrev CircleEquation := p038_l26

theorem exercise_2_34_line : ¬ definition_2_31 ℝ := by
  intro h
  obtain ⟨x,hx⟩ := h (fun x => x+1) (by fun_prop)
  linarith
abbrev FixedPointFreeTranslation := exercise_2_34_line

theorem exercise_2_34_circle : ¬ definition_2_31 Circle := by
  intro h
  obtain ⟨z,hz⟩ := h Neg.neg continuous_neg
  exact z.neg_ne_self hz
abbrev FixedPointFreeHalfTurn := exercise_2_34_circle

abbrev p038_l29 (n : ℕ) := ↥(sphere (0 : Point (n+1)) 1)
abbrev UnitSphere := p038_l29

def definition_2_33 {n : ℕ} (x y : UnitSphere n) := y.val = -x.val
abbrev Antipodal := @definition_2_33

theorem figure_2_20 {n : ℕ} (x : UnitSphere n) :
    ∃ y, definition_2_33 x y ∧ dist x.val y.val = 2 := by
  have h : ‖x.val‖ = 1 := by simpa [mem_sphere] using x.property
  refine ⟨⟨-x.val,by simp [mem_sphere,h]⟩,rfl,?_⟩
  change dist x.val (-x.val) = 2
  rw [dist_eq_norm,sub_neg_eq_add,← two_smul ℝ x.val,norm_smul,h]
  norm_num
abbrev DiameterEndpoints := @figure_2_20

theorem theorem_2_34 {R : Set ℝ} (f : Circle → R) (h : Continuous f) :
    ∃ x : Circle, -x ≠ x ∧ f x = f (-x) := by
  obtain ⟨x,hx,he⟩ := Chapter01.p012_l23 _ (continuous_subtype_val.comp h)
  exact ⟨x,hx,Subtype.ext he⟩
abbrev CircleAntipodalCoincidence := @theorem_2_34

theorem p039_l14 (f : Circle → ℝ) (x : Circle) :
    (f (-x) - f (- -x)) / |f (-x) - f (- -x)| = -( (f x - f (-x)) / |f x - f (-x)|) := by
  rw [neg_neg,abs_sub_comm,← neg_div,neg_sub]
abbrev NormalizedDifferenceOdd := p039_l14

theorem p039_l16 : PreconnectedSpace Circle ∧
    ¬ ∃ g : Circle → ℝ, Continuous g ∧ range g = {(-1:ℝ),1} := by
  refine ⟨inferInstance,?_⟩
  rintro ⟨g,hg,e⟩
  exact p038_l05 (e ▸ isPreconnected_range hg)
abbrev NoTwoSignCircleSurjection := p039_l16

theorem corollary_2_35 {T : Type*} (temp : T → Circle → ℝ) (h : ∀ t, Continuous (temp t)) :
    ∀ t, ∃ x : Circle, -x ≠ x ∧ temp t x = temp t (-x) :=
  fun t => Chapter01.p012_l23 _ (h t)
abbrev OppositeEquatorialTemperatures := @corollary_2_35

end
end Kinsey.TopologyOfSurfaces.Chapter02
