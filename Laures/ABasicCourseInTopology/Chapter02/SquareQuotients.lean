import Laures.ABasicCourseInTopology.Chapter02.Pushout
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set Function
open scoped unitInterval

def turn (t : I) : Circle := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  (t.val : AddCircle (1 : ℝ))

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem p041_l28 (t : I) : turn t = Circle.exp (2 * Real.pi * t.val) := by
  rw [turn,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
abbrev UnitIntervalExponential := p041_l28

theorem turn_identification : IsQuotientMap turn := by
  have hc : Continuous turn := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).continuous.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  apply hc.isClosedMap.isQuotientMap hc
  intro z
  obtain ⟨a,rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective z
  have ha : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨t,ht,rfl⟩ := ha
  exact ⟨⟨t,by simpa [unitInterval] using ht⟩,rfl⟩

theorem turn_ends : turn 0 = turn 1 := by
  simp only [turn, Set.Icc.coe_zero,Set.Icc.coe_one,AddCircle.coe_period,
    AddCircle.coe_zero]

theorem p041_l30 : turn 0 = 1 ∧ turn 1 = 1 := by
  have h : turn 0 = 1 := by rw [p041_l28]; simp
  exact ⟨h,turn_ends.symm.trans h⟩
abbrev EndpointsGiveUnity := p041_l30

private theorem turn_inj {s t : I} (hs : s ≠ 1) (ht : t ≠ 1) (e : turn s = turn t) : s = t := by
  have he := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective e
  have mem (x : I) (hx : x ≠ 1) : x.val ∈ Ico (0 : ℝ) (0+1) :=
    ⟨x.property.1, by simpa using lt_of_le_of_ne x.property.2 (unitInterval.coe_ne_one.mpr hx)⟩
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem s hs) (mem t ht)).mp he)

theorem example_2_4_7_kernel (s t : I) :
    turn s = turn t ↔ s = t ∨ s ∈ ({0,1} : Set I) ∧ t ∈ ({0,1} : Set I) := by
  have hend (x : I) : turn x = turn 0 ↔ x ∈ ({0,1} : Set I) := by
    constructor
    · intro h
      by_cases hx : x = 1
      · simp [hx]
      · simp [turn_inj hx zero_ne_one h]
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl|rfl)
      · rfl
      · exact turn_ends.symm
  constructor
  · intro e
    by_cases h : turn s = turn 0
    · exact Or.inr ⟨(hend s).mp h,(hend t).mp (e.symm.trans h)⟩
    · exact Or.inl (turn_inj (fun hs => h (hs.symm ▸ turn_ends.symm))
        (fun ht => h (e.trans (by rw [ht]; exact turn_ends.symm))) e)
  · rintro (rfl|⟨hs,ht⟩)
    · rfl
    · exact ((hend s).mpr hs).trans ((hend t).mpr ht).symm
abbrev EndpointFibers := example_2_4_7_kernel

theorem example_2_4_7 :
    ∃ e : Collapse ({0,1} : Set I) ≃ₜ Circle,
      (∀ t, e (collapseMap _ t) = turn t) ∧ IsOpenMap e ∧ Continuous e ∧ Bijective e := by
  obtain ⟨e,he⟩ := equalFiberHomeomorph (example_2_4_16_quotient ({0,1} : Set I)
    ⟨0,by simp⟩) turn_identification fun s t =>
      (example_2_4_16_kernel _ s t).trans (example_2_4_7_kernel s t).symm
  exact ⟨e,he,e.isOpenMap,e.continuous,e.bijective⟩
abbrev IntervalWithEndsGlued := example_2_4_7

variable {X : Type*} [TopologicalSpace X]

inductive EndSeam (h : X ≃ₜ X) : I × X → I × X → Prop where
  | glue (x : X) : EndSeam h (1,x) (0,h x)

abbrev exercise_2_4_41_definition (h : X ≃ₜ X) := Quot (EndSeam h)
abbrev MappingTorus := @exercise_2_4_41_definition

abbrev example_2_4_8 := MappingTorus unitInterval.symmHomeomorph
abbrev MobiusStrip := example_2_4_8

theorem figure_2_6 (t : I) :
    Quot.mk (EndSeam unitInterval.symmHomeomorph) (0,t) =
      Quot.mk _ (1,unitInterval.symm t) := by
  simpa using (Quot.sound (EndSeam.glue (h := unitInterval.symmHomeomorph)
    (unitInterval.symm t))).symm
abbrev ReversedVerticalEdges := figure_2_6

theorem exercise_2_4_41 :
    ∃ h : (↥I ≃ₜ ↥I), Nonempty (MappingTorus h ≃ₜ MobiusStrip) ∧
      ∀ t, (h t).val = 1 - t.val :=
  ⟨unitInterval.symmHomeomorph,⟨Homeomorph.refl _⟩,fun _ => rfl⟩
abbrev ReflectionMappingTorus := exercise_2_4_41

theorem exercise_2_4_42 (h : X ≃ₜ X) (x : X) (hx : h x = x) :
    ∃ s : C(Circle,MappingTorus h), ∃ p : C(MappingTorus h,Circle), p ∘ s = id := by
  let i : I → MappingTorus h := fun t => Quot.mk _ (t,x)
  have hi : Continuous i := continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
  have he : i 1 = i 0 := by simpa [i,hx] using Quot.sound (EndSeam.glue (h := h) x)
  let s := i ∘ surjInv turn_identification.surjective
  have hs (t : I) : s (turn t) = i t := by
    let u := surjInv turn_identification.surjective (turn t)
    change i u = i t
    rcases (example_2_4_7_kernel u t).mp (surjInv_eq turn_identification.surjective (turn t)) with
      h|⟨hu,ht⟩
    · rw [h]
    · simp only [mem_insert_iff,mem_singleton_iff] at hu ht
      rcases hu with hu|hu <;> rcases ht with ht|ht <;> rw [hu,ht] <;> simp [he]
  have hsc : Continuous s := turn_identification.continuous_iff.mpr
    (by rw [show s ∘ turn = i from funext hs]; exact hi)
  have respect : ∀ a b, EndSeam h a b → turn a.1 = turn b.1 := by
    intro a b hr
    cases hr
    exact turn_ends.symm
  let p : C(MappingTorus h,Circle) :=
    ⟨Quot.lift (turn ∘ Prod.fst) respect,
      continuous_quot_lift _ (turn_identification.continuous.comp continuous_fst)⟩
  refine ⟨⟨s,hsc⟩,p,?_⟩
  funext z
  obtain ⟨t,rfl⟩ := turn_identification.surjective z
  change p (s (turn t)) = turn t
  rw [hs]
  rfl
abbrev CircleRetractFromFixedPoint := @exercise_2_4_42

inductive SidePair : I × I → I × I → Prop where
  | vertical (t : I) : SidePair (0,t) (1,t)
  | horizontal (s : I) : SidePair (s,0) (s,1)

abbrev example_2_4_9 := Quot SidePair
abbrev SquareTorus := example_2_4_9

theorem respectsTurn {Z : Type*} (u : I → Z) (hu : u 0 = u 1) {s t : I}
    (h : turn s = turn t) : u s = u t := by
  rcases (example_2_4_7_kernel s t).mp h with e|⟨hs,ht⟩
  · rw [e]
  · simp only [mem_insert_iff,mem_singleton_iff] at hs ht
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp [hu]

theorem figure_2_7 :
    ∃ e : SquareTorus ≃ₜ Circle × Circle, ∀ s t, e (Quot.mk _ (s,t)) = (turn s,turn t) := by
  let F : I × I → Circle × Circle := fun z => (turn z.1,turn z.2)
  have hc : Continuous F := (turn_identification.continuous.comp continuous_fst).prodMk
    (turn_identification.continuous.comp continuous_snd)
  have hs : Surjective F := by
    rintro ⟨x,y⟩
    obtain ⟨s,rfl⟩ := turn_identification.surjective x
    obtain ⟨t,rfl⟩ := turn_identification.surjective y
    exact ⟨(s,t),rfl⟩
  have hk : ∀ a b, Quot.mk SidePair a = Quot.mk _ b ↔ F a = F b := by
    rintro ⟨s,t⟩ ⟨u,v⟩
    constructor
    · have hr : ∀ a b, SidePair a b → F a = F b := by
        intro a b h
        cases h <;> simp [F,turn_ends]
      exact fun h => congrArg (Quot.lift F hr) h
    · intro h
      exact (respectsTurn (fun a => Quot.mk SidePair (a,t)) (Quot.sound (.vertical t))
        (congrArg Prod.fst h)).trans
          (respectsTurn (fun b => Quot.mk SidePair (u,b)) (Quot.sound (.horizontal u))
            (congrArg Prod.snd h))
  obtain ⟨e,he⟩ := equalFiberHomeomorph isQuotientMap_quot_mk (hc.isClosedMap.isQuotientMap hc hs) hk
  exact ⟨e,fun s t => he (s,t)⟩
abbrev TorusAsTwoCirclesProduct := figure_2_7

end Laures.ABasicCourseInTopology.Chapter02
