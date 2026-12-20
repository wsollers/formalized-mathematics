import Laures.ABasicCourseInTopology.Chapter02.Identifications
import Mathlib.CategoryTheory.Groupoid

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set
universe u

section Cover
variable {X ι : Type*} [TopologicalSpace X] (U : ι → Set X)

def coverMap (z : Σ i, ↥(U i)) : X := z.2.val

theorem exercise_2_4_44_open (ho : ∀ i, IsOpen (U i)) : IsOpenMap (coverMap U) :=
  isOpenMap_sigma.mpr fun i => (ho i).isOpenMap_subtype_val
abbrev OpenCoverMap := @exercise_2_4_44_open

theorem exercise_2_4_44_identification (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    Identification (coverMap U) := by
  apply (exercise_2_4_44_open U ho).isQuotientMap
  · exact continuous_sigma fun _ => continuous_subtype_val
  · intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i by rw [hc]; exact mem_univ x)
    exact ⟨⟨i,x,hi⟩,rfl⟩
abbrev OpenCoverIdentification := @exercise_2_4_44_identification

theorem exercise_2_4_44_closed : ∃ U : Bool → Set ℝ, (∀ i, IsOpen (U i)) ∧
    (⋃ i, U i) = univ ∧ ¬ IsClosedMap (coverMap U) := by
  let V : Bool → Set ℝ := fun i => if i then Ioi 0 else univ
  refine ⟨V,by rintro (_|_); exact isOpen_univ; exact isOpen_Ioi,
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨false,mem_univ x⟩),?_⟩
  intro h
  have hi : coverMap V '' range (@Sigma.mk Bool (fun i => ↥(V i)) true) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact u.property
    · intro hx
      exact ⟨⟨true,x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  have hc : IsClosed (Ioi (0 : ℝ)) := hi ▸ h _ isClosed_range_sigmaMk
  have hm := hc.closure_eq
  rw [closure_Ioi] at hm
  simpa using Set.ext_iff.mp hm (0 : ℝ)
abbrev CoverMapNeedNotBeClosed := exercise_2_4_44_closed
end Cover

open CategoryTheory

def relationGroupoid {M : Type u} (R : Setoid M) : SmallGroupoid M where
  Hom a b := ULift (PLift (R a b))
  id a := ⟨⟨R.refl a⟩⟩
  comp f g := ⟨⟨R.trans f.down.down g.down.down⟩⟩
  inv f := ⟨⟨R.symm f.down.down⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

theorem exercise_2_4_46 {M : Type u} (R : Setoid M) :
    letI := relationGroupoid R
    ∀ a b : M, (Nonempty (a ⟶ b) ↔ R a b) ∧ Subsingleton (a ⟶ b) ∧
      ∀ f : a ⟶ b, IsIso f := by
  letI := relationGroupoid R
  intro a b
  exact ⟨⟨fun ⟨h⟩ => h.down.down,fun h => ⟨⟨⟨h⟩⟩⟩⟩,
    show Subsingleton (ULift.{u} (PLift (R a b))) from inferInstance, fun _ => inferInstance⟩
abbrev EquivalenceAsThinGroupoid := @exercise_2_4_46

inductive DoubleStep
  | a | b | c | d
inductive Step
  | start | middle | finish

open DoubleStep Step

instance : TopologicalSpace DoubleStep where
  IsOpen U := (a ∈ U → b ∈ U) ∧ (c ∈ U → d ∈ U)
  isOpen_univ := ⟨fun _ => trivial,fun _ => trivial⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun h => ⟨hs.1 h.1,ht.1 h.2⟩,fun h => ⟨hs.2 h.1,ht.2 h.2⟩⟩
  isOpen_sUnion _ h := by
    constructor
    · rintro ⟨s,hs,ha⟩
      exact ⟨s,hs,(h s hs).1 ha⟩
    · rintro ⟨s,hs,hc⟩
      exact ⟨s,hs,(h s hs).2 hc⟩

def joinSteps : DoubleStep → Step
  | a => start
  | b | c => middle
  | d => finish

instance : TopologicalSpace Step := TopologicalSpace.coinduced joinSteps inferInstance

theorem exercise_2_4_48 : Identification joinSteps ∧
    ∃ A : Set DoubleStep, A = joinSteps ⁻¹' (joinSteps '' A) ∧
      ¬ Identification (imageFactorization joinSteps A) := by
  have hs : Function.Surjective joinSteps := by
    rintro (_|_|_)
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨d,rfl⟩
  let A : Set DoubleStep := {a,d}
  refine ⟨⟨⟨rfl⟩,hs⟩,A,?_,?_⟩
  · ext z
    cases z <;> simp [A,joinSteps]
  · intro h
    let U : Set ↥(joinSteps '' A) := {y | y.val = start}
    have ho : IsOpen (imageFactorization joinSteps A ⁻¹' U) := by
      refine isOpen_induced_iff.mpr ⟨{a,b},⟨fun _ => by simp,fun hc => by simp at hc⟩,?_⟩
      ext ⟨z,hz⟩
      cases z <;> simp [A,U,imageFactorization,joinSteps] at hz ⊢
    obtain ⟨V,hV,hVU⟩ := isOpen_induced_iff.mp (h.isCoinducing.isOpen_preimage.mp ho)
    have hx : start ∈ V := by
      let x : ↥(joinSteps '' A) := ⟨start,a,by simp [A],rfl⟩
      exact (Set.ext_iff.mp hVU x).mpr rfl
    have hstep : (start ∈ V → middle ∈ V) ∧ (middle ∈ V → finish ∈ V) := hV
    let y : ↥(joinSteps '' A) := ⟨finish,d,by simp [A],rfl⟩
    have hbad : finish = start := (Set.ext_iff.mp hVU y).mp (hstep.2 (hstep.1 hx))
    cases hbad
abbrev SaturatedRestrictionCounterexample := exercise_2_4_48

end Laures.ABasicCourseInTopology.Chapter02
