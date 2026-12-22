import Laures.ABasicCourseInTopology.Chapter02.Identifications
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set Function

variable {A X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

inductive Seam (f : A → X) (g : A → Y) : X ⊕ Y → X ⊕ Y → Prop where
  | glue (a : A) : Seam f g (.inl (f a)) (.inr (g a))

abbrev definition_2_4_14 (f : A → X) (g : A → Y) := Quot (Seam f g)
abbrev Pushout := @definition_2_4_14

variable (f : A → X) (g : A → Y)

def pushLeft : C(X,Pushout f g) :=
  ⟨Quot.mk _ ∘ Sum.inl,continuous_quot_mk.comp continuous_inl⟩

def pushRight : C(Y,Pushout f g) :=
  ⟨Quot.mk _ ∘ Sum.inr,continuous_quot_mk.comp continuous_inr⟩

theorem pushCommutes (a : A) : pushLeft f g (f a) = pushRight f g (g a) :=
  Quot.sound (Seam.glue a)

def pushDesc (p : C(X,T)) (q : C(Y,T)) (h : p ∘ f = q ∘ g) : C(Pushout f g,T) where
  toFun := Quot.lift (Sum.elim p q) (by
    intro _ _ r
    cases r with
    | glue a => exact congrFun h a)
  continuous_toFun := continuous_quot_lift _ (p.continuous.sumElim q.continuous)

theorem theorem_2_4_15 (p : C(X,T)) (q : C(Y,T)) (h : p ∘ f = q ∘ g) :
    ∃! k : C(Pushout f g,T), k ∘ pushLeft f g = p ∧ k ∘ pushRight f g = q := by
  refine ⟨pushDesc f g p q h,⟨rfl,rfl⟩,?_⟩
  rintro k ⟨hl,hr⟩
  apply ContinuousMap.ext
  intro z
  induction z using Quot.ind with
  | _ z =>
    cases z with
    | inl x => exact congrFun hl x
    | inr y => exact congrFun hr y
abbrev PushoutUniversalProperty := @theorem_2_4_15

def example_2_4_16_empty [IsEmpty A] : Pushout f g ≃ₜ X ⊕ Y where
  toFun := Quot.lift id (by intro _ _ h; cases h with | glue a => exact isEmptyElim a)
  invFun := Quot.mk _
  left_inv z := Quot.inductionOn z fun _ => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk
abbrev EmptySeamSum := @example_2_4_16_empty

section Collapse
variable (S : Set X)

abbrev example_2_4_16_collapse (S : Set X) :=
  Pushout (Subtype.val : S → X) (fun _ : S => ())
abbrev Collapse := @example_2_4_16_collapse

abbrev collapseMap : C(X,Collapse S) := pushLeft Subtype.val (fun _ : S => ())

def example_2_4_16_empty_collapse : Collapse (∅ : Set X) ≃ₜ X ⊕ Unit :=
  example_2_4_16_empty _ _
abbrev EmptyCollapseAddsPoint := @example_2_4_16_empty_collapse

theorem collapseSame {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    collapseMap S x = collapseMap S y :=
  (pushCommutes Subtype.val (fun _ : S => ()) ⟨x,hx⟩).trans
    (pushCommutes Subtype.val (fun _ : S => ()) ⟨y,hy⟩).symm

theorem example_2_4_16_kernel (x y : X) :
    collapseMap S x = collapseMap S y ↔ x = y ∨ x ∈ S ∧ y ∈ S := by
  constructor
  · let test : X ⊕ Unit → Prop := Sum.elim (fun z => x = z ∨ x ∈ S ∧ z ∈ S) (fun _ => x ∈ S)
    have respects : ∀ a b, Seam (Subtype.val : S → X) (fun _ => ()) a b → test a = test b := by
      intro a b h
      cases h with
      | glue z =>
        apply propext
        change (x = z.val ∨ x ∈ S ∧ z.val ∈ S) ↔ x ∈ S
        exact ⟨fun h => h.elim (fun e => e.symm ▸ z.property) And.left,
          fun hx => Or.inr ⟨hx,z.property⟩⟩
    intro h
    exact Eq.mp (congrArg (Quot.lift test respects) h) (Or.inl rfl)
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · exact collapseSame S hx hy
abbrev CollapsedFibers := @example_2_4_16_kernel

theorem example_2_4_16_quotient (hS : S.Nonempty) : IsQuotientMap (collapseMap S) := by
  obtain ⟨x,hx⟩ := hS
  refine ⟨isCoinducing_iff.mpr ?_,?_⟩
  · intro U
    refine ⟨fun h => ?_, fun h => h.preimage (collapseMap S).continuous⟩
    apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
    exact isOpen_sum_iff.mpr ⟨h,isOpen_discrete _⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      cases z with
      | inl u => exact ⟨u,rfl⟩
      | inr u => exact ⟨x,pushCommutes Subtype.val (fun _ : S => ()) ⟨x,hx⟩⟩
abbrev NonemptyCollapseIdentification := @example_2_4_16_quotient

theorem example_2_4_16_maps (hS : S.Nonempty) (p : C(X,T)) :
    (∃! k : C(Collapse S,T), k ∘ collapseMap S = p) ↔
      ∀ x ∈ S, ∀ y ∈ S, p x = p y := by
  constructor
  · rintro ⟨k,hk,_⟩ x hx y hy
    exact (congrFun hk x).symm.trans ((congrArg k (collapseSame S hx hy)).trans (congrFun hk y))
  · intro h
    obtain ⟨x,hx⟩ := hS
    let q : C(Unit,T) := ⟨fun _ => p x,continuous_const⟩
    let k := pushDesc Subtype.val (fun _ : S => ()) p q (funext fun y => h _ y.property x hx)
    refine ⟨k,rfl,?_⟩
    intro l hl
    apply ContinuousMap.ext
    intro z
    obtain ⟨y,rfl⟩ := (example_2_4_16_quotient S ⟨x,hx⟩).surjective z
    exact congrFun hl y
abbrev ConstantOnCollapsedSet := @example_2_4_16_maps
end Collapse

private theorem pushImage (hg : Injective g) (U : Set X) :
    Quot.mk (Seam f g) ⁻¹' (pushLeft f g '' U) =
      {z | Sum.elim (fun x => x ∈ U) (fun y => y ∈ g '' (f ⁻¹' U)) z} := by
  let P : X ⊕ Y → Prop := Sum.elim (fun x => x ∈ U) (fun y => y ∈ g '' (f ⁻¹' U))
  have respects : ∀ a b, Seam f g a b → P a = P b := by
    intro a b h
    cases h with
    | glue a =>
      apply propext
      exact ⟨fun h => ⟨a,h,rfl⟩,by rintro ⟨b,hb,e⟩; rwa [← hg e]⟩
  ext z
  constructor
  · rintro ⟨x,hx,e⟩
    exact Eq.mp (congrArg (Quot.lift P respects) e) hx
  · cases z with
    | inl x => exact fun hx => ⟨x,hx,rfl⟩
    | inr y =>
      rintro ⟨a,ha,rfl⟩
      exact ⟨f a,ha,pushCommutes f g a⟩

theorem pushLeftClosed [TopologicalSpace A] (hf : Continuous f) (hg : IsClosedEmbedding g) :
    IsClosedEmbedding (pushLeft f g) := by
  refine .of_continuous_injective_isClosedMap (pushLeft f g).continuous ?_ ?_
  · intro x y h
    have hm : Sum.inl y ∈ Quot.mk (Seam f g) ⁻¹' (pushLeft f g '' {x}) := ⟨x,rfl,h⟩
    rw [pushImage f g hg.injective] at hm
    exact (show y = x from hm).symm
  · intro U hU
    apply isQuotientMap_quot_mk.isCoinducing.isClosed_preimage.mp
    rw [pushImage f g hg.injective]
    exact isClosed_sum_iff.mpr ⟨hU,hg.isClosedMap _ (hU.preimage hf)⟩

end Laures.ABasicCourseInTopology.Chapter02
