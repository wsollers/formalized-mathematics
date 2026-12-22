import Kinsey.TopologyOfSurfaces.Chapter05.Moves
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Topology

structure Normal where
  twisted : Bool
  genus : ℕ
  holes : ℕ
  positive : twisted = true → 0 < genus
  deriving DecidableEq

def Normal.chi (a : Normal) : ℤ :=
  2 - (if a.twisted then (a.genus : ℤ) else 2 * a.genus) - a.holes

theorem p112_l25 (n : ℕ) : Even (2 - 2*(n : ℤ)) ∧
    (Even (2 - (n : ℤ)) ↔ Even (n : ℤ)) := by
  constructor
  · exact ⟨1 - (n : ℤ),by ring⟩
  constructor <;> rintro ⟨r,hr⟩ <;> exact ⟨1-r,by linarith⟩
abbrev ClosedEulerParity := p112_l25

theorem theorem_5_17_normal (a b : Normal) :
    a = b ↔ a.holes = b.holes ∧ a.twisted = b.twisted ∧ a.chi = b.chi := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl⟩
  cases a with
  | mk t n k h =>
    cases b with
    | mk u m l h' =>
      intro eq
      change k = l ∧ t = u ∧ _ at eq
      obtain ⟨ek,et,he⟩ := eq
      subst l
      subst u
      have e : n = m := by cases t <;> simp [Normal.chi] at he <;> omega
      subst m
      rfl
abbrev BoundaryNormalFormsDistinguished := theorem_5_17_normal

theorem theorem_5_14_normal (a b : Normal) (ha : a.holes = 0) (hb : b.holes = 0) :
    a = b ↔ a.chi = b.chi ∧ a.twisted = b.twisted := by
  rw [theorem_5_17_normal,ha,hb]; tauto
abbrev ClosedNormalFormsDistinguished := theorem_5_14_normal

theorem p113_l06 (a : Normal) (ha : a.holes = 0) :
    (a.chi = 2 → a.genus = 0 ∧ a.twisted = false) ∧
    (Odd a.chi → a.twisted = true) := by
  have hp := a.positive
  cases ht : a.twisted <;> simp [Normal.chi,ha,ht,Odd] at * <;> omega
abbrev ClosedNormalFormShortcuts := p113_l06

def definition_5_15 (twisted : Bool) (χ : ℤ) : ℚ :=
  if twisted then 2 - (χ : ℚ) else (2 - (χ : ℚ))/2
abbrev ClosedGenus := definition_5_15

theorem p113_l31 (n : ℕ) :
    ClosedGenus true 0 = 2 ∧ ClosedGenus false (2 - 2*(n : ℤ)) = n ∧
    ClosedGenus true (2 - (n : ℤ)) = n := by
  norm_num [ClosedGenus,definition_5_15]
  <;> ring
abbrev BottleHandlesAndCrosscaps := p113_l31

structure BoundaryParam (X : Type) [TopologicalSpace X] (k : ℕ) where
  rim : Fin k × Circle → X
  embedding : IsEmbedding rim
  cover : Set.range rim = {x | BoundaryPoint 1 x}

abbrev definition_5_16 {X : Type} [TopologicalSpace X] {k : ℕ} (p : BoundaryParam X k) :=
  Glue p.rim (fun z : Fin k × Circle => (z.1,Chapter01.rim z.2))
abbrev AssociatedSurface := @definition_5_16

private lemma boundary_forward {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) (hx : BoundaryPoint 1 x) : BoundaryPoint 1 (e x) := by
  obtain ⟨r,hr,U,hu,hx,f,hf⟩ := hx
  let V := e.symm ⁻¹' U
  have hv : e x ∈ V := by simpa [V] using hx
  have imageInChart (z : U) : e z.val ∈ V := by
    change e.symm (e z.val) ∈ U
    rw [e.symm_apply_apply]
    exact z.property
  let g : V ≃ₜ U :=
    { toFun := fun y => ⟨e.symm y.val,y.property⟩
      invFun := fun z => ⟨e z.val,imageInChart z⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun z => Subtype.ext (e.symm_apply_apply _)
      continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk imageInChart }
  refine ⟨r,hr,V,hu.preimage e.symm.continuous,hv,g.trans f,?_⟩
  change (f (g ⟨e x,hv⟩)).val = 0
  rw [show g ⟨e x,hv⟩ = ⟨x,hx⟩ from Subtype.ext (e.symm_apply_apply x)]
  exact hf

theorem p114_l17_boundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    Nonempty ({x : X // BoundaryPoint 1 x} ≃ₜ {y : Y // BoundaryPoint 1 y}) := by
  exact ⟨{
    toFun := fun x => ⟨e x.val,boundary_forward e _ x.property⟩
    invFun := fun y => ⟨e.symm y.val,boundary_forward e.symm _ y.property⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }⟩
abbrev RestrictHomeomorphismToBoundary := @p114_l17_boundary

private lemma circles_le {k l : ℕ} (f : Fin k × Circle ≃ₜ Fin l × Circle) : k ≤ l := by
  let a (i : Fin k) := (f (i,1)).1
  have left (i : Fin k) : (f.symm (a i,1)).1 = i := by
    have hc : Continuous (fun z : Circle => (f.symm (a i,z)).1) := by fun_prop
    have e : (f.symm (a i,1)).1 = (f.symm (a i,(f (i,1)).2)).1 :=
      PreconnectedSpace.constant inferInstance hc
    simpa [a] using e
  have inv : Function.LeftInverse (fun j : Fin l => (f.symm (j,1)).1) a := left
  simpa using Fintype.card_le_of_injective a inv.injective

theorem p114_l17_components {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {k l : ℕ} (p : BoundaryParam X k) (q : BoundaryParam Y l) (e : X ≃ₜ Y) : k = l := by
  obtain ⟨b⟩ := p114_l17_boundary e
  let a := p.embedding.toHomeomorph.trans (Homeomorph.setCongr p.cover)
  let c := q.embedding.toHomeomorph.trans (Homeomorph.setCongr q.cover)
  let f := (a.trans b).trans c.symm
  exact le_antisymm (circles_le f) (circles_le f.symm)
abbrev BoundaryCircleCountInvariant := @p114_l17_components

theorem p114_l08 (v e f k : ℕ) : euler v e (f+k) = euler v e f + (k : ℤ) := by
  unfold euler; omega
abbrev CapEachCircleWithOneFace := p114_l08

theorem p114_l17 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ContainsMobiusBand X ↔ ContainsMobiusBand Y := p074_l19 e
abbrev BoundaryOrientationInvariant := @p114_l17

theorem p114_l22 (a b : Normal) (h : a.holes = b.holes) (he : a.chi = b.chi) :
    ({a with holes := 0} : Normal).chi = ({b with holes := 0} : Normal).chi := by
  simp only [Normal.chi] at he ⊢
  omega
abbrev CappedCharacteristicsAgree := p114_l22

noncomputable def definition_5_18 {X I : Type} [TopologicalSpace X] {k : ℕ}
    (p : BoundaryParam X k) (C : Cells I (AssociatedSurface p))
    (K : Set I) (h : CellComplex C K)
    (_ : (⋃ i ∈ K, C.core i) = Set.univ) : ℚ := by
  classical
  exact ClosedGenus (decide (ContainsMobiusBand (AssociatedSurface p))) (CellEuler C K h)
noncomputable abbrev GenusOfAssociatedSurface := @definition_5_18

def modelGenus (a : Normal) := ClosedGenus a.twisted ({a with holes := 0} : Normal).chi

theorem exercise_5_13 (twisted : Bool) (v e f k : ℕ) :
    ClosedGenus twisted (euler v e (f+k)) =
      if twisted then 2 - (euler v e f : ℚ) - k
      else (2 - (euler v e f : ℚ) - k)/2 := by
  rw [p114_l08]
  cases twisted <;> simp [ClosedGenus,definition_5_15] <;> ring
abbrev GenusAfterFilling := exercise_5_13

theorem p114_l31 (a : Normal) :
    modelGenus a = (if a.twisted then 2 - (a.chi : ℚ) - a.holes
      else (2 - (a.chi : ℚ) - a.holes)/2) ∧ modelGenus a = a.genus := by
  constructor <;> cases h : a.twisted <;>
    simp [modelGenus,ClosedGenus,definition_5_15,Normal.chi,h] <;> ring
abbrev RecoverNormalGenus := p114_l31

theorem exercise_5_13_obstruction :
    ∃ a b : Normal, a.holes = 1 ∧ b.holes = 1 ∧ a.chi = b.chi ∧
      modelGenus a ≠ modelGenus b := by
  let a : Normal := ⟨false,1,1,by simp⟩
  let b : Normal := ⟨true,2,1,by decide⟩
  refine ⟨a,b,rfl,rfl,by decide,?_⟩
  rw [(p114_l31 a).2,(p114_l31 b).2]
  decide
abbrev OrientationStillNeededForGenus := exercise_5_13_obstruction

theorem exercise_5_17_normal (a : Normal) :
    a.chi = 0 ↔ (a.twisted,a.genus,a.holes) ∈
      ([(false,1,0),(false,0,2),(true,1,1),(true,2,0)] : List (Bool × ℕ × ℕ)) := by
  have hp := a.positive
  cases h : a.twisted <;> simp [Normal.chi,h] at * <;> omega
abbrev FourZeroEulerNormalForms := exercise_5_17_normal

end Kinsey.TopologyOfSurfaces.Chapter05
