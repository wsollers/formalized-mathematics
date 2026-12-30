import Laures.ABasicCourseInTopology.Chapter11.Comparison
import Laures.ABasicCourseInTopology.Chapter09.RelativeLifting

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open Chapter06 Chapter07 Chapter09 Set
open scoped unitInterval ContinuousMap Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {x y : X}

private lemma extendFaces (bottom : C(Box n,X)) (side : I × Box n → X)
    (continuous : ContinuousOn side (Prod.snd ⁻¹' Cube.boundary (Fin n)))
    (seam : ∀ z ∈ Cube.boundary (Fin n), side (0,z) = bottom z) :
    ∃ F : C(I × Box n,X), (∀ z, F (0,z) = bottom z) ∧
      ∀ t z, z ∈ Cube.boundary (Fin n) → F (t,z) = side (t,z) := by
  let walls : C((I × Unit) × ↥(Cube.boundary (Fin n)),X) :=
    ⟨fun u => side (u.1.1,u.2.val),continuous.comp_continuous
      (continuous_fst.fst.prodMk continuous_snd.subtype_val) (fun u => u.2.property)⟩
  obtain ⟨F,low,high⟩ := FillCylinderWithParameters (ContinuousMap.const Unit bottom)
    walls.curry (fun _ => ContinuousMap.ext fun z => seam z.val z.property)
  exact ⟨⟨fun u => F ((u.1,()),u.2),F.continuous.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)⟩,
    low (),fun t z edge => high (t,()) ⟨z,edge⟩⟩

private lemma moveAlong (p : Path x y) (a : ↥(GenLoop (Fin n) X x)) :
    ∃ b : ↥(GenLoop (Fin n) X y), ∃ H : a.val.Homotopy b.val,
      ∀ t z, z ∈ Cube.boundary (Fin n) → H (t,z) = p t := by
  obtain ⟨F,low,side⟩ := extendFaces a.val (fun u => p u.1)
    (p.continuous.comp continuous_fst).continuousOn
    (fun z edge => p.source.trans (a.property z edge).symm)
  let b : ↥(GenLoop (Fin n) X y) :=
    ⟨⟨fun z => F (1,z),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun z edge => (side 1 z edge).trans p.target⟩
  exact ⟨b,⟨F,low,fun _ => rfl⟩,side⟩

-- Put a homotopy between the initial loops on the bottom, the two
-- motions on opposite faces and their common track on the other faces.
private lemma sameTrack (p : Path x y) {a b : ↥(GenLoop (Fin n) X x)}
    {c d : ↥(GenLoop (Fin n) X y)} (F : a.val.Homotopy c.val) (G : b.val.Homotopy d.val)
    (first : ∀ t z, z ∈ Cube.boundary (Fin n) → F (t,z) = p t)
    (last : ∀ t z, z ∈ Cube.boundary (Fin n) → G (t,z) = p t)
    (related : GenLoop.Homotopic a b) : GenLoop.Homotopic c d := by
  obtain ⟨K⟩ := related
  let bottom : C(Box (n+1),X) :=
    ⟨fun z => K (splitBox n z),K.continuous.comp (splitBox n).continuous⟩
  let s (u : I × Box (n+1)) := (splitBox n u.2).1
  let z (u : I × Box (n+1)) := (splitBox n u.2).2
  have hs : Continuous s := ((splitBox n).continuous.comp continuous_snd).fst
  have hz : Continuous z := ((splitBox n).continuous.comp continuous_snd).snd
  let side (u : I × Box (n+1)) :=
    if s u = 0 then F (u.1,z u) else if s u = 1 then G (u.1,z u) else p u.1
  have front (u) (h : s u = 0) : side u = F (u.1,z u) := if_pos h
  have back (u) (h : s u = 1) : side u = G (u.1,z u) := by simp [side,h]
  have wall (u) (h : z u ∈ Cube.boundary (Fin n)) : side u = p u.1 := by
    simp [side,first _ _ h,last _ _ h]
  have faces (u : I × Box (n+1)) : u.2 ∈ Cube.boundary (Fin (n+1)) ↔
      (s u = 0 ∨ s u = 1) ∨ z u ∈ Cube.boundary (Fin n) := by
    have edge := boxEdge (splitBox n u.2)
    rw [Homeomorph.symm_apply_apply] at edge
    exact edge
  have paste : ContinuousOn side (Prod.snd ⁻¹' Cube.boundary (Fin (n+1))) := by
    have left : ContinuousOn side {u | s u = 0} :=
      (F.continuous.comp (continuous_fst.prodMk hz)).continuousOn.congr front
    have right : ContinuousOn side {u | s u = 1} :=
      (G.continuous.comp (continuous_fst.prodMk hz)).continuousOn.congr back
    have rest : ContinuousOn side (z ⁻¹' Cube.boundary (Fin n)) :=
      (p.continuous.comp continuous_fst).continuousOn.congr wall
    have hl : IsClosed {u | s u = 0} := isClosed_eq hs continuous_const
    have hr : IsClosed {u | s u = 1} := isClosed_eq hs continuous_const
    exact ((left.union_of_isClosed right hl hr).union_of_isClosed rest (hl.union hr)
      ((closedBoundary _).preimage hz)).mono (fun u h => (faces u).mp h)
  have seam (v : Box (n+1)) (edge : v ∈ Cube.boundary (Fin (n+1))) :
      side (0,v) = bottom v := by
    change side (0,v) = K (s (0,v),z (0,v))
    rcases (faces (0,v)).mp edge with (h|h)|h
    · rw [h,K.apply_zero]
      exact (front _ h).trans (F.apply_zero _)
    · rw [h,K.apply_one]
      exact (back _ h).trans (G.apply_zero _)
    · rw [K.eq_fst _ h,a.property _ h]
      exact (wall _ h).trans p.source
  obtain ⟨L,_,agrees⟩ := extendFaces bottom side paste seam
  have top (u : I × Box n) (h : (u.1 = 0 ∨ u.1 = 1) ∨ u.2 ∈ Cube.boundary (Fin n)) :
      L (1,(splitBox n).symm u) = side (1,(splitBox n).symm u) :=
    agrees _ _ ((boxEdge u).mpr h)
  refine ⟨{ toFun := fun u => L (1,(splitBox n).symm u)
            continuous_toFun := L.continuous.comp (continuous_const.prodMk (splitBox n).symm.continuous)
            map_zero_left := fun v => (top (0,v) (.inl (.inl rfl))).trans
              ((front (1,(splitBox n).symm (0,v)) rfl).trans (F.apply_one v))
            map_one_left := fun v => (top (1,v) (.inl (.inr rfl))).trans
              ((back (1,(splitBox n).symm (1,v)) rfl).trans (G.apply_one v))
            prop' := fun t v h => (top (t,v) (.inr h)).trans
              ((wall (1,(splitBox n).symm (t,v)) h).trans (p.target.trans (c.property v h).symm)) }⟩

private lemma actsBijectively (f : C(X,X)) (homotopy : f.Homotopic (ContinuousMap.id X))
    (x : X) (n : ℕ) : Function.Bijective (inducedMap f x n) := by
  obtain ⟨H⟩ := homotopy
  let along (a : ↥(GenLoop (Fin n) X x)) : (loopImage f a).val.Homotopy a.val :=
    H.comp (ContinuousMap.Homotopy.refl a.val)
  have track (a : ↥(GenLoop (Fin n) X x)) (t : I) (z : Box n) (edge : z ∈ Cube.boundary (Fin n)) :
      along a (t,z) = H.evalAt x t := congrArg (fun v => H (t,v)) (a.property z edge)
  constructor
  · intro u v equal
    obtain ⟨a,rfl⟩ := Quotient.exists_rep u
    obtain ⟨b,rfl⟩ := Quotient.exists_rep v
    exact Quotient.sound (sameTrack (H.evalAt x) (a := loopImage f a) (b := loopImage f b)
      (c := a) (d := b) (along a) (along b) (track a) (track b) (Quotient.exact equal))
  · intro v
    obtain ⟨b,rfl⟩ := Quotient.exists_rep v
    obtain ⟨a,F,side⟩ := moveAlong (H.evalAt x) b
    refine ⟨⟦a⟧,Quotient.sound ?_⟩
    change GenLoop.Homotopic (loopImage f a) b
    exact sameTrack (H.evalAt x).symm (a := a) (b := a) (c := loopImage f a) (d := b)
      (along a).symm F.symm
      (fun t => track a (σ t)) (fun t => side (σ t)) (GenLoop.Homotopic.refl a)

private lemma compAction (f : C(X,Y)) (g : C(Y,X)) (x : X) (n : ℕ)
    (homotopy : (g.comp f).Homotopic (ContinuousMap.id X)) :
    Function.Bijective (inducedMap g (f x) n ∘ inducedMap f x n) := by
  have equal : inducedMap g (f x) n ∘ inducedMap f x n = inducedMap (g.comp f) x n := by
    funext c
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    rfl
  rw [equal]
  exact actsBijectively _ homotopy x n

theorem p236_l04 (e : X ≃ₕ Y) : WeakEquivalence e.toFun := by
  refine ⟨(ComponentsHomotopyInvariant e).bijective,?_⟩
  intro x n
  have gf := compAction e.toFun e.invFun x (n+1) e.left_inv
  have fg := compAction e.invFun e.toFun (e x) (n+1) e.right_inv
  change Function.Bijective (inducedMap e.toFun x (n+1))
  constructor
  · exact fun _ _ equal => gf.1 (congrArg (inducedMap e.invFun (e x) (n+1)) equal)
  · intro b
    obtain ⟨a,ha⟩ := gf.2 (inducedMap e.invFun (e x) (n+1) b)
    exact ⟨a,fg.1 (congrArg (inducedMap e.toFun (e.invFun (e x)) (n+1)) ha)⟩
abbrev HomotopyEquivalenceIsWeak := @p236_l04

end Laures.ABasicCourseInTopology.Chapter11
