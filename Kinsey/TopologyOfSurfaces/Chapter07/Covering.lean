import Kinsey.TopologyOfSurfaces.Chapter04.Compact
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Connected

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Function Chapter04 Metric
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p : X → Y}

def definition_7_15_basic (p : X → Y) (U : Set Y) :=
  IsOpen U ∧ IsConnected U ∧ IsOpen (p ⁻¹' U) ∧
    ∀ x ∈ p ⁻¹' U, ∃ e : connectedComponentIn (p ⁻¹' U) x ≃ₜ U,
      ∀ a, (e a).val = p a.val
abbrev BasicNeighborhood := @definition_7_15_basic

def definition_7_15 (n : ℕ) (p : X → Y) :=
  Manifold n X ∧ Manifold n Y ∧ PreconnectedSpace Y ∧ Continuous p ∧
    ∀ y, ∃ U, y ∈ U ∧ definition_7_15_basic p U
abbrev ManifoldCover := @definition_7_15

def p168_l07 (p : X → Y) := Surjective p ∧ IsCoveringMap p
abbrev NonemptySheetsCover := @p168_l07

abbrev definition_7_15_sheets (p : X → Y) (x : Y) := Cardinal.mk ↥(p ⁻¹' {x})
abbrev SheetCardinality := @definition_7_15_sheets

theorem p168_l12 [LocallyConnectedSpace X] {U : Set Y} (h : definition_7_15_basic p U)
    (hp : Continuous p) (y : Y) (hy : y ∈ U) : IsEvenlyCovered p y (p ⁻¹' {y}) := by
  let S := p ⁻¹' U
  let piece (x : S) := connectedComponentIn S x.val
  let I := ↥(range piece)
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let label : S → I := rangeFactorization piece
  have patch (i : I) : ∃ e : ↥i.val ≃ₜ U, ∀ z, (e z).val = p z.val := by
    obtain ⟨_,x,rfl⟩ := i
    exact h.2.2.2 x x.property
  choose e he using patch
  have subset (i : I) : i.val ⊆ S := by
    obtain ⟨_,x,rfl⟩ := i
    exact connectedComponentIn_subset _ _
  have stable (i : I) (x : S) (hx : x.val ∈ i.val) : label x = i := by
    obtain ⟨_,z,rfl⟩ := i
    exact Subtype.ext (connectedComponentIn_eq hx).symm
  have lc : IsLocallyConstant label := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    exact ⟨Subtype.val ⁻¹' piece x,
      h.2.2.1.connectedComponentIn.preimage continuous_subtype_val,
      mem_connectedComponentIn x.property,fun z hz => stable (label x) z hz⟩
  let f : S → U × I := fun x => (⟨p x,x.property⟩,label x)
  let g : U × I → S := fun z => ⟨((e z.2).symm z.1).val,subset z.2 ((e z.2).symm z.1).property⟩
  have ef (z : U × I) : f (g z) = z := by
    refine Prod.ext (Subtype.ext ?_) (stable z.2 _ ((e z.2).symm z.1).property)
    change p ((e z.2).symm z.1).val = z.1.val
    rw [← he,Homeomorph.apply_symm_apply]
  have inj : Injective f := by
    intro a b hab
    have hb : b.val ∈ (label a).val := by
      rw [show label a = label b from congrArg Prod.snd hab]
      exact mem_connectedComponentIn b.property
    let u : ↥(label a).val := ⟨a.val,mem_connectedComponentIn a.property⟩
    let v : ↥(label a).val := ⟨b.val,hb⟩
    have e' : e (label a) u = e (label a) v := by
      apply Subtype.ext
      rw [he,he]
      exact congrArg (fun z : U × I => z.1.val) hab
    exact Subtype.ext (congrArg (fun x : ↥(label a).val => x.val) ((e (label a)).injective e'))
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have c : Continuous (fun w : U × I => g (w.1,z.2)) :=
      ((continuous_subtype_val.comp ((e z.2).symm.continuous.comp continuous_fst))).subtype_mk _
    apply c.continuousAt.congr
    filter_upwards [(isOpen_discrete ({z.2} : Set I) |>.preimage
      (continuous_snd : Continuous (Prod.snd : U × I → I))).mem_nhds (show z.2 ∈ ({z.2} : Set I) from rfl)]
      with w hw
    change w.2 = z.2 at hw
    rw [← hw]
  have ev : IsEvenlyCovered p y I :=
    ⟨inferInstance,U,hy,h.1,h.2.2.1,
      ⟨⟨f,g,fun x => inj (ef (f x)),ef⟩,
        ((hp.comp continuous_subtype_val).subtype_mk _).prodMk
          ((IsLocallyConstant.iff_continuous _).mp lc),cg⟩,fun _ => rfl⟩
  exact ev.to_isEvenlyCovered_preimage
abbrev ComponentChartsGiveEvenCover := @p168_l12

theorem p168_l16_charts {n : ℕ} (h : definition_7_15 n p) : IsCoveringMap p := by
  haveI : LocallyConnectedSpace X := by
    apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
    intro x W hw
    obtain ⟨U,ho,hx,⟨e⟩⟩ := (p071_l04 x).mp (h.1.2 x)
    let f := (Subtype.val : U → X) ∘ e.symm
    let z := e ⟨x,hx⟩
    have hfx : f z = x := by simp [f,z]
    have hf : IsOpenEmbedding f := ho.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
    have hn : f ⁻¹' W ∈ 𝓝 z :=
      hf.continuous.continuousAt.preimage_mem_nhds (by rw [hfx]; exact hw)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
    exact ⟨f '' ball z r,image_subset_iff.mpr hs,hf.isOpenMap _ isOpen_ball,
      ⟨z,mem_ball_self hr,hfx⟩,(isConnected_ball hr).image _ hf.continuous.continuousOn⟩
  intro y
  obtain ⟨U,hy,hu⟩ := h.2.2.2.2 y
  exact p168_l12 hu h.2.2.2.1 y hy
abbrev ManifoldCoverIsEvenlyCovered := @p168_l16_charts

theorem p168_l16 (h : IsCoveringMap p) : IsLocalHomeomorph p := h.isLocalHomeomorph
abbrev CoverIsLocalHomeomorphism := @p168_l16

theorem p168_l24 (h : IsCoveringMap p) (hp : Surjective p) : IsQuotientMap p :=
  h.isQuotientMap hp
abbrev CoverGivesQuotientTopology := @p168_l24

theorem p168_l24_counterexample :
    ∃ f : Empty → Chapter02.Point 1, definition_7_15 1 f ∧
      IsCoveringMap f ∧ ¬ IsQuotientMap f := by
  refine ⟨Empty.elim,⟨⟨inferInstance,fun x => x.elim⟩,p071_l07 1,inferInstance,
    continuous_of_discreteTopology,fun y => ⟨univ,trivial,isOpen_univ,isConnected_univ,
      by simp,fun x => x.elim⟩⟩,IsCoveringMap.of_isEmpty _,?_⟩
  intro h
  obtain ⟨x,_⟩ := h.surjective 0
  exact x.elim
abbrev EmptySheetsDoNotGiveQuotientMaps := p168_l24_counterexample

theorem p169_l02 [PreconnectedSpace Y] (h : IsCoveringMap p) (x y : Y) :
    Nonempty (↥(p ⁻¹' {x}) ≃ ↥(p ⁻¹' {y})) := by
  let P := fun z => Nonempty (↥(p ⁻¹' {x}) ≃ ↥(p ⁻¹' {z}))
  have lc : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro z
    obtain ⟨d,U,hz,ho,hp,H,hH⟩ := h z
    refine ⟨U,ho,hz,fun w hw => ?_⟩
    have hw' : IsEvenlyCovered p w (p ⁻¹' {z}) := ⟨d,U,hw,ho,hp,H,hH⟩
    let e := hw'.fiberHomeomorph.toEquiv
    exact propext ⟨fun ⟨a⟩ => ⟨a.trans e.symm⟩,fun ⟨a⟩ => ⟨a.trans e⟩⟩
  exact (lc.apply_eq_of_preconnectedSpace x y).mp ⟨Equiv.refl _⟩
abbrev FiberBijectionsOverConnectedBase := @p169_l02

theorem p169_l03 [PreconnectedSpace Y] (h : IsCoveringMap p) (x y : Y) :
    definition_7_15_sheets p x = definition_7_15_sheets p y := by
  obtain ⟨e⟩ := p169_l02 h x y
  exact Cardinal.mk_congr e
abbrev SheetCountIndependentOfBasepoint := @p169_l03

-- Nonempty X: added because of Errata Kinsey-039.
theorem p168_l24_nonempty {n : ℕ} [Nonempty X] (h : definition_7_15 n p) :
    Surjective p ∧ IsQuotientMap p := by
  letI : PreconnectedSpace Y := h.2.2.1
  have hp := p168_l16_charts h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hs : Surjective p := by
    intro y
    obtain ⟨e⟩ := p169_l02 hp (p x) y
    exact ⟨(e ⟨x,rfl⟩).val,(e ⟨x,rfl⟩).property⟩
  exact ⟨hs,p168_l24 hp hs⟩
abbrev NonemptyManifoldCoverIsQuotient := @p168_l24_nonempty

theorem p168_l22 {n : ℕ} (h : definition_7_15 n p)
    (t : TriangulableAllowingInfiniteFamilies X) : IsQuotientMap p := by
  obtain ⟨I,V,d,⟨i⟩,⟨T⟩⟩ := t
  letI := d
  letI : Nonempty X := ⟨Chapter04.center T i⟩
  exact (p168_l24_nonempty h).2
abbrev TriangulatedManifoldCoverIsQuotient := @p168_l22

lemma transportChart (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    {n : ℕ} (h : RoundAt n (e x)) : RoundAt n x := by
  obtain ⟨U,hU,hy,⟨a⟩⟩ := (p071_l04 _).mp h
  let q := (Subtype.val : U → Y) ∘ a.symm
  have hq : IsOpenEmbedding q := hU.isOpenEmbedding_subtypeVal.comp a.symm.isOpenEmbedding
  let z := a ⟨e x,hy⟩
  have hz : q z = e x := by simp [q,z]
  have hz' : z ∈ q ⁻¹' e.target := by rw [mem_preimage,hz]; exact e.map_source hx
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp (e.open_target.preimage hq.continuous) z hz'
  let j : ↥(ball z r) → ↥e.target := fun u => ⟨q u,sub u.property⟩
  have hj : IsOpenEmbedding j := e.open_target.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    |>.isOpenEmbedding_of_comp (f := j) (hq.comp isOpen_ball.isOpenEmbedding_subtypeVal)
      ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
  let g := e.symm.source.restrict e.symm ∘ j
  have hg : IsOpenEmbedding g := e.symm.isOpenEmbedding_restrict.comp hj
  refine ⟨range g,hg.isOpen_range,⟨⟨z,mem_ball_self hr⟩,?_⟩,⟨?_⟩⟩
  · change e.symm (q z) = x
    rw [hz,e.left_inv hx]
  · exact hg.isEmbedding.toHomeomorph.symm.trans
      (OpenPartialHomeomorph.unitBallBall (E := Chapter02.Point n) z r hr).toHomeomorphSourceTarget.symm

theorem exercise_7_8 [T2Space X] [T2Space Y] (n : ℕ) (h : IsCoveringMap p) (hs : Surjective p) :
    Manifold n X ↔ Manifold n Y := by
  constructor
  · intro hx
    refine ⟨inferInstance,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨e,he,rfl⟩ := h.isLocalHomeomorph x
    exact transportChart e.symm (e.map_source he) (by rw [e.left_inv he]; exact hx.2 x)
  · intro hy
    refine ⟨inferInstance,fun x => ?_⟩
    obtain ⟨e,he,rfl⟩ := h.isLocalHomeomorph x
    exact transportChart e he (hy.2 _)
abbrev ManifoldChartsLiftAndDescend := @exercise_7_8

theorem p169_l16 (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    IsCoveringMap (Prod.fst : Y × Fin n → Y) ∧
    ∀ y : Y, Nat.card ↥((Prod.fst : Y × Fin n → Y) ⁻¹' {y}) = n := by
  have ev (y : Y) : IsEvenlyCovered (Prod.fst : Y × Fin n → Y) y (Fin n) :=
    ⟨inferInstance,univ,trivial,isOpen_univ,isOpen_univ,
      (Homeomorph.Set.univ _).trans ((Homeomorph.Set.univ Y).symm.prodCongr
        (Homeomorph.refl _)),fun _ => rfl⟩
  refine ⟨fun y => (ev y).to_isEvenlyCovered_preimage,fun y => ?_⟩
  rw [← Nat.card_congr (ev y).fiberHomeomorph.toEquiv,Nat.card_fin]
abbrev DisjointCopiesCover := @p169_l16

theorem p169_l16_disconnected (Y : Type) [TopologicalSpace Y] [Nonempty Y]
    (n : ℕ) (hn : 2 ≤ n) : ¬ PreconnectedSpace (Y × Fin n) := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty Y›
  have lc : IsLocallyConstant (Prod.snd : Y × Fin n → Fin n) :=
    (IsLocallyConstant.iff_continuous _).mpr continuous_snd
  have eq : (⟨0,by omega⟩ : Fin n) = ⟨1,by omega⟩ :=
    lc.apply_eq_of_preconnectedSpace (y,⟨0,by omega⟩) (y,⟨1,by omega⟩)
  exact Nat.zero_ne_one (congrArg Fin.val eq)
abbrev DistinctCopiesAreSeparated := p169_l16_disconnected

theorem figure_7_18 :
    IsCoveringMap (Prod.fst : Circle × Fin 4 → Circle) ∧
    (∀ y : Circle, Nat.card ↥((Prod.fst : Circle × Fin 4 → Circle) ⁻¹' {y}) = 4) ∧
    ¬ PreconnectedSpace (Circle × Fin 4) := by
  refine ⟨(p169_l16 Circle 4).1,(p169_l16 Circle 4).2,fun h => ?_⟩
  have lc : IsLocallyConstant (Prod.snd : Circle × Fin 4 → Fin 4) :=
    (IsLocallyConstant.iff_continuous _).mpr continuous_snd
  exact (by decide : (0 : Fin 4) ≠ 1) (lc.apply_eq_of_preconnectedSpace (1,0) (1,1))
abbrev FourSeparateCircles := figure_7_18

lemma productCover (Z : Type) [TopologicalSpace Z] (h : IsCoveringMap p) :
    IsCoveringMap (fun u : Z × X => (u.1,p u.2)) := by
  rintro ⟨z,y⟩
  obtain ⟨d,U,hy,ho,hp,H,hH⟩ := h y
  let W := (univ : Set Z) ×ˢ U
  let q := fun u : Z × X => (u.1,p u.2)
  have ev : IsEvenlyCovered q (z,y) (p ⁻¹' {y}) := by
    refine ⟨d,W,⟨trivial,hy⟩,isOpen_univ.prod ho,isOpen_univ.prod hp,
      (Homeomorph.Set.prod (univ : Set Z) (p ⁻¹' U)).trans
        (((Homeomorph.refl _).prodCongr H).trans ((Homeomorph.prodAssoc _ _ _).symm.trans
          ((Homeomorph.Set.prod _ _).symm.prodCongr (Homeomorph.refl _)))),?_⟩
    intro x
    exact Prod.ext rfl (hH ⟨x.val.2,x.property.2⟩)
  exact ev.to_isEvenlyCovered_preimage

def productFiber (p : X → Y) (z : Z) (y : Y) :
    ↥((fun u : Z × X => (u.1,p u.2)) ⁻¹' {(z,y)}) ≃ ↥(p ⁻¹' {y}) where
  toFun x := ⟨x.val.2,congrArg Prod.snd (show (x.val.1,p x.val.2) = (z,y) from x.property)⟩
  invFun x := ⟨(z,x.val),Prod.ext rfl x.property⟩
  left_inv x := Subtype.ext (Prod.ext
    (congrArg Prod.fst (show (x.val.1,p x.val.2) = (z,y) from x.property)).symm rfl)
  right_inv _ := rfl

end
end Kinsey.TopologyOfSurfaces.Chapter07
