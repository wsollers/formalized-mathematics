import Laures.ABasicCourseInTopology.Chapter04.Mapping
import Laures.ABasicCourseInTopology.Chapter04.CompactExercises
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology Filter
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem exercise_4_4_78_continuous :
    Continuous (ContinuousMap.const X : Y → C(X,Y)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
abbrev ConstantFamily := @exercise_4_4_78_continuous

theorem exercise_4_4_78_adjoint :
    Function.uncurry (fun y x => ContinuousMap.const X y x) = (Prod.fst : Y × X → Y) := rfl
abbrev ConstantAdjoint := @exercise_4_4_78_adjoint

universe u
theorem exercise_4_4_79 (Y : Type*) [TopologicalSpace Y] :
    T2Space Y ↔ ∀ (X : Type u) [TopologicalSpace X], T2Space C(X,Y) := by
  constructor
  · intro _ _ _
    infer_instance
  · intro h
    letI : T2Space C(PUnit.{u+1},Y) := h _
    exact (Homeomorph.continuousMapOfUnique (X := PUnit.{u+1}) (Y := Y)).symm.t2Space
abbrev TestHausdorffByMaps := exercise_4_4_79

def splitSum : C(X ⊕ Y,Z) ≃ C(X,Z) × C(Y,Z) where
  toFun f := (f.comp ⟨Sum.inl,continuous_inl⟩, f.comp ⟨Sum.inr,continuous_inr⟩)
  invFun p := ⟨Sum.elim p.1 p.2, continuous_sum_dom.mpr ⟨p.1.continuous,p.2.continuous⟩⟩
  left_inv f := by ext x; cases x <;> rfl
  right_inv p := rfl

theorem exercise_4_4_80_sum_continuous :
    Continuous (splitSum : C(X ⊕ Y,Z) → C(X,Z) × C(Y,Z)) :=
  (theorem_4_4_5_pre ⟨Sum.inl,continuous_inl⟩).prodMk
    (theorem_4_4_5_pre ⟨Sum.inr,continuous_inr⟩)
abbrev SplitSumContinuous := @exercise_4_4_80_sum_continuous

def exercise_4_4_80_sum_homeomorph (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : C(X ⊕ Y,Z) ≃ₜ C(X,Z) × C(Y,Z) where
  toEquiv := splitSum
  continuous_toFun := exercise_4_4_80_sum_continuous
  continuous_invFun := by
    apply ContinuousMap.continuous_compactOpen.mpr
    intro K hK U hU
    have he : {p : C(X,Z) × C(Y,Z) | MapsTo (splitSum.invFun p) K U} =
        p080_l23 (Sum.inl ⁻¹' K) U ×ˢ p080_l23 (Sum.inr ⁻¹' K) U := by
      ext p
      constructor
      · intro h
        exact ⟨fun _ hx => h (show Sum.inl _ ∈ K from hx),
          fun _ hy => h (show Sum.inr _ ∈ K from hy)⟩
      · rintro ⟨hl,hr⟩ (x|y) h
        · exact hl h
        · exact hr h
    rw [he]
    exact (ContinuousMap.isOpen_setOf_mapsTo (IsClosedEmbedding.inl.isCompact_preimage hK)
      hU).prod (ContinuousMap.isOpen_setOf_mapsTo (IsClosedEmbedding.inr.isCompact_preimage hK) hU)
abbrev SplitSumHomeomorphism := exercise_4_4_80_sum_homeomorph

def splitProd : C(X,Y × Z) ≃ C(X,Y) × C(X,Z) where
  toFun f := (ContinuousMap.fst.comp f, ContinuousMap.snd.comp f)
  invFun p := p.1.prodMk p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem exercise_4_4_80_prod_continuous :
    Continuous (splitProd : C(X,Y × Z) → C(X,Y) × C(X,Z)) :=
  (theorem_4_4_5_post ContinuousMap.fst).prodMk (theorem_4_4_5_post ContinuousMap.snd)
abbrev SplitProductContinuous := @exercise_4_4_80_prod_continuous

private def truth (U : Set X) (ho : IsOpen U) : C(X,Prop) :=
  ⟨fun x => x ∈ U, continuous_Prop.mpr ho⟩

-- Only windows excluding False constrain the support of an open-set classifier.
private theorem compactConstraint [T1Space X] {U : Set X} (ho : IsOpen U)
    {N : Set C(X,Prop)} (hn : N ∈ 𝓝 (truth U ho)) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K,
      truth (U \ {x}) (ho.sdiff isClosed_singleton) ∈ N := by
  obtain ⟨S, hS, h, hsub⟩ := ContinuousMap.mem_nhds_iff.mp hn
  let D := {p ∈ S | False ∉ p.2}
  have hd : D.Finite := hS.subset (fun _ hp => hp.1)
  refine ⟨⋃ p ∈ D, p.1, hd.isCompact_biUnion (fun p hp => (h _ _ hp.1).1), ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨K,V⟩, hp, hk⟩ := mem_iUnion₂.mp hx
    by_contra hn
    have hv : (x ∈ U) ∈ V := (h K V hp.1).2.2 hk
    exact hp.2 (by simpa [hn] using hv)
  · intro x hx
    apply hsub
    intro K V hp y hy
    change (y ∈ U \ {x}) ∈ V
    by_cases he : y = x
    · subst y
      have hv : False ∈ V := Classical.byContradiction fun hnot =>
        hx (mem_iUnion₂.mpr ⟨(K,V), ⟨hp,hnot⟩,hy⟩)
      simpa using hv
    · have hv : (y ∈ U) ∈ V := (h K V hp).2.2 hy
      simpa [he] using hv

private theorem compactRefinement [CompactSpace X] [T1Space X]
    (hc : Continuous (splitProd.symm : C(X,Prop) × C(X,Prop) → C(X,Prop × Prop)))
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (h : ∀ x, x ∈ U ∨ x ∈ V) :
    ∃ A B, IsCompact A ∧ A ⊆ U ∧ IsCompact B ∧ B ⊆ V ∧ ∀ x, x ∈ A ∨ x ∈ B := by
  let W := {p : Prop × Prop | p.1 ∨ p.2}
  have hw : IsOpen W := by
    have he : W = Prod.fst ⁻¹' {True} ∪ Prod.snd ⁻¹' {True} := by ext; simp [W]
    rw [he]
    exact (isOpen_singleton_true.preimage continuous_fst).union
      (isOpen_singleton_true.preimage continuous_snd)
  have ho := (ContinuousMap.isOpen_setOf_mapsTo isCompact_univ hw).preimage hc
  obtain ⟨N, hn, M, hm, hsub⟩ := mem_nhds_prod_iff.mp
    (ho.mem_nhds (x := (truth U hu, truth V hv)) (fun x _ => h x))
  obtain ⟨A, ha, hau, hA⟩ := compactConstraint hu hn
  obtain ⟨B, hb, hbv, hB⟩ := compactConstraint hv hm
  refine ⟨A,B,ha,hau,hb,hbv,fun x => ?_⟩
  by_contra! hx
  have he : x ∈ U \ {x} ∨ x ∈ V \ {x} :=
    hsub (show (_,_) ∈ N ×ˢ M from ⟨hA x hx.1,hB x hx.2⟩) (mem_univ x)
  simp at he

private theorem rationalTrace {B : Set (OnePoint ℚ)} (hc : IsCompact B) :
    IsClosed (OnePoint.some ⁻¹' B : Set ℚ) := by
  apply (CompactlyGeneratedSpace.isClosed_iff_of_t2 _).mpr
  intro K hK
  have h := hc.inter_right (OnePoint.isClosed_image_coe.mpr ⟨hK.isClosed,hK⟩)
  have e := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' h
    (inter_subset_right.trans (image_subset_range _ _))
  rw [preimage_inter, preimage_image_eq _ OnePoint.coe_injective] at e
  exact e.isClosed

theorem exercise_4_4_80_prod_homeomorph :
    ¬ IsHomeomorph (splitProd : C(OnePoint ℚ,Prop × Prop) →
        C(OnePoint ℚ,Prop) × C(OnePoint ℚ,Prop)) := by
  intro he
  let e := he.homeomorph _
  have hc : Continuous (splitProd.symm :
      C(OnePoint ℚ,Prop) × C(OnePoint ℚ,Prop) → C(OnePoint ℚ,Prop × Prop)) :=
    e.symm.continuous.congr fun p => e.injective
      ((e.apply_symm_apply p).trans (splitProd.apply_symm_apply p).symm)
  apply exercise_4_1_74
  apply theorem_4_1_13
  intro q
  obtain ⟨A,B,ha,hu,hb,hv,h⟩ := compactRefinement hc OnePoint.isOpen_range_coe
    (isOpen_compl_singleton (x := OnePoint.some q)) (by
      intro x
      by_cases hx : x = OnePoint.some q
      · exact Or.inl ⟨q,hx.symm⟩
      · exact Or.inr hx)
  refine ⟨_, OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' ha hu,
    mem_of_superset ((rationalTrace hb).isOpen_compl.mem_nhds (x := q)
      (fun he => hv he rfl)) ?_⟩
  exact fun x hx => (h (OnePoint.some x)).resolve_right hx
abbrev SplitProductNotHomeomorphism := exercise_4_4_80_prod_homeomorph

end Laures.ABasicCourseInTopology.Chapter04
