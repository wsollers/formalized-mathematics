import Laures.ABasicCourseInTopology.Chapter02.Sums
import Laures.ABasicCourseInTopology.Chapter09.VectorBundles
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Module Set Topology
open scoped Matrix TensorProduct

variable {B K : Type*} [TopologicalSpace B] [RCLike K] {m n : ℕ}

structure FramePatch (V : B → Type*) (K : Type*) [RCLike K] (n : ℕ)
    [∀ b, AddCommGroup (V b)] [∀ b, Module K (V b)] [TopologicalSpace (Σ b, V b)] where
  region : Set B
  isOpen : IsOpen region
  frame : FrameField V K n
  chart : FrameChart V frame region

section Input
variable {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module K (V b)]
  [TopologicalSpace (Σ b, V b)]

lemma frameCover (bundle : FixedRankVectorBundle V K n) (b : B) :
    ∃ p : FramePatch V K n, b ∈ p.region := by
  obtain ⟨U,hU,hb,e,he⟩ := bundle.2 b
  exact ⟨⟨U,hU,e,he⟩,hb⟩

-- Write a single unit column in the source chart and read it in the target.
lemma FramePatch.entry (p q : FramePatch V K n) {Z : Type*} [TopologicalSpace Z]
    {x : Z → B} (hx : Continuous x) (hp : ∀ z, x z ∈ p.region)
    (hq : ∀ z, x z ∈ q.region) (i j : Fin n) :
    Continuous fun z => (p.frame (x z)).repr (q.frame (x z) j) i := by
  let unit : Fin n → K := Pi.single j 1
  have column := q.chart.2.comp_continuous (hx.prodMk (continuous_const (y := unit))) hq
  have coordinates := p.chart.1.comp_continuous column hp
  refine ((continuous_apply i).comp coordinates).congr ?_
  intro z
  change (p.frame (x z)).equivFun ((q.frame (x z)).equivFun.symm unit) i = _
  simp [unit,Basis.equivFun_symm_apply,Basis.equivFun_apply]

end Input

section Output
variable (V : B → Type*) [∀ b, AddCommGroup (V b)] [∀ b, Module K (V b)]
  {ι : Type*} (region : ι → Set B) (frame : ι → FrameField V K n)

-- Require every induced chart, not just the existence of some bundle
-- topology on a family of vector spaces of the right dimension.
def RealizesFrames : Prop :=
  ∃ t : TopologicalSpace (Σ b, V b),
    letI := t
    FixedRankVectorBundle V K n ∧ ∀ i, FrameChart V (frame i) (region i)

lemma glueFrames (opened : ∀ i, IsOpen (region i)) (cover : ∀ b, ∃ i, b ∈ region i)
    (entry : ∀ i j row col, Continuous fun b : ↥(region i ∩ region j) =>
      (frame i b.val).repr (frame j b.val col) row) :
    RealizesFrames V region frame := by
  let D (i : ι) := (Prod.fst : B × (Fin n → K) → B) ⁻¹' region i
  let put (i : ι) (u : ↥(D i)) := writeFrame V (frame i) u.val
  letI t : TopologicalSpace (Σ b, V b) := FamilyCoinduced (A := fun i => ↥(D i)) put
  have projection : Continuous (Sigma.fst : (Σ b, V b) → B) :=
    (Chapter02.final_test (A := fun i => ↥(D i)) put _ Sigma.fst).mpr
      fun _ => continuous_subtype_val.fst
  have chart (i : ι) : FrameChart V (frame i) (region i) := by
    constructor
    · apply (continuousOn_open_iff ((opened i).preimage projection)).mpr
      intro U hU
      apply (Chapter02.p038_l08 (A := fun i => ↥(D i)) put _).mpr
      intro j
      let overlap := (fun u : ↥(D j) => u.val.1) ⁻¹' region i
      have read : ContinuousOn (readFrame V (frame i) ∘ put j) overlap := by
        apply continuousOn_iff_continuous_restrict.mpr
        let base (u : ↥overlap) : ↥(region i ∩ region j) :=
          ⟨u.val.val.1,u.property,u.val.property⟩
        have baseContinuous : Continuous base :=
          (continuous_subtype_val.subtype_val.fst).subtype_mk _
        have matrix : Continuous fun b : ↥(region i ∩ region j) =>
            (frame i b.val).toMatrix (frame j b.val) :=
          continuous_matrix (entry i j)
        have vector : Continuous fun u : ↥overlap => u.val.val.2 :=
          continuous_subtype_val.subtype_val.snd
        refine ((matrix.comp baseContinuous).matrix_mulVec vector).congr ?_
        intro u
        let b := u.val.val.1
        let v := (frame j b).equivFun.symm u.val.val.2
        change (frame i b).toMatrix (frame j b) *ᵥ u.val.val.2 = (frame i b).equivFun v
        have changeOfBasis : (frame i b).toMatrix (frame j b) *ᵥ (frame j b).equivFun v =
            (frame i b).equivFun v := Basis.toMatrix_mulVec_repr _ _ _
        simpa only [v,LinearEquiv.apply_symm_apply] using changeOfBasis
      exact read.isOpen_inter_preimage ((opened i).preimage continuous_subtype_val.fst) hU
    · exact continuousOn_iff_continuous_restrict.mpr
        (((Chapter02.p038_l14 (A := fun i => ↥(D i)) put t).mp le_rfl) i)
  refine ⟨t,⟨projection,fun b => ?_⟩,chart⟩
  obtain ⟨i,hi⟩ := cover b
  exact ⟨region i,opened i,hi,frame i,chart i⟩

end Output

section Operations
variable {V W : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module K (V b)]
  [∀ b, AddCommGroup (W b)] [∀ b, Module K (W b)]
  [TopologicalSpace (Σ b, V b)] [TopologicalSpace (Σ b, W b)]

abbrev commonRegion (p : FramePatch V K m × FramePatch W K n) :=
  p.1.region ∩ p.2.region

lemma commonCover (v : FixedRankVectorBundle V K m) (w : FixedRankVectorBundle W K n)
    (b : B) : ∃ p : FramePatch V K m × FramePatch W K n, b ∈ commonRegion p := by
  obtain ⟨p,hp⟩ := frameCover v b
  obtain ⟨q,hq⟩ := frameCover w b
  exact ⟨(p,q),hp,hq⟩

theorem p205_l06 (v : FixedRankVectorBundle V K m) (w : FixedRankVectorBundle W K n) :
    RealizesFrames (K := K) (n := m + n) (fun b => V b × W b) commonRegion
      (fun (p : FramePatch V K m × FramePatch W K n) b =>
        ((p.1.frame b).prod (p.2.frame b)).reindex finSumFinEquiv) := by
  refine glueFrames _ _ _ ?_ (commonCover v w) ?_
  · exact fun p => p.1.isOpen.inter p.2.isOpen
  intro p q i j
  have left := p.1.entry q.1 (continuous_subtype_val :
    Continuous fun b : ↥(commonRegion p ∩ commonRegion q) => b.val)
    (fun b => b.property.1.1) (fun b => b.property.2.1)
  have right := p.2.entry q.2 (continuous_subtype_val :
    Continuous fun b : ↥(commonRegion p ∩ commonRegion q) => b.val)
    (fun b => b.property.1.2) (fun b => b.property.2.2)
  simp only [Basis.repr_reindex_apply,Basis.reindex_apply]
  cases (finSumFinEquiv (m := m) (n := n)).symm i <;>
    cases (finSumFinEquiv (m := m) (n := n)).symm j <;>
    simp only [Basis.prod_repr_inl,Basis.prod_repr_inr,Basis.prod_apply_inl_fst,
      Basis.prod_apply_inr_fst,Basis.prod_apply_inl_snd,Basis.prod_apply_inr_snd,
      map_zero,Finsupp.zero_apply]
  · exact left _ _
  · exact continuous_const
  · exact continuous_const
  · exact right _ _
abbrev DirectSumBundle := @p205_l06

theorem p205_l06_tensor (v : FixedRankVectorBundle V K m) (w : FixedRankVectorBundle W K n) :
    RealizesFrames (K := K) (n := m * n) (fun b => V b ⊗[K] W b) commonRegion
      (fun (p : FramePatch V K m × FramePatch W K n) b =>
        ((p.1.frame b).tensorProduct (p.2.frame b)).reindex finProdFinEquiv) := by
  refine glueFrames _ _ _ ?_ (commonCover v w) ?_
  · exact fun p => p.1.isOpen.inter p.2.isOpen
  intro p q i j
  have base : Continuous (fun b : ↥(commonRegion p ∩ commonRegion q) => b.val) :=
    continuous_subtype_val
  obtain ⟨⟨r,s⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := n)).surjective i
  obtain ⟨⟨t,u⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := n)).surjective j
  simp only [Basis.repr_reindex_apply,Basis.reindex_apply,Equiv.symm_apply_apply,
    Basis.tensorProduct_apply,Basis.tensorProduct_repr_tmul_apply,smul_eq_mul]
  exact (p.2.entry q.2 base (fun b => b.property.1.2) (fun b => b.property.2.2) s u).mul
    (p.1.entry q.1 base (fun b => b.property.1.1) (fun b => b.property.2.1) r t)
abbrev TensorProductBundle := @p205_l06_tensor

theorem p205_l06_dual (v : FixedRankVectorBundle V K m) :
    RealizesFrames (K := K) (n := m) (fun b => Dual K (V b)) FramePatch.region
      (fun (p : FramePatch V K m) b => (p.frame b).dualBasis) := by
  refine glueFrames _ _ _ FramePatch.isOpen (frameCover v) ?_
  intro p q i j
  simp only [Basis.dualBasis_repr,Basis.dualBasis_apply]
  exact q.entry p continuous_subtype_val (fun b => b.property.2) (fun b => b.property.1) j i
abbrev DualBundle := @p205_l06_dual

private lemma homEntry {E F : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (a c : Basis (Fin m) K E) (b d : Basis (Fin n) K F) (i j : Fin m × Fin n) :
    ((a.dualBasis.tensorProduct b).map (dualTensorHomEquivOfBasis a)).repr
      (((c.dualBasis.tensorProduct d).map (dualTensorHomEquivOfBasis c)) j) i =
        b.repr (d j.2) i.2 * c.repr (a i.1) j.1 := by
  -- The forward tensor-to-Hom map is independent of the basis used for its inverse.
  change (a.dualBasis.tensorProduct b).repr ((dualTensorHomEquivOfBasis a).symm
    (dualTensorHomEquivOfBasis a ((c.dualBasis.tensorProduct d) j))) i = _
  rw [LinearEquiv.symm_apply_apply,Basis.tensorProduct_apply']
  obtain ⟨r,s⟩ := i
  rw [Basis.tensorProduct_repr_tmul_apply,Basis.dualBasis_repr,Basis.dualBasis_apply,smul_eq_mul]

theorem p205_l06_hom (v : FixedRankVectorBundle V K m) (w : FixedRankVectorBundle W K n) :
    RealizesFrames (K := K) (n := m * n) (fun b => V b →ₗ[K] W b) commonRegion
      (fun (p : FramePatch V K m × FramePatch W K n) b =>
        (((p.1.frame b).dualBasis.tensorProduct (p.2.frame b)).map
          (dualTensorHomEquivOfBasis (p.1.frame b))).reindex finProdFinEquiv) := by
  refine glueFrames _ _ _ ?_ (commonCover v w) ?_
  · exact fun p => p.1.isOpen.inter p.2.isOpen
  intro p q i j
  have base : Continuous (fun b : ↥(commonRegion p ∩ commonRegion q) => b.val) :=
    continuous_subtype_val
  simp only [Basis.repr_reindex_apply,Basis.reindex_apply,homEntry]
  exact (p.2.entry q.2 base (fun b => b.property.1.2) (fun b => b.property.2.2) _ _).mul
    (q.1.entry p.1 base (fun b => b.property.2.1) (fun b => b.property.1.1) _ _)
abbrev HomBundle := @p205_l06_hom

def wedgeIndices (m r : ℕ) : powersetCard (Fin m) r ≃ Fin (m.choose r) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_eq_nat_card,powersetCard.card,Nat.card_fin])

theorem p205_l07 (v : FixedRankVectorBundle V K m) (r : ℕ) :
    RealizesFrames (K := K) (n := m.choose r) (fun b => ⋀[K]^r (V b)) FramePatch.region
      (fun (p : FramePatch V K m) b =>
        ((p.frame b).exteriorPower r).reindex (wedgeIndices m r)) := by
  refine glueFrames _ _ _ FramePatch.isOpen (frameCover v) ?_
  intro p q i j
  simp only [Basis.repr_reindex_apply,Basis.reindex_apply,exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply,exteriorPower.ιMulti_family,exteriorPower.ιMultiDual_apply_ιMulti]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro row col
  exact p.entry q continuous_subtype_val (fun b => b.property.1) (fun b => b.property.2) _ _
abbrev ExteriorPowerBundle := @p205_l07

end Operations
end Laures.ABasicCourseInTopology.Chapter09
