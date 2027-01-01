import Laures.ABasicCourseInTopology.Chapter02.Cells
import Laures.ABasicCourseInTopology.Chapter11.Cells
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Topology.CWComplex.Abstract.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Limits Simplicial Chapter02 Topology Set Filter
universe u

namespace SimplexDisk
variable {n : ℕ}

-- Work in the affine span: the simplex has empty interior in ℝⁿ⁺¹.
private def dropFirst (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] Rn n where
  toFun p := WithLp.toLp 2 (fun i : Fin n => p i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def restore (x : Rn n) : Fin (n+1) → ℝ :=
  Fin.cons (1 - ∑ i, x i) (fun i => x i)

private lemma recover (p : Fin (n+1) → ℝ) (total : ∑ i, p i = 1) :
    restore (dropFirst n p) = p := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change 1 - ∑ j : Fin n, p j.succ = p 0
    rw [Fin.sum_univ_succ] at total
    exact sub_eq_iff_eq_add.mpr total.symm
  | succ j => rfl

private def body (n : ℕ) : Set (Rn n) := dropFirst n '' stdSimplex ℝ (Fin (n+1))

private lemma inBody (x : Rn n) : x ∈ body n ↔ ∀ i, 0 ≤ restore x i := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [recover p hp.2]
    exact hp.1
  · intro h
    refine ⟨restore x,⟨h,?_⟩,?_⟩
    · rw [Fin.sum_univ_succ]
      change (1 - ∑ i, x i) + ∑ i, x i = 1
      exact sub_add_cancel _ _
    · ext i; rfl

private lemma inside (x : Rn n) (positive : ∀ i, 0 < restore x i) :
    x ∈ interior (body n) := by
  -- Set-builder bars clash with the realization notation `|X|`.
  let U (i : Fin (n+1)) : Set (Rn n) := setOf fun y => 0 < restore y i
  have coord (i : Fin (n+1)) : Continuous (fun y : Rn n => restore y i) := by
    cases i using Fin.cases with
    | zero =>
      exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
        PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j)
    | succ j => exact PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j
  apply mem_interior_iff_mem_nhds.mpr
  have opened : IsOpen (⋂ i, U i) := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (coord i)
  exact mem_of_superset (opened.mem_nhds (mem_iInter.mpr positive)) fun y hy =>
    (inBody y).mpr fun i => le_of_lt (mem_iInter.mp hy i)

private lemma centerPositive (i : Fin (n+1)) :
    0 < (stdSimplex.barycenter : GeometricSimplex n).val i := by
  rw [stdSimplex.barycenter_apply, Fintype.card_fin]
  positivity

-- Extending the ray from the barycenter beyond a wall makes that
-- coordinate negative, however short the extension is.
private lemma outside (p : GeometricSimplex n) (i : Fin (n+1)) (zero : p i = 0) :
    dropFirst n p.val ∉ interior (body n) := by
  intro inner
  let c : GeometricSimplex n := stdSimplex.barycenter
  let ray (t : ℝ) := (1+t) • p.val - t • c.val
  have continuous : Continuous (fun t => dropFirst n (ray t)) :=
    (dropFirst n).continuous_of_finiteDimensional.comp (by unfold ray; fun_prop)
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), dropFirst n (ray t) ∈ body n := by
    have atZero : dropFirst n (ray 0) ∈ interior (body n) := by simpa [ray] using inner
    exact (continuous.continuousAt.eventually_mem
      (mem_interior_iff_mem_nhds.mp atZero)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hit,pos⟩ := (near.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  have total : ∑ j, ray t j = 1 := by
    change ∑ j, ((1+t) * p j - t * c j) = 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      stdSimplex.sum_eq_one, stdSimplex.sum_eq_one]
    ring
  have nonnegative := (inBody _).mp hit i
  rw [recover _ total] at nonnegative
  change 0 ≤ (1+t) * p i - t * c i at nonnegative
  rw [zero,mul_zero,zero_sub] at nonnegative
  exact (not_le_of_gt (mul_pos pos (centerPositive i))) (neg_nonneg.mp nonnegative)

private def coordinates (n : ℕ) : GeometricSimplex n ≃ₜ ↥(body n) := by
  let f : GeometricSimplex n → ↥(body n) := fun p =>
    ⟨dropFirst n p.val,p.val,p.property,rfl⟩
  have bijective : Function.Bijective f := by
    constructor
    · intro p q same
      have eq : dropFirst n p.val = dropFirst n q.val := congrArg Subtype.val same
      exact Subtype.ext ((recover _ p.property.2).symm.trans
        ((congrArg restore eq).trans (recover _ q.property.2)))
    · rintro ⟨_,p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bijective)
    (((dropFirst n).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)

theorem pair (n : ℕ) :
    ∃ e : GeometricSimplex n ≃ₜ ↥(Disk n), ∀ p : GeometricSimplex n,
      (∃ i ∈ (univ : Set (Fin (n+1))), p i = 0) ↔ (e p).val ∈ Rim n := by
  have compact : IsCompact (body n) :=
    (CompactConvexSimplex n).1.image (dropFirst n).continuous_of_finiteDimensional
  have convex : Convex ℝ (body n) := (CompactConvexSimplex n).2.linear_image (dropFirst n)
  let c : GeometricSimplex n := stdSimplex.barycenter
  have live : (interior (body n)).Nonempty := by
    refine ⟨dropFirst n c.val,inside _ ?_⟩
    rw [recover _ c.property.2]
    exact centerPositive
  obtain ⟨h,_,whole,rim⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex live compact.isBounded
  rw [compact.isClosed.closure_eq] at whole
  let e := (coordinates n).trans ((h.image (body n)).trans (Homeomorph.setCongr whole))
  refine ⟨e,fun p => ?_⟩
  change _ ↔ h (dropFirst n p.val) ∈ Metric.sphere (0 : Rn n) 1
  rw [← rim, frontier, compact.isClosed.closure_eq]
  constructor
  · rintro ⟨i,_,zero⟩
    exact mem_image_of_mem _ ⟨⟨_,p.property,rfl⟩,outside p i zero⟩
  · rintro ⟨y,boundary,equal⟩
    obtain rfl := h.injective equal
    by_contra nonzero
    apply boundary.2
    apply inside
    rw [recover _ p.property.2]
    exact fun i => lt_of_le_of_ne (stdSimplex.zero_le p i)
      (fun eq => nonzero ⟨i,mem_univ i,eq.symm⟩)

private def rimPoints (n : ℕ) : {x : ↥(Disk n) // x.val ∈ Rim n} ≃ₜ ↥(Rim n) where
  toFun x := ⟨x.val.val,x.property⟩
  invFun y := ⟨rimIn n y,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_val.subtype_mk _
  continuous_invFun := (rimIn n).continuous.subtype_mk _

def disk (n : ℕ) : GeometricSimplex n ≃ₜ ↥(Disk n) := (pair n).choose

lemma disk_rim (n : ℕ) (p : GeometricSimplex n) :
    (∃ i ∈ (univ : Set (Fin (n+1))), p i = 0) ↔ (disk n p).val ∈ Rim n :=
  (pair n).choose_spec p

-- Seal the chosen homeomorphism so comparing the arrows never unfolds it.
attribute [irreducible] disk

private def rimWalls (n : ℕ) :
    Walls (univ : Set (Fin (n+1))) ≃ₜ {x : ↥(Disk n) // x.val ∈ Rim n} :=
  (disk n).subtype (disk_rim n)

def wall (n : ℕ) : Walls (univ : Set (Fin (n+1))) ≃ₜ ↥(Rim n) :=
  (rimWalls n).trans (rimPoints n)

def boundaryIso (n : ℕ) :
    Arrow.mk (SSet.toTop.{u}.map ∂Δ[n].ι) ≅ Arrow.mk (TopCat.diskBoundaryInclusion.{u} n) := by
  let left : SSet.toTop.obj (∂Δ[n] : SSet.{u}) ≃ₜ TopCat.diskBoundary.{u} n :=
    (RealizedBoundary n).trans ((wall n).trans Homeomorph.ulift.symm)
  let right : SSet.toTop.obj (Δ[n] : SSet.{u}) ≃ₜ TopCat.disk.{u} n :=
    (gluedHomeomorph _).symm.trans ((gluedSimplex n).trans ((disk n).trans Homeomorph.ulift.symm))
  refine Arrow.isoMk (TopCat.isoOfHomeo left) (TopCat.isoOfHomeo right) ?_
  refine ConcreteCategory.hom_ext _ _ fun point => ?_
  exact congrArg (fun p => ULift.up.{u} (disk n p)) (attachingPair n point).symm

end SimplexDisk

open HomotopicalAlgebra SSet.relativeCellComplexOfMono

private def realizedStage (X : SSet.{u}) (n : ℕ) :
    AttachCells.{u} (fun _ : Unit => SSet.toTop.{u}.map ∂Δ[n].ι)
      (SSet.toTop.map (r (emptyInclusion X) n)) where
  ι := Cell (emptyInclusion X) n
  π _ := ()
  cofan₁ := Cofan.mk _ fun c : Cell (emptyInclusion X) n => SSet.toTop.map c.ιSigmaBoundary
  cofan₂ := Cofan.mk _ fun c : Cell (emptyInclusion X) n => SSet.toTop.map c.ιSigmaStdSimplex
  isColimit₁ := isColimitOfHasCoproductOfPreservesColimit SSet.toTop
    (fun _ : Cell (emptyInclusion X) n => (∂Δ[n] : SSet.{u}))
  isColimit₂ := isColimitOfHasCoproductOfPreservesColimit SSet.toTop
    (fun _ : Cell (emptyInclusion X) n => (Δ[n] : SSet.{u}))
  m := SSet.toTop.map (l (emptyInclusion X) n)
  hm c := by
    change SSet.toTop.map c.ιSigmaBoundary ≫ SSet.toTop.map (l (emptyInclusion X) n) =
      SSet.toTop.map ∂Δ[n].ι ≫ SSet.toTop.map c.ιSigmaStdSimplex
    rw [← Functor.map_comp, ← Functor.map_comp, c.ι_l]
  g₁ := SSet.toTop.map (t (emptyInclusion X) n)
  g₂ := SSet.toTop.map (b (emptyInclusion X) n)
  isPushout := (RealizedCellAttachments X n).1

-- Map the entire skeletal colimit, not just the individual pushouts.
def realizationCW (X : SSet.{u}) : TopCat.CWComplex (SSet.toTop.obj X) := by
  have : PreservesWellOrderContinuousOfShape ℕ SSet.toTop.{u} := ⟨fun _ _ => inferInstance⟩
  let stages := (SSet.relativeCellComplex X).toTransfiniteCompositionOfShape.map SSet.toTop
  let empty := (SSet.Subcomplex.isInitialBot (X := X)).isInitialObj SSet.toTop _
  refine {
    F := stages.F
    isoBot := stages.isoBot ≪≫ empty.uniqueUpToIso initialIsInitial
    isWellOrderContinuous := stages.isWellOrderContinuous
    incl := stages.incl
    isColimit := stages.isColimit
    fac := initialIsInitial.hom_ext _ _
    attachCells := fun n _ => ?_ }
  exact (realizedStage X n).reindexCellTypes (TopCat.RelativeCWComplex.basicCell n) id
    (fun _ => SimplexDisk.boundaryIso n)

theorem p233_l09_topological (X : SSet.{u}) : Nonempty (TopCat.CWComplex (SSet.toTop.obj X)) :=
  ⟨realizationCW X⟩
abbrev RealizationIsCellComplex := p233_l09_topological

end Laures.ABasicCourseInTopology.Chapter11
