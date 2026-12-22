import Laures.ABasicCourseInTopology.Chapter11.Resolutions
import Laures.ABasicCourseInTopology.Chapter11.Faces
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.GroupAction.Defs

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite Topology
open scoped unitInterval
universe u

variable {U : Type u} [TopologicalSpace U]

def totalDiagram (U : Type u) [TopologicalSpace U] : SimplicialObject TopCat.{u} where
  obj degree := TopCat.of (Fin (degree.unop.len + 1) → U)
  map restriction := TopCat.ofHom ⟨fun tuple => tuple ∘ restriction.unop.toOrderHom,
    continuous_pi (fun index => continuous_apply _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def totalResolution (U : Type u) [TopologicalSpace U] :
    FiberResolution (ContinuousMap.const U (PUnit.unit : PUnit.{u + 1})) ≅ totalDiagram U :=
  NatIso.ofComponents (fun degree => TopCat.isoOfHomeo (TotalRelationTuples U degree.unop.len))
    (fun _ => rfl)

abbrev ThickPoint (U : Type u) [TopologicalSpace U] := SpaceRealization (totalDiagram U)

private def addInitial {source target : SimplexCategory} (arrow : source ⟶ target) :
    ⦋source.len + 1⦌ ⟶ ⦋target.len + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cons 0 (fun index => (arrow.toOrderHom index).succ), by
    intro first last ordered
    cases first using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ first =>
      cases last using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero first.val ordered)
      | succ last =>
        exact Fin.succ_le_succ_iff.mpr (arrow.toOrderHom.monotone
          (Fin.succ_le_succ_iff.mp ordered))⟩

private def coneWeights {n : ℕ} (time : I) (weights : GeometricSimplex n) :
    GeometricSimplex (n + 1) :=
  ⟨time.val • (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2))).val +
    (1 - time.val) • (stdSimplex.map Fin.succ weights).val,
    (CompactConvexSimplex _).2 (stdSimplex.vertex _).property
      (stdSimplex.map Fin.succ weights).property time.property.1
      (sub_nonneg.mpr time.property.2) (by ring)⟩

private lemma coneNatural {source target : SimplexCategory} (arrow : source ⟶ target)
    (time : I) (weights : GeometricSimplex source.len) :
    stdSimplex.map (addInitial arrow).toOrderHom (coneWeights time weights) =
      coneWeights time (stdSimplex.map arrow.toOrderHom weights) := by
  have shifted : stdSimplex.map (addInitial arrow).toOrderHom (stdSimplex.map Fin.succ weights) =
      stdSimplex.map Fin.succ (stdSimplex.map arrow.toOrderHom weights) := by
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    rfl
  have fixed := stdSimplex.map_vertex (S := ℝ) (addInitial arrow).toOrderHom 0
  apply stdSimplex.ext
  change FunOnFinite.linearMap ℝ ℝ (addInitial arrow).toOrderHom
      (time.val • (stdSimplex.vertex (S := ℝ) 0).val +
        (1 - time.val) • (stdSimplex.map Fin.succ weights).val) =
    time.val • (stdSimplex.vertex (S := ℝ) 0).val +
      (1 - time.val) • (stdSimplex.map Fin.succ (stdSimplex.map arrow.toOrderHom weights)).val
  rw [map_add, map_smul, map_smul]
  rw [show FunOnFinite.linearMap ℝ ℝ (addInitial arrow).toOrderHom
      (stdSimplex.vertex (S := ℝ) 0).val = (stdSimplex.vertex (S := ℝ) 0).val from
      congrArg Subtype.val fixed,
    show FunOnFinite.linearMap ℝ ℝ (addInitial arrow).toOrderHom
      (stdSimplex.map Fin.succ weights).val =
      (stdSimplex.map Fin.succ (stdSimplex.map arrow.toOrderHom weights)).val from
      congrArg Subtype.val shifted]

private def cone (base : U) (time : I) : ThickPoint U → ThickPoint U :=
  Quot.lift (fun piece : SpacePieces (totalDiagram U) =>
    Quot.mk _ ⟨⦋piece.1.len + 1⦌, Fin.cons base piece.2.1, coneWeights time piece.2.2⟩) (by
      intro left right related
      cases related with
      | move arrow tuple weights =>
        have move := Quot.sound (SpaceRelation.move (diagram := totalDiagram U) (addInitial arrow)
          (Fin.cons base tuple) (coneWeights time weights))
        have prepend : (totalDiagram U).map (addInitial arrow).op (Fin.cons base tuple) =
            Fin.cons base ((totalDiagram U).map arrow.op tuple) := by
          funext index
          cases index using Fin.cases <;> rfl
        rw [prepend, coneNatural] at move
        exact move)

private lemma coneContinuous (base : U) : Continuous (fun pair : I × ThickPoint U =>
    cone base pair.1 pair.2) := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_right
  let rearrange : I × SpacePieces (totalDiagram U) ≃ₜ
      Σ degree : SimplexCategory, ((Fin (degree.len + 1) → U) × GeometricSimplex degree.len) × I :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  rw [rearrange.symm.isQuotientMap.continuous_iff]
  apply continuous_sigma
  intro degree
  change Continuous (fun pair : ((Fin (degree.len + 1) → U) × GeometricSimplex degree.len) × I =>
    Quot.mk (SpaceRelation (totalDiagram U))
      ⟨⦋degree.len + 1⦌, Fin.cons base pair.1.1, coneWeights pair.2 pair.1.2⟩)
  apply (continuous_quot_mk (r := SpaceRelation (totalDiagram U))).comp'
  apply (continuous_sigmaMk (i := ⦋degree.len + 1⦌)).comp'
  apply Continuous.prodMk
  · apply continuous_pi
    intro index
    cases index using Fin.cases with
    | zero => exact continuous_const
    | succ index => exact (continuous_apply index).comp continuous_fst.fst
  · unfold coneWeights
    apply Continuous.subtype_mk
    exact (continuous_snd.subtype_val.smul continuous_const).add
      ((continuous_const.sub continuous_snd.subtype_val).smul
        (continuous_subtype_val.comp ((stdSimplex.continuous_map Fin.succ).comp continuous_fst.snd)))

theorem p242_l10_corrected (base : U) : ContractibleSpace (ThickPoint U) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨Quot.mk _ ⟨⦋0⦌, fun _ => base, stdSimplex.vertex 0⟩,
    ⟨{ toFun := fun pair => cone base pair.1 pair.2
       continuous_toFun := coneContinuous base
       map_zero_left := ?_
       map_one_left := ?_ }⟩⟩
  · intro point
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨degree, tuple, weights⟩ := piece
      let shift : degree ⟶ ⦋degree.len + 1⦌ :=
        SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ ordered => Fin.succ_le_succ_iff.mpr ordered⟩
      have move := Quot.sound (SpaceRelation.move (diagram := totalDiagram U) shift
        (Fin.cons base tuple) weights)
      have initial : coneWeights 0 weights = stdSimplex.map shift.toOrderHom weights := by
        apply stdSimplex.ext
        simp [coneWeights, shift]
      change Quot.mk (SpaceRelation (totalDiagram U))
        ⟨⦋degree.len + 1⦌, Fin.cons base tuple, coneWeights 0 weights⟩ = _
      rw [initial]
      exact move.symm
  · intro point
    induction point using Quot.ind with
    | _ piece =>
      obtain ⟨degree, tuple, weights⟩ := piece
      let select := SimplexCategory.const ⦋0⦌ ⦋degree.len + 1⦌ 0
      have move := Quot.sound (SpaceRelation.move (diagram := totalDiagram U) select
        (Fin.cons base tuple) (stdSimplex.vertex 0))
      have final : coneWeights 1 weights = stdSimplex.vertex 0 := by
        apply stdSimplex.ext; simp [coneWeights]
      change Quot.mk (SpaceRelation (totalDiagram U))
        ⟨⦋degree.len + 1⦌, Fin.cons base tuple, coneWeights 1 weights⟩ = _
      rw [final]
      rw [stdSimplex.map_vertex] at move
      exact move.symm
abbrev ContractTotalResolution := @p242_l10_corrected

theorem p242_l10_counterexample : ¬ ContractibleSpace (ThickPoint Empty) := by
  intro contracts
  obtain ⟨equivalence⟩ := ContractibleSpace.hequiv_unit (ThickPoint Empty)
  obtain ⟨piece,_⟩ := Quot.mk_surjective (equivalence.invFun ())
  exact (piece.2.1 0).elim
abbrev EmptyResolutionHasNoCenter := p242_l10_counterexample

variable (G : Type u) [Group G]

def p242_l16 [MulAction G U] : SimplicialObject TopCat.{u} :=
  FiberResolution (U := U)
    (⟨Quotient.mk (MulAction.orbitRel G U), continuous_quotient_mk'⟩ :
      C(U, Quotient (MulAction.orbitRel G U)))
abbrev OrbitResolution := @p242_l16

theorem p242_l18 [TopologicalSpace G] :
    Subsingleton (Quotient (MulAction.orbitRel G G)) ∧ ContractibleSpace (ThickPoint G) := by
  refine ⟨⟨?_⟩, ContractTotalResolution (1 : G)⟩
  intro first second
  induction first using Quotient.ind with
  | _ left =>
    induction second using Quotient.ind with
    | _ right => exact Quotient.sound ⟨left * right⁻¹, by simp [smul_eq_mul]⟩
abbrev UniversalContractibleSpace := p242_l18

private theorem firstActiveExists {n : ℕ} (weights : GeometricSimplex n) :
    ∃ index, weights index ≠ 0 ∧ ∀ other, weights other ≠ 0 → index ≤ other := by
  let support := Finset.univ.filter fun index => weights index ≠ 0
  have inhabited : support.Nonempty := by
    by_contra empty
    have allZero : ∀ index, weights index = 0 := by
      simpa [support, Finset.Nonempty] using empty
    have total := stdSimplex.sum_eq_one weights
    exact zero_ne_one ((Finset.sum_eq_zero (fun vertex _ => allZero vertex)).symm.trans total)
  refine ⟨support.min' inhabited, (Finset.mem_filter.mp (Finset.min'_mem support inhabited)).2, ?_⟩
  intro other active
  exact Finset.min'_le support other (Finset.mem_filter.mpr ⟨Finset.mem_univ other, active⟩)

private def firstActive {n : ℕ} (weights : GeometricSimplex n) :=
  (firstActiveExists weights).choose

private lemma firstActive_map {m n : ℕ} (index : Fin (m + 1) →o Fin (n + 1))
    (weights : GeometricSimplex m) :
    firstActive (stdSimplex.map index weights) = index (firstActive weights) := by
  have source := (firstActiveExists weights).choose_spec
  have target := (firstActiveExists (stdSimplex.map index weights)).choose_spec
  apply le_antisymm
  · apply target.2
    rw [weightAt]
    exact (lt_of_lt_of_le (lt_of_le_of_ne (stdSimplex.zero_le weights _) source.1.symm)
      (Finset.single_le_sum (f := weights.val)
        (s := Finset.univ.filter fun vertex => index vertex = index (firstActive weights))
        (fun vertex _ => stdSimplex.zero_le weights vertex)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))).ne'
  · by_contra! before
    apply target.1
    rw [weightAt]
    apply Finset.sum_eq_zero
    intro vertex member
    by_contra active
    exact before.not_ge ((index.monotone (source.2 vertex active)).trans_eq
      (Finset.mem_filter.mp member).2)

-- This label is invariant under all reindexings; no continuity is needed.
private def leadingLabel : ThickPoint U → U :=
  Quot.lift (fun piece => piece.2.1 (firstActive piece.2.2)) (by
    intro left right related
    cases related with
    | move arrow tuple weights =>
      exact congrArg tuple (firstActive_map arrow.toOrderHom weights).symm)

variable {G} [TopologicalSpace G]

def translate (element : G) : ThickPoint G → ThickPoint G :=
  Quot.lift (fun piece : SpacePieces (totalDiagram G) =>
    Quot.mk _ ⟨piece.1, fun index => element * piece.2.1 index, piece.2.2⟩) (by
      intro left right related
      cases related with
      | move arrow tuple weights =>
        exact Quot.sound (SpaceRelation.move (diagram := totalDiagram G) arrow
          (fun index => element * tuple index) weights))

theorem p242_l19 [IsTopologicalGroup G] :
    (∀ point : ThickPoint G, translate 1 point = point) ∧
    (∀ first second : G, ∀ point, translate (first * second) point =
      translate first (translate second point)) ∧
    (∀ element : G, Continuous (translate element)) ∧
    ∀ (element : G) (point : ThickPoint G), translate element point = point → element = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point
    induction point using Quot.ind with
    | _ piece => simp [translate]
  · intro first second point
    induction point using Quot.ind with
    | _ piece => simp [translate, mul_assoc]
  · intro element
    apply (isQuotientMap_quot_mk (r := SpaceRelation (totalDiagram G))).continuous_iff.mpr
    apply continuous_sigma
    intro degree
    change Continuous (fun pair : (Fin (degree.len + 1) → G) × GeometricSimplex degree.len =>
      Quot.mk (SpaceRelation (totalDiagram G))
        ⟨degree, fun index => element * pair.1 index, pair.2⟩)
    apply (continuous_quot_mk (r := SpaceRelation (totalDiagram G))).comp'
    apply (continuous_sigmaMk (i := degree)).comp'
    apply Continuous.prodMk _ continuous_snd
    apply continuous_pi
    intro index
    exact continuous_const.mul ((continuous_apply index).comp continuous_fst)
  · intro element point fixed
    have image : leadingLabel (translate element point) = element * leadingLabel point := by
      induction point using Quot.ind with | _ piece => rfl
    rw [fixed] at image
    exact mul_right_cancel (image.symm.trans (one_mul _).symm)
abbrev FreeTranslations := @p242_l19

end Laures.ABasicCourseInTopology.Chapter11
