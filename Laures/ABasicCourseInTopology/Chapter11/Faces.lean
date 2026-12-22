import Laures.ABasicCourseInTopology.Chapter11.Realization
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Data.Finset.Sort

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial Opposite
universe u
variable {n m : ℕ}

theorem weightAt (index : Fin (m + 1) → Fin (n + 1)) (weights : GeometricSimplex m)
    (vertex : Fin (n + 1)) :
    stdSimplex.map index weights vertex = ∑ source with index source = vertex, weights source :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ index weights.val vertex

private lemma map_agrees_on_support (weights : GeometricSimplex m)
    {first second : Fin (m + 1) → Fin (n + 1)}
    (agree : ∀ vertex, weights vertex ≠ 0 → first vertex = second vertex) :
    stdSimplex.map first weights = stdSimplex.map second weights := by
  apply stdSimplex.ext
  funext vertex
  rw [weightAt, weightAt, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro source _
  by_cases zero : weights source = 0
  · simp [zero]
  · rw [agree source zero]

private lemma supportExists (weights : GeometricSimplex n) :
    ∃ (degree : ℕ) (support : Fin (degree + 1) ↪o Fin (n + 1)),
      ∀ vertex, vertex ∈ Set.range support ↔ weights vertex ≠ 0 := by
  classical
  let positions := Finset.univ.filter (fun vertex => weights vertex ≠ 0)
  have positive : 0 < positions.card := by
    apply Finset.card_pos.mpr
    by_contra empty
    have zero : ∀ vertex, weights vertex = 0 := by
      simpa [positions, Finset.Nonempty] using empty
    have total := stdSimplex.sum_eq_one weights
    exact zero_ne_one ((Finset.sum_eq_zero (fun vertex _ => zero vertex)).symm.trans total)
  refine ⟨positions.card - 1, positions.orderEmbOfFin (by omega), fun vertex => ?_⟩
  rw [Finset.range_orderEmbOfFin]
  simp [positions]

private lemma restoreSupport (weights : GeometricSimplex n)
    (support : Fin (m + 1) ↪o Fin (n + 1))
    (covers : ∀ vertex, vertex ∈ Set.range support ↔ weights vertex ≠ 0) :
    stdSimplex.map support (stdSimplex.map (Function.invFun support) weights) = weights := by
  rw [stdSimplex.map_comp_apply]
  refine (map_agrees_on_support weights (second := id) ?_).trans (stdSimplex.map_id_apply _)
  exact fun vertex nonzero => Function.invFun_eq ((covers vertex).mpr nonzero)

abbrev Walls (allowed : Set (Fin (n + 1))) :=
  {weights : GeometricSimplex n // ∃ vertex ∈ allowed, weights vertex = 0}

def FaceRule (complex : (Δ[n] : SSet.{u}).Subcomplex) (allowed : Set (Fin (n + 1))) :=
  ∀ {degree : ℕ} (simplex : (Δ[n] _⦋degree⦌ : Type u)),
    simplex ∈ complex.obj _ ↔ ∃ vertex ∈ allowed, vertex ∉ Set.range simplex

variable {complex : (Δ[n] : SSet.{u}).Subcomplex} {allowed : Set (Fin (n + 1))}

def barycentricProjection (n : ℕ) : C(Glued (Δ[n] : SSet.{u}), GeometricSimplex n) where
  toFun := Quot.lift (fun piece : Pieces (Δ[n] : SSet.{u}) =>
    stdSimplex.map (SSet.stdSimplex.asOrderHom piece.1.2) piece.2) (by
      intro left right related
      cases related with
      | reindex arrow simplex point =>
        exact (stdSimplex.map_comp_apply arrow.toOrderHom
          (SSet.stdSimplex.asOrderHom simplex) point).symm)
  continuous_toFun := (p233_l06 _).mpr (fun degree simplex =>
    stdSimplex.continuous_map (SSet.stdSimplex.asOrderHom simplex))

private lemma projectionOnWall (rule : FaceRule complex allowed) (point : Glued (complex : SSet)) :
    ∃ vertex ∈ allowed, barycentricProjection n (mapGlued complex.ι point) vertex = 0 := by
  induction point using Quot.ind with
  | _ piece =>
    obtain ⟨⟨⟨degree⟩, simplex⟩, weights⟩ := piece
    obtain ⟨vertex, permission, absent⟩ := (rule simplex.val).mp simplex.property
    refine ⟨vertex, permission, ?_⟩
    change stdSimplex.map simplex.val weights vertex = 0
    rw [weightAt]
    exact Finset.sum_eq_zero (fun source member =>
      (absent ⟨source, (Finset.mem_filter.mp member).2⟩).elim)

def projectWalls (rule : FaceRule complex allowed) : C(Glued (complex : SSet), Walls allowed) where
  toFun point := ⟨barycentricProjection n (mapGlued complex.ι point), projectionOnWall rule point⟩
  continuous_toFun := ((barycentricProjection n).continuous.comp
    (mapGlued complex.ι).continuous).subtype_mk _

private def supportCell (rule : FaceRule complex allowed) (point : Walls allowed)
    (support : Fin (m + 1) ↪o Fin (n + 1))
    (covers : ∀ vertex, vertex ∈ Set.range support ↔ point.val vertex ≠ 0) :
    complex.obj (op ⦋m⦌) :=
  ⟨SSet.stdSimplex.objMk support.toOrderHom, (rule _).mpr (by
    obtain ⟨vertex, permission, zero⟩ := point.property
    exact ⟨vertex, permission, fun member => (covers vertex).mp member zero⟩)⟩

-- First discard zero weights in the source. The resulting simplex factors
-- through the ordered support of its projected point, even on shared faces.
private theorem normalizeFace (rule : FaceRule complex allowed) (point : Walls allowed)
    (support : Fin (m + 1) ↪o Fin (n + 1))
    (covers : ∀ vertex, vertex ∈ Set.range support ↔ point.val vertex ≠ 0)
    (original : Glued (complex : SSet)) (projects : projectWalls rule original = point) :
    original = chart (X := (complex : SSet)) (supportCell rule point support covers)
      (stdSimplex.map (Function.invFun support) point.val) := by
  induction original using Quot.ind with
  | _ piece =>
    obtain ⟨⟨⟨degree⟩, simplex⟩, weights⟩ := piece
    have coordinates : stdSimplex.map simplex.val weights = point.val :=
      congrArg Subtype.val projects
    obtain ⟨size, active, nonzero⟩ := supportExists weights
    let select : ⦋size⦌ ⟶ ⦋degree⦌ := SimplexCategory.Hom.mk active.toOrderHom
    let reduced := stdSimplex.map (Function.invFun active) weights
    have restored : stdSimplex.map select.toOrderHom reduced = weights :=
      restoreSupport weights active nonzero
    have contained (index : Fin (size + 1)) : simplex.val (active index) ∈ Set.range support := by
      apply (covers _).mpr
      rw [← coordinates, weightAt]
      have positive := lt_of_le_of_ne (stdSimplex.zero_le weights (active index))
        ((nonzero _).mp ⟨index, rfl⟩).symm
      exact (lt_of_lt_of_le positive (Finset.single_le_sum (f := weights.val)
        (s := Finset.univ.filter fun source => simplex.val source = simplex.val (active index))
        (fun vertex _ => stdSimplex.zero_le weights vertex)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))).ne'
    let liftIndex := fun index => Function.invFun support (simplex.val (active index))
    have lifted (index) : support (liftIndex index) = simplex.val (active index) :=
      Function.invFun_eq (contained index)
    let liftArrow : ⦋size⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨liftIndex, by
      intro first last ordered
      apply support.le_iff_le.mp
      rw [lifted, lifted]
      exact SSet.stdSimplex.monotone_apply simplex.val (active.monotone ordered)⟩
    let cell := supportCell rule point support covers
    have sameCell : (complex : SSet).map select.op simplex =
        (complex : SSet).map liftArrow.op cell := by
      apply Subtype.ext
      apply SSet.stdSimplex.ext
      exact fun index => (lifted index).symm
    have sameWeights : stdSimplex.map liftArrow.toOrderHom reduced =
        stdSimplex.map (Function.invFun support) point.val := by
      conv_rhs => rw [← coordinates, ← restored, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
      rfl
    change chart (X := (complex : SSet)) simplex weights = _
    rw [← restored, ← chart_reindex select simplex, sameCell, chart_reindex, sameWeights]

def realizedWalls (rule : FaceRule complex allowed) :
    Glued (complex : SSet) ≃ₜ Walls allowed := by
  have bijective : Function.Bijective (projectWalls rule) := by
    constructor
    · intro first second same
      obtain ⟨degree, support, covers⟩ := supportExists (projectWalls rule second).val
      exact (normalizeFace rule _ support covers first same).trans
        (normalizeFace rule _ support covers second rfl).symm
    · intro point
      obtain ⟨degree, support, covers⟩ := supportExists point.val
      exact ⟨chart (X := (complex : SSet)) (supportCell rule point support covers)
        (stdSimplex.map (Function.invFun support) point.val),
        Subtype.ext (restoreSupport point.val support covers)⟩
  letI := compactGlued (complex : SSet)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective)
    (projectWalls rule).continuous

theorem exercise_11_2_174_boundary {degree : ℕ} (simplex : (Δ[n] _⦋degree⦌ : Type u)) :
    simplex ∈ ∂Δ[n].obj _ ↔ ¬ Function.Surjective simplex := Iff.rfl
abbrev BoundaryByOmission := @exercise_11_2_174_boundary

def exercise_11_2_174 (n : ℕ) :
    ↥(SSet.toTop.obj (∂Δ[n] : SSet.{u})) ≃ₜ Walls (Set.univ : Set (Fin (n + 1))) :=
  (gluedHomeomorph _).symm.trans (realizedWalls (complex := ∂Δ[n]) (by
    intro degree simplex
    simp only [SSet.mem_boundary_iff_notMem_range, Set.mem_univ, true_and]))
abbrev RealizedBoundary := exercise_11_2_174

def p236_l20 {n : ℕ} (excluded : Fin (n + 1)) :
    Glued (Λ[n, excluded] : SSet.{u}) ≃ₜ Walls ({excluded}ᶜ : Set (Fin (n + 1))) :=
  realizedWalls (complex := Λ[n, excluded]) (by
    intro degree simplex
    rw [SSet.mem_horn_iff_notMem_range]
    exact ⟨fun ⟨vertex, other, absent⟩ => ⟨vertex, other, absent⟩,
      fun ⟨vertex, other, absent⟩ => ⟨vertex, other, absent⟩⟩)
abbrev RealizedHorn := @p236_l20

end Laures.ABasicCourseInTopology.Chapter11
