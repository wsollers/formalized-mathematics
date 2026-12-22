import Laures.ABasicCourseInTopology.Chapter11.Cuts
import Laures.ABasicCourseInTopology.Chapter11.Cells

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet.prodStdSimplex
universe u
variable {k m n : ℕ}

private lemma cutPositive (weights : GeometricSimplex k) (positive : ∀ index, 0 < weights index)
    (index : Fin (k + 1)) : 0 < cumulative weights index :=
  (positive index).trans_le (Finset.single_le_sum (f := weights.val)
    (s := Finset.univ.filter fun position => position ≤ index)
    (fun vertex _ => stdSimplex.zero_le weights vertex)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))

private lemma cutBound (weights : GeometricSimplex k) (index : Fin (k + 1)) :
    cumulative weights index ≤ 1 :=
  (cumulativeMono weights (Fin.le_last _)).trans_eq (cumulativeLast weights)

def cutProjection (weights : GeometricSimplex k) (target : GeometricSimplex n) :
    Fin (k + 1) →o Fin (n + 1) where
  toFun index := selector target _ (cutBound weights index)
  monotone' := by
    intro first last ordered
    apply (select_le _ _ _).mpr
    exact (cumulativeMono weights ordered).trans ((select_le _ _ _).mp le_rfl)

lemma cutProjection_recovers (weights : GeometricSimplex k) (positive : ∀ index, 0 < weights index)
    (target : GeometricSimplex n) (refines : cuts target ⊆ cuts weights) :
    stdSimplex.map (cutProjection weights target) weights = target := by
  apply cumulativeExt
  intro index
  rw [cumulativeImage]
  by_cases zero : cumulative target index = 0
  · rw [zero]
    apply Finset.sum_eq_zero
    intro position member
    have below := (select_le target (cutBound weights position) index).mp
      (Finset.mem_filter.mp member).2
    exact ((cutPositive weights positive position).not_ge (below.trans_eq zero)).elim
  have belongs : cumulative target index ∈ cuts target := Finset.mem_erase.mpr
    ⟨zero, Finset.mem_image.mpr ⟨_, Finset.mem_univ index, rfl⟩⟩
  obtain ⟨endIndex, _, same⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (refines belongs)).2
  rw [← same]
  change _ = ∑ position with position ≤ endIndex, weights position
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext position
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show cutProjection weights target position = selector target _ (cutBound weights position)
      from rfl, select_le, ← same]
  have strictly : StrictMono (cumulative weights) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro step; rw [cumulativeSucc]; exact lt_add_of_pos_right _ (positive _)
  exact strictly.le_iff_le

def gridProjection (m n : ℕ) : C(Glued (Grid.{u} m n), GeometricSimplex m × GeometricSimplex n) :=
  ((barycentricProjection m).comp (mapGlued (fst _ _))).prodMk
    ((barycentricProjection n).comp (mapGlued (snd _ _)))

def refinedSimplex (weights : GeometricSimplex k)
    (first : GeometricSimplex m) (second : GeometricSimplex n) : Grid.{u} m n _⦋k⦌ :=
  objEquiv.symm ((cutProjection weights first).prod (cutProjection weights second))

private lemma normalizeGrid (point : Glued (Grid.{u} m n)) (weights : GeometricSimplex k)
    (positive : ∀ index, 0 < weights index)
    (refines : cuts (gridProjection m n point).1 ∪ cuts (gridProjection m n point).2 ⊆
      cuts weights) :
    chart (X := Grid m n) (refinedSimplex weights (gridProjection m n point).1
      (gridProjection m n point).2) weights = point := by
  obtain ⟨⟨cell,original⟩, rfl⟩ := (QuotientOfNondegenerateCells (Grid m n)).surjective point
  let chain : (Grid m n).nonDegenerate cell.dim := ⟨cell.simplex, cell.nonDegenerate⟩
  let first := SSet.stdSimplex.asOrderHom chain.val.1
  let second := SSet.stdSimplex.asOrderHom chain.val.2
  let restriction : ⦋k⦌ ⟶ ⦋cell.dim⦌ := SimplexCategory.Hom.mk (cutProjection weights original)
  have recovered : stdSimplex.map restriction.toOrderHom weights = original :=
    cutProjection_recovers weights positive original (by
      rw [← JointBreakpoints chain original]; exact refines)
  have equality : refinedSimplex weights (stdSimplex.map first original)
      (stdSimplex.map second original) = (Grid m n).map restriction.op chain.val := by
    apply objEquiv.injective
    rw [refinedSimplex, Equiv.apply_symm_apply, ← objEquiv_naturality]
    apply OrderHom.ext
    funext index
    exact Prod.ext (selectorImage first original (cutPositive weights positive index)
      (cutBound weights index)) (selectorImage second original (cutPositive weights positive index)
      (cutBound weights index))
  change chart (X := Grid m n) (refinedSimplex weights (stdSimplex.map first original)
    (stdSimplex.map second original)) weights = chart chain.val original
  rw [equality, chart_reindex, recovered]

theorem p234_l22 (m n : ℕ) : Function.Bijective (gridProjection.{u} m n) := by
  constructor
  · intro first second equal
    obtain ⟨k, weights, cutsEq, positive⟩ :=
      SortedCutDifferences (gridProjection m n second).1 (gridProjection m n second).2
    have left := normalizeGrid first weights positive (by rw [equal, cutsEq])
    rw [equal] at left
    exact left.symm.trans (normalizeGrid second weights positive (by rw [cutsEq]))
  · rintro ⟨first,second⟩
    obtain ⟨k, weights, cutsEq, positive⟩ := SortedCutDifferences first second
    exact ⟨chart (X := Grid m n) (refinedSimplex weights first second) weights,
      Prod.ext (cutProjection_recovers weights positive first (by rw [cutsEq]; exact
        Finset.subset_union_left)) (cutProjection_recovers weights positive second
        (by rw [cutsEq]; exact Finset.subset_union_right))⟩
abbrev GridBijection := p234_l22

theorem p234_l22_cover (first : GeometricSimplex m) (second : GeometricSimplex n) :
    ∃ (chain : Maximal.{u} m n) (weights : GeometricSimplex (m + n)),
      StaircaseProjection chain weights = (first,second) := by
  obtain ⟨point, projected⟩ := (GridBijection.{u} m n).surjective (first,second)
  obtain ⟨⟨cell, original⟩, rfl⟩ :=
    (QuotientOfNondegenerateCells (Grid m n)).surjective point
  let face : (Grid m n).nonDegenerate cell.dim := ⟨cell.simplex, cell.nonDegenerate⟩
  obtain ⟨chain, inclusion, agrees⟩ := ExtendGridChain face
  let restriction : ⦋cell.dim⦌ ⟶ ⦋m + n⦌ := SimplexCategory.Hom.mk inclusion.toOrderHom
  have factor : (Grid m n).map restriction.op chain.val = face.val :=
    objEquiv.injective (DFunLike.ext _ _ agrees)
  refine ⟨chain, stdSimplex.map inclusion original, ?_⟩
  change gridProjection m n (chart chain.val (stdSimplex.map restriction.toOrderHom original)) = _
  rw [← chart_reindex restriction chain.val, factor]
  exact projected
abbrev StaircasesCoverProduct := @p234_l22_cover

theorem p234_l23 (left right : Maximal.{u} m n) (first second : GeometricSimplex (m + n))
    (equal : StaircaseProjection left first = StaircaseProjection right second) :
    ∃ (k : ℕ) (weights : GeometricSimplex k)
      (firstFace secondFace : Fin (k + 1) ↪o Fin (m + n + 1)),
      stdSimplex.map firstFace weights = first ∧ stdSimplex.map secondFace weights = second ∧
      ∀ index, objEquiv left.val (firstFace index) = objEquiv right.val (secondFace index) := by
  have joint (chain : Maximal.{u} m n) (coordinates : GeometricSimplex (m + n)) :
      cuts (StaircaseProjection chain coordinates).1 ∪
        cuts (StaircaseProjection chain coordinates).2 = cuts coordinates :=
    JointBreakpoints chain coordinates
  have same : cuts first = cuts second := by rw [← joint left, equal, joint]
  obtain ⟨k, weights, levels, positive⟩ := SortedCutDifferences first second
  rw [same, Finset.union_idempotent] at levels
  have strict (target : GeometricSimplex (m + n)) (sameCuts : cuts weights = cuts target) :
      StrictMono (cutProjection weights target) := by
    have increasing : StrictMono (cumulative weights) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro step; rw [cumulativeSucc]; exact lt_add_of_pos_right _ (positive _)
    intro earlier later before
    have member : cumulative weights earlier ∈ cuts target := by
      rw [← sameCuts]
      exact Finset.mem_erase.mpr ⟨(cutPositive weights positive earlier).ne',
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨index, _, reaches⟩ := Finset.mem_image.mp (Finset.mem_erase.mp member).2
    apply lt_of_le_of_lt ((select_le target (cutBound weights earlier) index).mpr reaches.ge)
    exact lt_of_not_ge fun below => (increasing before).not_ge
      (((select_le target (cutBound weights later) index).mp below).trans_eq reaches)
  refine ⟨k, weights, OrderEmbedding.ofStrictMono _ (strict first (levels.trans same.symm)),
    OrderEmbedding.ofStrictMono _ (strict second levels),
    cutProjection_recovers weights positive first (by rw [levels, same]),
    cutProjection_recovers weights positive second (by rw [levels]), ?_⟩
  intro index
  have recover (chain : Maximal.{u} m n) (coordinates : GeometricSimplex (m + n)) :
      objEquiv chain.val (cutProjection weights coordinates index) =
        (cutProjection weights (StaircaseProjection chain coordinates).1 index,
          cutProjection weights (StaircaseProjection chain coordinates).2 index) :=
    Prod.ext (selectorImage (SSet.stdSimplex.asOrderHom chain.val.1) coordinates
      (cutPositive weights positive index) (cutBound weights index)).symm
      (selectorImage (SSet.stdSimplex.asOrderHom chain.val.2) coordinates
        (cutPositive weights positive index) (cutBound weights index)).symm
  exact (recover left first).trans (by rw [equal]; exact (recover right second).symm)
abbrev CommonStaircaseFace := @p234_l23

def theorem_11_2_8_simplices (m n : ℕ) :
    Glued (Grid.{u} m n) ≃ₜ GeometricSimplex m × GeometricSimplex n := by
  letI := compactGlued (Grid.{u} m n)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (GridBijection m n))
    (gridProjection m n).continuous
abbrev TriangulateProduct := theorem_11_2_8_simplices

end Laures.ABasicCourseInTopology.Chapter11
