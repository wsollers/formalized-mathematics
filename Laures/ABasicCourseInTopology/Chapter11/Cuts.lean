import Laures.ABasicCourseInTopology.Chapter11.Grid

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Simplicial MonoidalCategory SSet.prodStdSimplex
universe u
variable {m n k : ℕ}

def cumulative (weights : GeometricSimplex n) (index : Fin (n + 1)) :=
  ∑ position with position ≤ index, weights position

lemma cumulativeLast (weights : GeometricSimplex n) : cumulative weights (Fin.last n) = 1 := by
  simp [cumulative, Fin.le_last]

lemma cumulativeMono (weights : GeometricSimplex n) : Monotone (cumulative weights) := by
  intro first last ordered
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ (fun _ _ before => before.trans ordered))
    (fun index _ _ => stdSimplex.zero_le weights index)

private lemma initialSegmentSucc (index : Fin n) :
    (Finset.univ.filter fun position => position ≤ index.succ) =
      insert index.succ (Finset.univ.filter fun position => position ≤ index.castSucc) := by
  ext position
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [le_iff_eq_or_lt, Fin.le_castSucc_iff]

lemma cumulativeSucc (weights : GeometricSimplex n) (index : Fin n) :
    cumulative weights index.succ = cumulative weights index.castSucc + weights index.succ := by
  unfold cumulative
  rw [initialSegmentSucc, Finset.sum_insert (by simp), add_comm]

lemma cumulativeZero (weights : GeometricSimplex n) : cumulative weights 0 = weights 0 := by
  have singleton : (Finset.univ.filter fun position : Fin (n + 1) => position ≤ 0) = {0} := by
    ext position; simp
  rw [cumulative, singleton, Finset.sum_singleton]

theorem cumulativeExt {first second : GeometricSimplex n}
    (same : ∀ index, cumulative first index = cumulative second index) : first = second := by
  apply stdSimplex.ext
  funext index
  cases index using Fin.cases with
  | zero => simpa only [cumulativeZero] using same 0
  | succ index =>
    simpa only [cumulativeSucc, same index.castSucc, add_right_inj] using same index.succ

lemma cumulativeImage (projection : Fin (m + 1) →o Fin (n + 1))
    (weights : GeometricSimplex m) (index : Fin (n + 1)) :
    cumulative (stdSimplex.map projection weights) index =
      ∑ position with projection position ≤ index, weights position := by
  unfold cumulative
  simp_rw [weightAt]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp

lemma cumulativeCut (projection : Fin (m + 1) →o Fin (n + 1))
    (weights : GeometricSimplex m) (index : Fin (n + 1)) :
    cumulative (stdSimplex.map projection weights) index = 0 ∨
    ∃ last, projection last ≤ index ∧
      cumulative (stdSimplex.map projection weights) index = cumulative weights last := by
  rw [cumulativeImage]
  let initial := Finset.univ.filter fun position => projection position ≤ index
  by_cases inhabited : initial.Nonempty
  · let last := initial.max' inhabited
    have below : projection last ≤ index := (Finset.mem_filter.mp (initial.max'_mem _)).2
    refine Or.inr ⟨last, below, ?_⟩
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext position
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun member => initial.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, member⟩),
      fun earlier => (projection.monotone earlier).trans below⟩
  · left
    exact Finset.sum_eq_zero (fun position member => (inhabited ⟨position, member⟩).elim)

def cuts (weights : GeometricSimplex n) : Finset ℝ :=
  (Finset.univ.image (cumulative weights)).erase 0

lemma cutBounds {weights : GeometricSimplex n} {value : ℝ} (member : value ∈ cuts weights) :
    0 < value ∧ value ≤ 1 := by
  obtain ⟨nonzero, belongs⟩ := Finset.mem_erase.mp member
  obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp belongs
  exact ⟨lt_of_le_of_ne (Finset.sum_nonneg (fun vertex _ => stdSimplex.zero_le weights vertex)) nonzero.symm,
    (cumulativeMono weights (Fin.le_last index)).trans_eq (cumulativeLast weights)⟩

lemma oneCut (weights : GeometricSimplex n) : 1 ∈ cuts weights :=
  Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_image.mpr
    ⟨_, Finset.mem_univ _, cumulativeLast weights⟩⟩

lemma cutImage (projection : Fin (m + 1) →o Fin (n + 1)) (weights : GeometricSimplex m) :
    cuts (stdSimplex.map projection weights) ⊆ cuts weights := by
  intro value member
  obtain ⟨nonzero, belongs⟩ := Finset.mem_erase.mp member
  obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp belongs
  obtain zero | ⟨last, _, equal⟩ := cumulativeCut projection weights index
  · exact (nonzero zero).elim
  exact Finset.mem_erase.mpr ⟨nonzero, Finset.mem_image.mpr ⟨_, Finset.mem_univ last, equal.symm⟩⟩

lemma cutAtJump (projection : Fin (k + 1) →o Fin (n + 1)) (weights : GeometricSimplex k)
    (index : Fin (k + 1)) (jump : ∀ later, index < later → projection index < projection later)
    (nonzero : cumulative weights index ≠ 0) :
    cumulative weights index ∈ cuts (stdSimplex.map projection weights) := by
  refine Finset.mem_erase.mpr ⟨nonzero, Finset.mem_image.mpr
    ⟨projection index, Finset.mem_univ _, ?_⟩⟩
  rw [cumulativeImage, cumulative]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext position
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun below => le_of_not_gt fun greater => (jump _ greater).not_ge below,
    fun earlier => projection.monotone earlier⟩

theorem p234_l24 (chain : (Grid.{u} m n).nonDegenerate k) (weights : GeometricSimplex k) :
    cuts (stdSimplex.map (SSet.stdSimplex.asOrderHom chain.val.1) weights) ∪
      cuts (stdSimplex.map (SSet.stdSimplex.asOrderHom chain.val.2) weights) = cuts weights := by
  apply Finset.Subset.antisymm (Finset.union_subset (cutImage _ _) (cutImage _ _))
  intro value member
  obtain ⟨nonzero, belongs⟩ := Finset.mem_erase.mp member
  obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp belongs
  have strict := (StrictGridChains chain.val).mp chain.property
  apply Finset.mem_union.mpr
  by_cases jump : ∀ later, index < later → chain.val.1 index < chain.val.1 later
  · exact Or.inl (cutAtJump _ weights index jump nonzero)
  push Not at jump
  obtain ⟨fixed, after, weak⟩ := jump
  right
  apply cutAtJump _ weights index _ nonzero
  intro later laterThan
  let next := min fixed later
  have increases := strict (show index < next from lt_min after laterThan)
  have left : chain.val.1 next ≤ chain.val.1 index :=
    (SSet.stdSimplex.monotone_apply _ (min_le_left _ _)).trans weak
  have right : chain.val.2 index < chain.val.2 next :=
    lt_of_le_of_ne increases.le.2 (fun equal =>
      increases.ne (Prod.ext (le_antisymm increases.le.1 left) equal))
  exact right.trans_le (SSet.stdSimplex.monotone_apply _ (min_le_right _ _))
abbrev JointBreakpoints := @p234_l24

private lemma recoverAtJump (projection : Fin (k + 1) →o Fin (n + 1))
    (weights : GeometricSimplex k) (index : Fin (k + 1))
    (jump : ∀ later, index < later → projection index < projection later) :
    cumulative (stdSimplex.map projection weights) (projection index) = cumulative weights index := by
  rw [cumulativeImage, cumulative]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext position
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun below => le_of_not_gt fun greater => (jump _ greater).not_ge below,
    fun earlier => projection.monotone earlier⟩

theorem p234_l21 (chain : Maximal.{u} m n) : Function.Injective (StaircaseProjection chain) := by
  intro first second equal
  apply cumulativeExt
  intro index
  let row := SSet.stdSimplex.asOrderHom chain.val.1
  let column := SSet.stdSimplex.asOrderHom chain.val.2
  by_cases jump : ∀ later, index < later → row index < row later
  · have same : stdSimplex.map row first = stdSimplex.map row second := congrArg Prod.fst equal
    rw [← recoverAtJump row first index jump, ← recoverAtJump row second index jump, same]
  push Not at jump
  obtain ⟨fixed, after, weak⟩ := jump
  have otherJump (later) (laterThan : index < later) : column index < column later := by
    let next := min fixed later
    have increases := (StrictGridChains chain.val).mp chain.property
      (show index < next from lt_min after laterThan)
    have left : row next ≤ row index := (row.monotone (min_le_left _ _)).trans weak
    have right : column index < column next :=
      lt_of_le_of_ne increases.le.2 (fun same =>
        increases.ne (Prod.ext (le_antisymm increases.le.1 left) same))
    exact right.trans_le (column.monotone (min_le_right _ _))
  have same : stdSimplex.map column first = stdSimplex.map column second := congrArg Prod.snd equal
  rw [← recoverAtJump column first index otherJump,
    ← recoverAtJump column second index otherJump, same]
abbrev StaircaseInjection := @p234_l21

def selector (weights : GeometricSimplex n) (value : ℝ) (bound : value ≤ 1) : Fin (n + 1) :=
  (Finset.univ.filter fun index => value ≤ cumulative weights index).min'
    ⟨Fin.last _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bound.trans_eq
      (cumulativeLast weights).symm⟩⟩

lemma select_le (weights : GeometricSimplex n) {value : ℝ} (bound : value ≤ 1)
    (index : Fin (n + 1)) :
    selector weights value bound ≤ index ↔ value ≤ cumulative weights index := by
  let indices := Finset.univ.filter fun i => value ≤ cumulative weights i
  have nonempty : indices.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, bound.trans_eq (cumulativeLast weights).symm⟩⟩
  change indices.min' nonempty ≤ index ↔ _
  constructor
  · intro after
    have reached : value ≤ cumulative weights (indices.min' nonempty) :=
      (Finset.mem_filter.mp (indices.min'_mem nonempty)).2
    exact reached.trans (cumulativeMono weights after)
  · intro past
    exact indices.min'_le index (Finset.mem_filter.mpr ⟨Finset.mem_univ _, past⟩)

lemma selectorImage (projection : Fin (m + 1) →o Fin (n + 1)) (weights : GeometricSimplex m)
    {value : ℝ} (positive : 0 < value) (bound : value ≤ 1) :
    selector (stdSimplex.map projection weights) value bound =
      projection (selector weights value bound) := by
  apply le_antisymm
  · rw [select_le, cumulativeImage]
    exact ((select_le weights bound _).mp le_rfl).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (by
        intro index member
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          projection.monotone (Finset.mem_filter.mp member).2⟩)
        (fun index _ _ => stdSimplex.zero_le weights index))
  · let image := stdSimplex.map projection weights
    have reached := (select_le image bound _).mp le_rfl
    obtain zero | ⟨last, below, same⟩ :=
      cumulativeCut projection weights (selector image value bound)
    · exact (positive.not_ge (reached.trans_eq zero)).elim
    exact (projection.monotone ((select_le weights bound last).mpr
      (reached.trans_eq same))).trans below

theorem p234_l28 (first : GeometricSimplex m) (second : GeometricSimplex n) :
    ∃ (k : ℕ) (weights : GeometricSimplex k),
      cuts weights = cuts first ∪ cuts second ∧ ∀ index, 0 < weights index := by
  let levels := cuts first ∪ cuts second
  have one : 1 ∈ levels := Finset.mem_union.mpr (Or.inl (oneCut first))
  have size : 0 < levels.card := Finset.card_pos.mpr ⟨_,one⟩
  let k := levels.card - 1
  let values : Fin (k + 1) ↪o ℝ := levels.orderEmbOfFin (by unfold k; omega)
  have covers : Set.range values = (levels : Set ℝ) := Finset.range_orderEmbOfFin _ _
  have bounded (index) : 0 < values index ∧ values index ≤ 1 := by
    have member : values index ∈ (levels : Set ℝ) := by
      rw [← covers]
      exact Set.mem_range_self index
    exact (Finset.mem_union.mp member).elim cutBounds cutBounds
  have last : values (Fin.last k) = 1 := by
    obtain ⟨index, equal⟩ := (show (1 : ℝ) ∈ Set.range values by rw [covers]; exact one)
    exact le_antisymm (bounded _).2 (equal.symm.trans_le (values.monotone (Fin.le_last _)))
  let differences : Fin (k + 1) → ℝ := Fin.cons (values 0)
    (fun index => values index.succ - values index.castSucc)
  have positive (index) : 0 < differences index := by
    cases index using Fin.cases with
    | zero => exact (bounded _).1
    | succ index => exact sub_pos.mpr (values.strictMono Fin.castSucc_lt_succ)
  have telescope (index : Fin (k + 1)) :
      ∑ position with position ≤ index, differences position = values index := by
    induction index using Fin.induction with
    | zero =>
      rw [show (Finset.univ.filter fun position : Fin (k + 1) => position ≤ 0) = {0} by
        ext; simp, Finset.sum_singleton]; rfl
    | succ index previous =>
      rw [initialSegmentSucc, Finset.sum_insert (by simp), previous]
      exact sub_add_cancel _ _
  let weights : GeometricSimplex k := ⟨differences, fun index => (positive index).le, by
    simpa [Fin.le_last] using (telescope (Fin.last k)).trans last⟩
  refine ⟨k, weights, ?_, positive⟩
  have equal : cumulative weights = ⇑values := funext telescope
  ext value
  rw [cuts, equal, Finset.mem_erase, Finset.mem_image]
  change _ ↔ value ∈ levels
  rw [← Finset.mem_coe, ← covers]
  exact ⟨fun member => ⟨member.2.choose, member.2.choose_spec.2⟩,
    fun ⟨index, same⟩ => ⟨same ▸ (bounded index).1.ne', index, Finset.mem_univ _, same⟩⟩
abbrev SortedCutDifferences := @p234_l28

end Laures.ABasicCourseInTopology.Chapter11
