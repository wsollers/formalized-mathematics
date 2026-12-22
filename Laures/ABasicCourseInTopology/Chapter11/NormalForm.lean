import Laures.ABasicCourseInTopology.Chapter11.Ordinals

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter11
open CategoryTheory Limits SimplexCategory Simplicial

-- Lists start at the outermost coface and the innermost codegeneracy.
inductive Insertions : {m n : ℕ} → (⦋m⦌ ⟶ ⦋n⦌) → List ℕ → Prop
  | empty (m : ℕ) : Insertions (𝟙 ⦋m⦌) []
  | skip {m n : ℕ} {arrow : ⦋m⦌ ⟶ ⦋n⦌} {tail : List ℕ}
      (vertex : Fin (n + 2)) (rest : Insertions arrow tail)
      (ordered : ∀ smaller ∈ tail, smaller < vertex.val) :
      Insertions (arrow ≫ δ vertex) (vertex.val :: tail)

inductive Identifications : {m n : ℕ} → (⦋m⦌ ⟶ ⦋n⦌) → List ℕ → Prop
  | empty (m : ℕ) : Identifications (𝟙 ⦋m⦌) []
  | fold {m n : ℕ} {arrow : ⦋m⦌ ⟶ ⦋n⦌} {tail : List ℕ}
      (edge : Fin (m + 1)) (rest : Identifications arrow tail)
      (ordered : ∀ smaller ∈ tail, smaller < edge.val) :
      Identifications (σ edge ≫ arrow) (edge.val :: tail)

variable {m n : ℕ} {arrow : ⦋m⦌ ⟶ ⦋n⦌} {positions : List ℕ}

def Omits (arrow : ⦋m⦌ ⟶ ⦋n⦌) (vertex : Fin (n + 1)) : Prop :=
  ∀ point, arrow.toOrderHom point ≠ vertex

def Merges (arrow : ⦋m⦌ ⟶ ⦋n⦌) (edge : Fin m) : Prop :=
  arrow.toOrderHom edge.castSucc = arrow.toOrderHom edge.succ

private lemma omit_after_skip (vertex : Fin (n + 2)) (point : Fin (n + 1)) :
    Omits (arrow ≫ δ vertex) (vertex.succAbove point) ↔ Omits arrow point := by
  change (∀ source, vertex.succAbove (arrow.toOrderHom source) ≠ vertex.succAbove point) ↔ _
  simp [Omits, Fin.succAbove_right_inj]

private lemma merge_before_fold (edge : Fin (m + 1)) (point : Fin m) :
    Merges (σ edge ≫ arrow) (edge.succAbove point) ↔ Merges arrow point := by
  change arrow.toOrderHom (edge.predAbove (edge.succAbove point).castSucc) =
    arrow.toOrderHom (edge.predAbove (edge.succAbove point).succ) ↔ _
  rcases lt_or_ge point.castSucc edge with before | after
  · rw [Fin.succAbove_of_castSucc_lt _ _ before, Fin.predAbove_castSucc_of_le _ _ before.le,
      Fin.predAbove_succ_of_lt _ _ before]
    rfl
  · have later : edge < point.succ := after.trans_lt Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_le_castSucc _ _ after,
      Fin.predAbove_castSucc_of_lt _ _ later, Fin.predAbove_succ_of_le _ _ later.le]
    rfl

private lemma positions_after_insertion {length : ℕ} (pivot : Fin (length + 1))
    (tail : List ℕ) (ordered : ∀ smaller ∈ tail, smaller < pivot.val)
    (previous : Fin length → Prop) (current : Fin (length + 1) → Prop)
    (pivot_mem : current pivot)
    (transport : ∀ point, current (pivot.succAbove point) ↔ previous point)
    (indexing : ∀ position, position ∈ tail ↔ ∃ point, point.val = position ∧ previous point)
    (position : ℕ) :
    position ∈ pivot.val :: tail ↔ ∃ point, point.val = position ∧ current point := by
  rw [List.mem_cons]
  constructor
  · rintro (rfl | member)
    · exact ⟨pivot, rfl, pivot_mem⟩
    · obtain ⟨point, rfl, belongs⟩ := (indexing position).mp member
      refine ⟨pivot.succAbove point, ?_, (transport point).mpr belongs⟩
      rw [Fin.succAbove_of_castSucc_lt _ _ (ordered _ member)]; rfl
  · rintro ⟨point, rfl, belongs⟩
    by_cases equal : point = pivot
    · exact Or.inl (congrArg Fin.val equal)
    obtain ⟨original, rfl⟩ := Fin.exists_succAbove_eq equal
    have member := (indexing original.val).mpr ⟨original, rfl, (transport original).mp belongs⟩
    rw [Fin.succAbove_of_castSucc_lt _ _ (ordered _ member)]
    exact Or.inr member

theorem Insertions.indices (word : Insertions arrow positions) :
    positions.Pairwise (· > ·) ∧
    ∀ position, position ∈ positions ↔ ∃ vertex, vertex.val = position ∧ Omits arrow vertex := by
  induction word with
  | empty =>
    refine ⟨.nil, fun position => ⟨by simp, ?_⟩⟩
    rintro ⟨vertex, _, omitted⟩; exact (omitted vertex rfl).elim
  | @skip m n arrow tail vertex rest ordered inductionStep =>
    exact ⟨.cons ordered inductionStep.1, positions_after_insertion vertex tail ordered
      (Omits arrow) (Omits (arrow ≫ δ vertex))
      (fun _ => Fin.succAbove_ne _ _) (omit_after_skip vertex) inductionStep.2⟩

theorem Identifications.indices (word : Identifications arrow positions) :
    positions.Pairwise (· > ·) ∧
    ∀ position, position ∈ positions ↔ ∃ edge, edge.val = position ∧ Merges arrow edge := by
  induction word with
  | empty =>
    refine ⟨.nil, fun position => ⟨by simp, ?_⟩⟩
    rintro ⟨edge, _, merged⟩
    exact ((show edge.castSucc < edge.succ from Fin.castSucc_lt_succ).ne merged).elim
  | @fold m n arrow tail edge rest ordered inductionStep =>
    refine ⟨.cons ordered inductionStep.1, positions_after_insertion edge tail ordered
      (Merges arrow) (Merges (σ edge ≫ arrow))
      ?_ (merge_before_fold edge) inductionStep.2⟩
    simp [Merges, SimplexCategory.σ, SimplexCategory.comp_toOrderHom]

private lemma largestPosition {length : ℕ} (property : Fin length → Prop)
    (witness : ∃ point, property point) :
    ∃ point, property point ∧ ∀ other, property other → other ≤ point := by
  classical
  let candidates := Finset.univ.filter property
  have present : candidates.Nonempty := by simpa [candidates, Finset.Nonempty] using witness
  exact ⟨candidates.max' present, (Finset.mem_filter.mp (Finset.max'_mem _ _)).2,
    fun other proof => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, proof⟩)⟩

private lemma Insertions.exists (arrow : ⦋m⦌ ⟶ ⦋n⦌) [Mono arrow] :
    ∃ indices, Insertions arrow indices := by
  classical
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero (len_le_of_mono arrow)
    rw [eq_id_of_mono arrow]; exact ⟨_, .empty _⟩
  | succ n inductionStep =>
    by_cases onto : Function.Surjective arrow.toOrderHom
    · haveI := epi_iff_surjective.mpr onto
      obtain rfl : m = n + 1 := le_antisymm (len_le_of_mono arrow) (len_le_of_epi arrow)
      rw [eq_id_of_mono arrow]; exact ⟨_, .empty _⟩
    obtain ⟨vertex, omitted, largest⟩ := largestPosition (Omits arrow) (by
      simpa [Function.Surjective, Omits] using onto)
    obtain ⟨shorter, factor⟩ := eq_comp_δ_of_not_surjective' arrow vertex omitted
    haveI : Mono shorter := mono_of_mono_fac factor.symm
    obtain ⟨tail, word⟩ := inductionStep shorter
    rw [factor]
    refine ⟨_, .skip vertex word ?_⟩
    intro position member
    obtain ⟨point, rfl, skipped⟩ := (word.indices.2 _).mp member
    have bound := largest (vertex.succAbove point) (by
      rw [factor]; exact (omit_after_skip vertex point).mpr skipped)
    exact (Fin.succAbove_lt_iff_castSucc_lt _ _).mp
      (lt_of_le_of_ne bound (Fin.succAbove_ne _ _))

private lemma Identifications.exists (arrow : ⦋m⦌ ⟶ ⦋n⦌) [Epi arrow] :
    ∃ indices, Identifications arrow indices := by
  classical
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero (len_le_of_epi arrow)
    rw [eq_id_of_epi arrow]; exact ⟨_, .empty _⟩
  | succ m inductionStep =>
    by_cases injective : Function.Injective arrow.toOrderHom
    · haveI := mono_iff_injective.mpr injective
      obtain rfl : n = m + 1 := le_antisymm (len_le_of_epi arrow) (len_le_of_mono arrow)
      rw [eq_id_of_epi arrow]; exact ⟨_, .empty _⟩
    obtain ⟨edge, merged, largest⟩ := largestPosition (Merges arrow) (by
      obtain ⟨edge, shorter, factor⟩ := eq_σ_comp_of_not_injective arrow injective
      exact ⟨edge, by rw [factor]; simp [Merges, SimplexCategory.σ, comp_toOrderHom]⟩)
    obtain ⟨shorter, factor⟩ := eq_σ_comp_of_not_injective' arrow edge merged
    haveI : Epi shorter := epi_of_epi_fac factor.symm
    obtain ⟨tail, word⟩ := inductionStep shorter
    rw [factor]
    refine ⟨_, .fold edge word ?_⟩
    intro position member
    obtain ⟨point, rfl, collapsed⟩ := (word.indices.2 _).mp member
    have bound := largest (edge.succAbove point) (by
      rw [factor]; exact (merge_before_fold edge point).mpr collapsed)
    exact (Fin.succAbove_lt_iff_castSucc_lt _ _).mp
      (lt_of_le_of_ne bound (Fin.succAbove_ne _ _))

theorem p225_l46 (arrow : ⦋m⦌ ⟶ ⦋n⦌) :
    Function.Surjective (factorThruImage arrow).toOrderHom ∧
    Function.Injective (image.ι arrow).toOrderHom ∧
    factorThruImage arrow ≫ image.ι arrow = arrow :=
  ⟨epi_iff_surjective.mp inferInstance, mono_iff_injective.mp inferInstance, image.fac arrow⟩
abbrev OrdinalImageFactorization := @p225_l46

theorem theorem_11_1_3 (arrow : ⦋m⦌ ⟶ ⦋n⦌) :
    ∃! words : List ℕ × List ℕ,
      Insertions (image.ι arrow) words.1 ∧ Identifications (factorThruImage arrow) words.2 := by
  obtain ⟨faces, inserted⟩ := Insertions.exists (m := (image arrow).len) (image.ι arrow)
  obtain ⟨folds, merged⟩ := Identifications.exists (n := (image arrow).len) (factorThruImage arrow)
  refine ⟨(faces, folds), ⟨inserted, merged⟩, fun words other => Prod.ext ?_ ?_⟩
  · exact other.1.indices.1.eq_of_mem_iff inserted.indices.1 (fun index =>
      (other.1.indices.2 index).trans (inserted.indices.2 index).symm)
  · exact other.2.indices.1.eq_of_mem_iff merged.indices.1 (fun index =>
      (other.2.indices.2 index).trans (merged.indices.2 index).symm)
abbrev UniqueOrderedPresentation := @theorem_11_1_3

end Laures.ABasicCourseInTopology.Chapter11
