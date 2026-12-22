import OSearcoid.MetricSpaces.Chapter04.ProductDensity
import OSearcoid.MetricSpaces.Chapter01.Examples
import Mathlib.Topology.Metrizable.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set TopologicalSpace Chapter01 Chapter02 Chapter03

abbrev exercise_4_26_definition (X : Type*) [MetricSpace X] := SeparableSpace X
abbrev HasCountableDenseSubset := @exercise_4_26_definition

def separableFor {T : Type*} (space : MetricSpace T) : Prop :=
  letI := space
  SeparableSpace T

private theorem separableForCriterion {T : Type*} (space : MetricSpace T) :
    separableFor space ↔ ∃ D : Set T, D.Countable ∧ denseFor space D := by
  letI := space
  change SeparableSpace T ↔ ∃ D : Set T, D.Countable ∧ Dense D
  exact ⟨fun h => h.exists_countable_dense, fun witness => ⟨witness⟩⟩

section Tuples
variable {n : ℕ} [NeZero n] {space : MetricSpace (Fin n → ℝ)}

theorem exercise_4_26_dense (product : definition_4_5_2_metric (X := fun _ : Fin n => ℝ) space) :
    denseFor space (rationalTuples n) :=
  (exercise_4_23 product _).mpr fun _ => (example_4_2_3 ℝ).2.1
abbrev RationalTuplesDenseForEveryProductMetric := @exercise_4_26_dense

theorem p299_l21 (n : ℕ) : (rationalTuples n).Countable :=
  countable_univ_pi fun _ => example_4_2_5_size.2.1
abbrev RationalCoordinateTuplesCountable := p299_l21

theorem exercise_4_26_separable (product : definition_4_5_2_metric (X := fun _ : Fin n => ℝ) space) :
    separableFor space :=
  (separableForCriterion _).mpr ⟨_, p299_l21 n, exercise_4_26_dense product⟩
abbrev RealTuplesSeparableForEveryProductMetric := @exercise_4_26_separable
end Tuples

variable {X : Type*} [MetricSpace X] {C : Set (Set X)}

theorem p299_l23 (countable : C.Countable) (D : C → Set X)
    (within : ∀ A, D A ⊆ A.val) (small : ∀ A, (D A).Countable)
    (dense : ∀ A, A.val ⊆ closure (D A)) :
    (⋃ A, D A) ⊆ ⋃₀ C ∧ (⋃ A, D A).Countable ∧ (⋃₀ C) ⊆ closure (⋃ A, D A) := by
  letI : Countable C := countable.to_subtype
  rw [sUnion_eq_iUnion]
  exact ⟨iUnion_mono within, countable_iUnion small,
    iUnion_subset fun A => (dense A).trans (closure_mono (subset_iUnion D A))⟩
abbrev CountableUnionOfRelativeDenseChoices := @p299_l23

theorem exercise_4_27 (countable : C.Countable) (separable : ∀ A ∈ C, SeparableSpace A) :
    SeparableSpace (⋃₀ C : Set X) := by
  have choices (A : C) : ∃ D : Set X, D ⊆ A.val ∧ D.Countable ∧ A.val ⊆ closure D := by
    letI := separable A.val A.property
    exact (IsSeparable.of_subtype A.val).exists_countable_dense_subset
  choose D within small dense using choices
  obtain ⟨_, size, covers⟩ := p299_l23 countable D within small dense
  exact (show IsSeparable (⋃₀ C) from ⟨_, size, covers⟩).separableSpace
abbrev CountableUnionOfSeparableMetricSubspaces := @exercise_4_27

abbrev BoundedSequences := ℕ → Icc (-1 : ℝ) 1
def entry (a : BoundedSequences) (n : ℕ) := (a n).val

private theorem gapsBounded (a b : BoundedSequences) :
    BddAbove (range fun i => |entry a i - entry b i|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨i, rfl⟩
  unfold entry
  rw [abs_le]
  constructor <;> linarith [(a i).property.1, (a i).property.2, (b i).property.1, (b i).property.2]

theorem exercise_4_28_metric : IsMetric (uniformGap entry) :=
  uniformMetric entry (fun _ _ equal => funext fun i => Subtype.ext (congrFun equal i)) gapsBounded
abbrev SupremumMetricOnSignedUnitSequences := exercise_4_28_metric

theorem exercise_4_28 : ¬ separableFor exercise_4_28_metric.toSpace := by
  classical
  intro separable
  obtain ⟨D, countable, dense⟩ := (separableForCriterion _).mp separable
  letI : Countable D := countable.to_subtype
  obtain ⟨index, distinct⟩ := exists_injective_nat D
  let code (A : Set ℕ) : BoundedSequences :=
    fun i => if i ∈ A then ⟨1, by norm_num, le_rfl⟩ else ⟨-1, le_rfl, by norm_num⟩
  have approximates (A : Set ℕ) : ∃ y : D, uniformGap entry (code A) y.val < 1 := by
    obtain ⟨y, member, close⟩ := @Dense.exists_dist_lt BoundedSequences
      exercise_4_28_metric.toSpace.toPseudoMetricSpace D dense (code A) 1 zero_lt_one
    exact ⟨⟨y, member⟩, close⟩
  choose near bound using approximates
  have decode (A : Set ℕ) (i : ℕ) : i ∈ A ↔ 0 < entry (near A).val i := by
    have close := (le_ciSup (gapsBounded (code A) (near A).val) i).trans_lt (bound A)
    rw [abs_lt] at close
    by_cases inside : i ∈ A
    · have plus : entry (code A) i = 1 := by simp [entry, code, inside]
      exact iff_of_true inside (by linarith [close.2])
    have minus : entry (code A) i = -1 := by simp [entry, code, inside]
    exact iff_of_false inside (by linarith [close.1])
  have injective : Function.Injective near := by
    intro A B equal
    ext i
    rw [decode A, decode B, equal]
  exact Function.cantor_injective (index ∘ near) (distinct.comp injective)
abbrev UniformMetricOnSignedUnitSequencesNotSeparable := exercise_4_28

theorem exercise_4_29 {ι : Type*} [Fintype ι] [Nonempty ι] {Y : ι → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, Nonempty (Y i)] {space : MetricSpace (∀ i, Y i)}
    (product : definition_4_5_2_metric (X := Y) space) :
    separableFor space ↔ ∀ i, SeparableSpace (Y i) := by
  rw [separableForCriterion]
  constructor
  · rintro ⟨D, small, dense⟩ i
    exact ⟨⟨projection D i, small.image _, exercise_4_24_projection product dense i⟩⟩
  intro coordinate
  have witnesses (i : ι) : ∃ D : Set (Y i), D.Countable ∧ Dense D :=
    (coordinate i).exists_countable_dense
  choose D small dense using witnesses
  exact ⟨univ.pi D, countable_univ_pi small, (exercise_4_23 product D).mpr dense⟩
abbrev FiniteProductSeparableExactlyWhenFactorsAre := @exercise_4_29

theorem exercise_4_30 [SeparableSpace X] (S : Set X) : SeparableSpace S :=
  (IsSeparable.of_separableSpace S).separableSpace
abbrev MetricSubspacesInheritSeparability := @exercise_4_30

end OSearcoid.MetricSpaces.Chapter04
