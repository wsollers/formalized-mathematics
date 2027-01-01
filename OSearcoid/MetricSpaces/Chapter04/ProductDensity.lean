import OSearcoid.MetricSpaces.Chapter04.Products
import OSearcoid.MetricSpaces.Chapter02.ProductQuestions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02 Chapter03

section General
variable {ι : Type*} [Fintype ι] [indices : Nonempty ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {space : MetricSpace (∀ i, X i)}

def denseFor {T : Type*} (space : MetricSpace T) (S : Set T) : Prop :=
  letI := space
  Dense S

private theorem denseForCriterion {T : Type*} (space : MetricSpace T) (S : Set T) :
    denseFor space S ↔ ∀ U ∈ MetricTopology space, U.Nonempty → (U ∩ S).Nonempty := by
  letI := space
  exact dense_iff_inter_open

theorem productDensity (product : definition_4_5_2_metric (X := X) space)
    (S : Set (∀ i, X i)) : denseFor space S ↔ Dense S := by
  unfold definition_4_5_2_metric at product
  rw [denseForCriterion, product, dense_iff_inter_open]
  simp only [boxTopology]

theorem p299_l03 (product : definition_4_5_2_metric (X := X) space)
    {V : Set (∀ i, X i)} (opened : V ∈ MetricTopology space) (inhabited : V.Nonempty)
    {D : ∀ i, Set (X i)} (dense : ∀ i, Dense (D i)) :
    ∃ U : ∀ i, Set (X i), (∀ i, IsOpen (U i) ∧ (U i ∩ D i).Nonempty) ∧
      univ.pi U ⊆ V ∧ (univ.pi (fun i => U i ∩ D i)).Nonempty ∧
      univ.pi (fun i => U i ∩ D i) ⊆ V ∩ univ.pi D := by
  obtain ⟨x, inside⟩ := inhabited
  unfold definition_4_5_2_metric at product
  rw [product, boxTopology] at opened
  obtain ⟨U, localBox, subset⟩ := isOpen_pi_iff'.mp opened x inside
  have hits (i : ι) : ∃ y, y ∈ U i ∩ D i :=
    (dense i).inter_open_nonempty (U i) (localBox i).1 ⟨_, (localBox i).2⟩
  choose y member using hits
  exact ⟨U, fun i => ⟨(localBox i).1, ⟨y i, member i⟩⟩, subset, ⟨y, fun i _ => member i⟩,
    fun _ belongs => ⟨subset fun i _ => (belongs i trivial).1, fun i _ => (belongs i trivial).2⟩⟩
abbrev OpenProductTestContainsABoxMeetingAllDenseFactors := @p299_l03

variable [factors : ∀ i, Nonempty (X i)]
include factors

private theorem evaluationOnto (i : ι) : Function.Surjective (fun x : ∀ j, X j => x i) := by
  classical
  intro target
  let base := fun j => (factors j).some
  exact ⟨Function.update base i target, Function.update_self i target base⟩

theorem p299_l11 (product : definition_4_5_2_metric (X := X) space)
    {D : ∀ i, Set (X i)} (j : ι) (missing : ¬ Dense (D j)) :
    ∃ U : Set (X j), IsOpen U ∧ U.Nonempty ∧ Disjoint U (D j) ∧
      let cylinder := (fun x : ∀ i, X i => x j) ⁻¹' U
      cylinder ∈ MetricTopology space ∧ cylinder.Nonempty ∧ Disjoint cylinder (univ.pi D) := by
  obtain ⟨U, failure⟩ := not_forall.mp (mt dense_iff_inter_open.mpr missing)
  obtain ⟨opened, failure⟩ := Classical.not_imp.mp failure
  obtain ⟨inhabited, misses⟩ := Classical.not_imp.mp failure
  have apart : Disjoint U (D j) := disjoint_left.mpr fun x left right => misses ⟨x, left, right⟩
  obtain ⟨u, member⟩ := inhabited
  obtain ⟨x, atIndex⟩ := evaluationOnto (X := X) j u
  refine ⟨U, opened, ⟨u, member⟩, apart, ?_, ⟨x, ?_⟩, disjoint_left.mpr ?_⟩
  · unfold definition_4_5_2_metric at product
    rw [product, boxTopology]
    exact opened.preimage (continuous_apply j)
  · change x j = u at atIndex
    change x j ∈ U
    rwa [atIndex]
  exact fun y inside belongs => disjoint_left.mp apart inside (belongs j trivial)
abbrev MissingCoordinateOpenSetLiftsToDisjointCylinder := @p299_l11

include indices in
theorem exercise_4_23 (product : definition_4_5_2_metric (X := X) space)
    (D : ∀ i, Set (X i)) : denseFor space (univ.pi D) ↔ ∀ i, Dense (D i) := by
  rw [denseForCriterion]
  constructor
  · intro meets j
    by_contra failure
    obtain ⟨U, _, _, _, opened, inhabited, apart⟩ := p299_l11 product j failure
    obtain ⟨x, inside, belongs⟩ := meets _ opened inhabited
    exact disjoint_left.mp apart inside belongs
  intro dense V opened inhabited
  obtain ⟨U, _, _, common, subset⟩ := p299_l03 product opened inhabited dense
  exact common.mono subset
abbrev DenseCartesianSetExactlyWhenFactorsDense := @exercise_4_23

include indices in
-- Every factor is nonempty because of Errata OSearcoid-008.
theorem exercise_4_24_projection (product : definition_4_5_2_metric (X := X) space)
    {S : Set (∀ i, X i)} (dense : denseFor space S) (i : ι) : Dense (projection S i) :=
  (evaluationOnto (X := X) i).denseRange.dense_image (continuous_apply i)
    ((productDensity product S).mp dense)
abbrev DenseSetProjectsDenselyInInhabitedProducts := @exercise_4_24_projection

end General

theorem p087_l21_counterexample :
    let X := fun i : Bool => {x : ℝ // i = true}
    let space := (inferInstance : MetricSpace (∀ i, X i))
    definition_4_5_2_metric (X := X) space ∧
      denseFor space (∅ : Set (∀ i, X i)) ∧ ¬ Dense (projection (X := X) ∅ true) := by
  let X := fun i : Bool => {x : ℝ // i = true}
  refine ⟨Set.ext fun W => (boxTopology W).symm, ?_, ?_⟩
  · intro x; cases (x false).property
  intro dense
  have member := dense (⟨0, rfl⟩ : X true)
  simp [projection] at member
abbrev EmptyProductSpaceCanMissAnEntireProjection := p087_l21_counterexample

abbrev RawPlane := Fin 2 → ℝ
def planeMetric := (p034_l04 2).1.toSpace

theorem exercise_4_24_converse :
    let diagonal := {p : RawPlane | p 0 = p 1}
    definition_4_5_2_metric (X := fun _ : Fin 2 => ℝ) planeMetric ∧
    (∀ i, Dense (projection diagonal i)) ∧ ¬ denseFor planeMetric diagonal := by
  intro diagonal
  have product : definition_4_5_2_metric (X := fun _ : Fin 2 => ℝ) planeMetric :=
    theorem_4_5_1 (p034_l04 2)
  refine ⟨product, fun i => ?_, ?_⟩
  · have full : projection diagonal i = univ :=
      eq_univ_of_forall fun x => ⟨fun _ => x, rfl, rfl⟩
    rw [full]; exact dense_univ
  rw [productDensity product diagonal, dense_iff_closure_eq,
    (show IsClosed diagonal from isClosed_eq (continuous_apply 0) (continuous_apply 1)).closure_eq]
  intro all
  have onLine : (![0,1] : RawPlane) ∈ diagonal := all.symm.subset trivial
  exact (zero_ne_one : (0 : ℝ) ≠ 1) onLine
abbrev FullDiagonalProjectionsDoNotForceDensity := exercise_4_24_converse

def signSplit : Set RawPlane :=
  {p | (0 < p 0 ∧ p 1 ∈ rationalLine) ∨ (p 0 < 0 ∧ p 1 ∈ rationalLineᶜ)}

theorem p299_l19 : denseFor planeMetric signSplit := by
  apply (productDensity (X := fun _ : Fin 2 => ℝ) (space := planeMetric)
    (theorem_4_5_1 (p034_l04 2)) signSplit).mpr
  rw [dense_iff_inter_open]
  rintro V opened ⟨p, inside⟩
  obtain ⟨U, box, subset⟩ := isOpen_pi_iff'.mp opened p inside
  have nonzero : Dense ({0}ᶜ : Set ℝ) := (exercise_4_2 _).mp (interior_singleton (0 : ℝ))
  obtain ⟨x, left, different⟩ := nonzero.inter_open_nonempty (U 0) (box 0).1 ⟨_, (box 0).2⟩
  have within (y : ℝ) (right : y ∈ U 1) : (![x,y] : RawPlane) ∈ V := by
    apply subset
    intro i _
    fin_cases i
    · exact left
    exact right
  rcases lt_or_gt_of_ne (show x ≠ 0 from different) with negative | positive
  · obtain ⟨y, right, irrational⟩ := (example_4_2_3 ℝ).2.2.inter_open_nonempty
      (U 1) (box 1).1 ⟨_, (box 1).2⟩
    exact ⟨_, within y right, Or.inr ⟨negative, irrational⟩⟩
  obtain ⟨y, right, rational⟩ := (example_4_2_3 ℝ).2.1.inter_open_nonempty
    (U 1) (box 1).1 ⟨_, (box 1).2⟩
  exact ⟨_, within y right, Or.inl ⟨positive, rational⟩⟩
abbrev OppositeArithmeticHalfPlanesHaveDenseUnion := p299_l19

theorem exercise_4_25 :
    definition_4_5_2_metric (X := fun _ : Fin 2 => ℝ) planeMetric ∧
      denseFor planeMetric signSplit ∧
      ¬ ∃ D : Fin 2 → Set ℝ, (∀ i, Dense (D i)) ∧ univ.pi D ⊆ signSplit := by
  refine ⟨theorem_4_5_1 (p034_l04 2), p299_l19, ?_⟩
  rintro ⟨D, dense, subset⟩
  obtain ⟨a, negative, left⟩ := (dense 0).inter_open_nonempty (Iio 0) isOpen_Iio
    ⟨-1, by norm_num⟩
  obtain ⟨b, positive, right⟩ := (dense 0).inter_open_nonempty (Ioi 0) isOpen_Ioi
    ⟨1, mem_Ioi.mpr zero_lt_one⟩
  obtain ⟨y, member⟩ := (dense 1).nonempty
  have row (x : ℝ) (belongs : x ∈ D 0) :
      (0 < x ∧ y ∈ rationalLine) ∨ (x < 0 ∧ y ∉ rationalLine) := by
    have pair : (![x,y] : RawPlane) ∈ univ.pi D := by
      intro i _
      fin_cases i
      · exact belongs
      exact member
    exact subset pair
  exact ((row a left).resolve_left fun h => (show a < 0 from negative).not_gt h.1).2
    ((row b right).resolve_right fun h => (show 0 < b from positive).not_gt h.1).2
abbrev DensePlaneSubsetWithoutDenseCartesianCore := exercise_4_25

end OSearcoid.MetricSpaces.Chapter04
