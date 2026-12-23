import OSearcoid.MetricSpaces.Chapter08.Criteria
import OSearcoid.MetricSpaces.Chapter03.Graphs
import OSearcoid.MetricSpaces.Chapter04.Stretch
import Mathlib.Topology.Homeomorph.Defs

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Set Metric Filter Chapter01 Chapter03 Chapter04
open scoped Topology
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

def fromMetric {D : Type*} (space : MetricSpace D) (f : D → Y) :=
  letI := space
  Continuous f

def intoMetric {D : Type*} (space : MetricSpace D) (f : Y → D) :=
  letI := space
  Continuous f

private theorem transferDomain {D : Type*} {topology : TopologicalSpace D} {space : MetricSpace D}
    (same : MetricTopology space = {U | @IsOpen D topology U}) {f : D → Y}
    (continuous : @Continuous D Y topology inferInstance f) :
    fromMetric space f := by
  apply continuous_def.mpr
  intro V opened
  change f ⁻¹' V ∈ MetricTopology space
  rw [same]
  exact continuous_def.mp continuous V opened

theorem changeDomain {D : Type*} [MetricSpace D] {space : MetricSpace D}
    (same : MetricTopology space = {U | IsOpen U}) {f : D → Y} (continuous : Continuous f) :
    fromMetric space f :=
  transferDomain same continuous

section Pairs
variable {space : MetricSpace (X × Y)}

theorem question_8_3_9 {metric : MetricSpace (X × X)}
    (product : MetricTopology metric = {U | IsOpen U}) :
    fromMetric metric (fun p => dist p.1 p.2) :=
  transferDomain product (continuous_fst.dist continuous_snd)
abbrev DistanceIsContinuousForEveryProductMetric := @question_8_3_9

theorem p150_l38 (x y a b : X) :
    |dist x y - dist a b| ≤ dist x a + dist y b := by
  rw [abs_le]
  constructor <;> linarith [dist_triangle x a y, dist_triangle a b y,
    dist_triangle a x b, dist_triangle x y b, dist_comm x a, dist_comm y b]
abbrev DistanceErrorBoundedByCoordinateErrors := @p150_l38

theorem question_8_3_10 {metric : MetricSpace (ℝ × ℝ)}
    (product : MetricTopology metric = {U | IsOpen U}) :
    fromMetric metric (fun p => p.1 + p.2) ∧ fromMetric metric (fun p => p.1 * p.2) :=
  ⟨transferDomain product (continuous_fst.add continuous_snd),
    transferDomain product (continuous_fst.mul continuous_snd)⟩
abbrev RealSumAndProductContinuousInAnyProductMetric := @question_8_3_10

theorem p151_l04 (x y a b : ℝ) : |x + y - (a + b)| ≤ |x-a| + |y-b| := by
  rw [show x+y-(a+b) = (x-a)+(y-b) by ring]
  exact abs_add_le _ _
abbrev SumErrorEstimate := p151_l04

theorem p151_l06 (x y a b : ℝ) :
    |x*y-a*b| ≤ |x-a| * |b| + |y-b| * |a| + |x-a| * |y-b| := by
  rw [show x*y-a*b = (x-a)*b + (y-b)*a + (x-a)*(y-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])) (abs_mul _ _).le)
abbrev ProductErrorIncludingTheMixedIncrement := p151_l06

theorem exercise_8_12_add {metric : MetricSpace (ℂ × ℂ)}
    (product : MetricTopology metric = {U | IsOpen U}) :
    fromMetric metric (fun p => p.1 + p.2) :=
  transferDomain product (continuous_fst.add continuous_snd)
abbrev ContinuousComplexAdditionForEveryProductMetric := @exercise_8_12_add

theorem exercise_8_12_mul {metric : MetricSpace (ℂ × ℂ)}
    (product : MetricTopology metric = {U | IsOpen U}) :
    fromMetric metric (fun p => p.1 * p.2) :=
  transferDomain product (continuous_fst.mul continuous_snd)
abbrev ContinuousComplexMultiplicationForEveryProductMetric := @exercise_8_12_mul

theorem p302_l40 {x : ℕ → ℂ × ℂ} {z : ℂ × ℂ} (limit : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => (x n).1 + (x n).2) atTop (𝓝 (z.1 + z.2)) ∧
    Tendsto (fun n => (x n).1 * (x n).2) atTop (𝓝 (z.1 * z.2)) :=
  ⟨limit.fst_nhds.add limit.snd_nhds, limit.fst_nhds.mul limit.snd_nhds⟩
abbrev ComplexPairConvergencePassesToSumAndProduct := @p302_l40

theorem p302_l46 {f : X → Y} (continuous : Continuous f) {a : X} {b : Y} {x : ℕ → X}
    (limit : Tendsto (fun n => (x n, f (x n))) atTop (𝓝 (a,b))) : b = f a :=
  tendsto_nhds_unique limit.snd_nhds ((continuous.tendsto a).comp limit.fst_nhds)
abbrev LimitsOfGraphSequencesStayOnTheGraph := @p302_l46

theorem exercise_8_13 (product : MetricTopology space = {U | IsOpen U})
    {f : X → Y} (continuous : Continuous f) :
    letI := space
    IsClosed {p : X × Y | p.2 = f p.1} := by
  exact isClosed_eq continuous_snd (continuous.comp continuous_fst)
abbrev GraphOfAContinuousMapIsClosedInAnyProductMetric := @exercise_8_13

end Pairs

section Families
variable {ι : Type*} {E : ι → Type*} [∀ i, MetricSpace (E i)]

theorem p158_l45 (topology : TopologicalSpace (∀ i, E i))
    (projections : ∀ i, @Continuous _ _ topology _ (fun x : ∀ j, E j => x i))
    (U : Set (∀ i, E i)) (opened : @IsOpen _ Pi.topologicalSpace U) : @IsOpen _ topology U := by
  have comparison : @Continuous (∀ i, E i) (∀ i, E i) topology Pi.topologicalSpace id :=
    continuous_pi_iff.mpr projections
  exact continuous_def.mp comparison U opened
abbrev ArbitraryProductTopologyIsCoarsestForCoordinateContinuity := @p158_l45

variable [Fintype ι] [Nonempty ι] {space : MetricSpace (∀ i, E i)}

theorem canonicalProduct (product : definition_4_5_2_metric space) :
    MetricTopology space = {U | IsOpen U} :=
  Eq.trans product (Set.ext fun U => boxTopology U)

theorem theorem_8_8_1 (product : definition_4_5_2_metric space) (j : ι) :
    fromMetric space (fun x => x j) :=
  transferDomain (canonicalProduct product) (continuous_apply j)
abbrev NaturalProjectionIsContinuous := @theorem_8_8_1

theorem theorem_8_8_2 (product : definition_4_5_2_metric space) (f : Z → ∀ i, E i) :
    intoMetric space f ↔ ∀ i, Continuous (fun z => f z i) := by
  rw [← continuous_pi_iff]
  have test : intoMetric space f ↔ ∀ U ∈ MetricTopology space, IsOpen (f ⁻¹' U) := continuous_def
  rw [test, canonicalProduct product]
  exact continuous_def.symm
abbrev MapsIntoProductsAreContinuousExactlyCoordinatewise := @theorem_8_8_2

theorem p302_l50 (projections : ∀ i, fromMetric space (fun x => x i))
    (U : ∀ i, Set (E i)) (opened : ∀ i, IsOpen (U i)) :
    univ.pi U = ⋂ i, (fun x : ∀ j, E j => x i) ⁻¹' U i ∧ univ.pi U ∈ MetricTopology space := by
  have equality : univ.pi U = ⋂ i, (fun x : ∀ j, E j => x i) ⁻¹' U i := by
    ext; simp [Set.mem_pi]
  refine ⟨equality, ?_⟩
  rw [equality]
  letI := underlyingTopology space
  change IsOpen (⋂ i, (fun x : ∀ j, E j => x i) ⁻¹' U i)
  apply isOpen_iInter_of_finite
  intro i
  have projection : Continuous (fun x : ∀ j, E j => x i) := projections i
  exact (opened i).preimage projection
abbrev FiniteOpenBoxesAreIntersectionsOfCoordinatePreimages := @p302_l50

theorem exercise_8_14 (projections : ∀ i, fromMetric space (fun x => x i)) :
    definition_4_5_2_topology E ⊆ MetricTopology space := by
  rintro _ ⟨family, boxes, rfl⟩
  letI := underlyingTopology space
  change IsOpen (⋃₀ family)
  apply isOpen_sUnion
  intro B member
  obtain ⟨U, opened, rfl⟩ := boxes member
  exact (p302_l50 projections U opened).2
abbrev ContinuousProjectionsForceEveryProductOpenSet := @exercise_8_14

theorem exercise_8_22 (product : definition_4_5_2_metric space) (j : ι) :
    letI := space
    IsOpenMap (fun x : ∀ i, E i => x j) := by
  exact isOpenMap_eval j
abbrev EveryCoordinateProjectionIsOpen := @exercise_8_22

open Classical in
def example_8_8_5 (product : definition_4_5_2_metric space) (j : ι) (a : ∀ i, E i) :
    letI := space
    Slice j a ≃ₜ E j := by
  let insertCoord (t : E j) : Slice j a :=
    ⟨Function.update a j t, fun i ne => Function.update_of_ne ne _ _⟩
  have continuous : Continuous (fun t => (insertCoord t).val) := by
    rw [continuous_pi_iff]
    intro i
    by_cases equal : i = j
    · subst i; simp [insertCoord, continuous_id']
    simp [insertCoord, Function.update_of_ne equal, continuous_const]
  letI := space
  refine { toFun := fun x => x.val j
           invFun := insertCoord
           left_inv := ?_
           right_inv := fun t => Function.update_self j t a
           continuous_toFun := (continuous_apply j).comp continuous_subtype_val
           continuous_invFun := continuous.subtype_mk _ }
  intro x
  apply Subtype.ext
  funext i
  by_cases equal : i = j
  · subst i; exact Function.update_self j (x.val j) a
  exact (Function.update_of_ne equal _ _).trans (x.property i equal).symm
abbrev CoordinateSliceIsHomeomorphicToItsFactor := @example_8_8_5

theorem p158_l22 (product : definition_4_5_2_metric space) (j : ι) (a : ∀ i, E i)
    {U : Set (E j)} (opened : IsOpen U) :
    letI := space
    IsOpen {x : Slice j a | x.val j ∈ U} :=
  opened.preimage (example_8_8_5 product j a).continuous
abbrev OpenCoordinateSetsLiftToRelativeOpenSlices := @p158_l22

end Families

theorem p157_l41 :
    ∃ space : MetricSpace (Fin 1 → ℝ), definition_4_5_2_metric (X := fun _ => ℝ) space ∧
      (letI := space
       letI := @PseudoMetricSpace.toPseudoEMetricSpace _ space.toPseudoMetricSpace
       ¬ Isometry (fun x : Slice (0 : Fin 1) (fun _ => (0:ℝ)) => x.val 0)) := by
  have unit : dist (fun _ : Fin 1 => (0:ℝ)) (fun _ => 1) = 1 := by
    rw [p034_l07 (example_1_6_3 (fun _ : Fin 1 => ℝ)).2.2]
    norm_num [Real.dist_eq]
  obtain ⟨scaled, product, _⟩ := p082_l08.2 ⟨2, by norm_num⟩
  let first : Slice (0 : Fin 1) (fun _ => (0:ℝ)) := ⟨fun _ => 0, fun _ _ => rfl⟩
  let second : Slice (0 : Fin 1) (fun _ => (0:ℝ)) :=
    ⟨fun _ => 1, fun i distinct => (distinct (Subsingleton.elim i 0)).elim⟩
  refine ⟨scaled.toSpace, product, fun preserves => ?_⟩
  have conflict : dist (0:ℝ) 1 = 2 * dist (fun _ : Fin 1 => (0:ℝ)) (fun _ => 1) := by
    letI := scaled.toSpace.toPseudoMetricSpace
    exact preserves.dist_eq first second
  rw [unit] at conflict
  norm_num [Real.dist_eq] at conflict
abbrev AScaledOneFactorProductDistortsTheNaturalSliceProjection := p157_l41

theorem example_8_8_3 : Continuous (fun x : Plane => (!₂[x 1,x 0] : Plane)) := by
  have coordinates : Continuous (fun x : Plane => ![x 1,x 0]) := by
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp coordinates
abbrev ReflectionAcrossTheDiagonalIsContinuous := example_8_8_3

theorem p157_l13 {f : ℝ → ℝ} (injective : Function.Injective f) :
    (fun x : Plane => (!₂[x 1,x 0] : Plane)) '' {x | x 1 = f (x 0)} =
      {p | ∃ y : range f, p 0 = y.val ∧ p 1 = (Equiv.ofInjective f injective).symm y} := by
  ext p
  constructor
  · rintro ⟨x, value, rfl⟩
    exact ⟨Equiv.ofInjective f injective (x 0), value,
      ((Equiv.ofInjective f injective).symm_apply_apply _).symm⟩
  rintro ⟨y, first, second⟩
  obtain ⟨x, rfl⟩ := (Equiv.ofInjective f injective).surjective y
  rw [Equiv.symm_apply_apply] at second
  refine ⟨!₂[x,f x], rfl, ?_⟩
  ext i; fin_cases i
  · exact first.symm
  exact second.symm
abbrev ReflectionCarriesTheGraphToTheInverseGraphOnTheRange := @p157_l13

theorem example_8_8_4 {f g : X → ℝ} (first : Continuous f) (second : Continuous g) (c : ℝ) :
    Continuous (f + g) ∧ Continuous (f * g) ∧ Continuous (fun x => c * f x) :=
  ⟨first.add second, first.mul second, continuous_const.mul first⟩
abbrev ContinuousRealFunctionsClosedUnderLinearAndProductOperations := @example_8_8_4

theorem note_8_8_6 : Continuous (fun _ : ℝ => (0:ℝ)) ∧ IsOpen (Ioi (0:ℝ)) ∧
    ¬ ∃ V : Set ℝ, (fun _ : ℝ => (0:ℝ)) ⁻¹' V = Ioi 0 := by
  refine ⟨continuous_const, isOpen_Ioi, ?_⟩
  rintro ⟨V, equality⟩
  have member : (1:ℝ) ∈ (fun _ : ℝ => (0:ℝ)) ⁻¹' V := by
    rw [equality]
    exact mem_Ioi.mpr zero_lt_one
  have other : (0:ℝ) ∈ (fun _ : ℝ => (0:ℝ)) ⁻¹' V := member
  rw [equality] at other
  exact lt_irrefl (0 : ℝ) (mem_Ioi.mp other)
abbrev AContinuousMapNeedNotGenerateAllDomainOpens := note_8_8_6

theorem p158_l49 : (∀ i : ℕ, IsOpen ({false} : Set Bool)) ∧
    ¬ IsOpen (univ.pi (fun _ : ℕ => ({false} : Set Bool))) := by
  refine ⟨fun _ => isOpen_discrete _, fun opened => ?_⟩
  obtain ⟨indices, sets, localBox, subset⟩ := isOpen_pi_iff.mp opened (fun _ => false)
    (fun _ _ => rfl)
  obtain ⟨j, outside⟩ := Infinite.exists_notMem_finset indices
  have member : Function.update (fun _ => false) j true ∈ (indices : Set ℕ).pi sets := by
    intro i inside
    have ne : i ≠ j := by rintro rfl; exact outside inside
    rw [Function.update_of_ne ne]; exact (localBox i inside).2
  have falseAtJ := subset member j trivial
  simp at falseAtJ
abbrev InfiniteBoxMayExcludeEveryProductNeighborhood := p158_l49

end OSearcoid.MetricSpaces.Chapter08
