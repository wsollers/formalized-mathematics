import OSearcoid.MetricSpaces.Chapter05.Neighborhoods

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01 Chapter04

section FiniteProduct
variable {ι : Type*} [Fintype ι] [indices : Nonempty ι]
  {X : ι → Type*} [∀ i, MetricSpace (X i)]

include indices in
theorem theorem_5_3_4 (x : ∀ i, X i) {r : ℝ} (positive : 0 < r) :
    ball x r = univ.pi (fun i => ball (x i) r) := ball_pi x positive
abbrev MaximumMetricBallIsEqualRadiusBox := @theorem_5_3_4

include indices in
theorem p095_l21 {d : (∀ i, X i) → (∀ i, X i) → ℝ} (metric : IsMetric d)
    (boxes : ∀ x r, 0 < r → {y | d x y < r} = univ.pi (fun i => ball (x i) r)) :
    d = dist := by
  funext x y
  apply eq_of_forall_gt_iff
  intro r
  rcases lt_or_ge 0 r with positive | nonpositive
  · have equal := Set.ext_iff.mp ((boxes x r positive).trans
      (theorem_5_3_4 x positive).symm) y
    simpa only [mem_setOf_eq, mem_ball, dist_comm y x] using equal
  exact iff_of_false (not_lt.mpr (nonpositive.trans (metric.nonneg x y)))
    (not_lt.mpr (nonpositive.trans dist_nonneg))
abbrev EqualRadiusBoxIdentityForcesMaximumDistance := @p095_l21

def ballBoxes (X : ι → Type*) [∀ i, MetricSpace (X i)] : Set (Set (∀ i, X i)) :=
  {B | ∃ (x : ∀ i, X i) (r : ℝ), 0 < r ∧ B = univ.pi (fun i => ball (x i) r)}

include indices in
theorem exercise_5_14 {U : Set (∀ i, X i)} (opened : U ∈ definition_4_5_2_topology X) :
    U = ⋃₀ {B | B ∈ ballBoxes X ∧ B ⊆ U} := by
  refine Subset.antisymm ?_ (sUnion_subset fun _ member => member.2)
  intro x inside
  obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp ((boxTopology U).mp opened) x inside
  exact mem_sUnion.mpr ⟨ball x r, ⟨⟨x, r, positive, theorem_5_3_4 x positive⟩, contained⟩,
    mem_ball_self positive⟩
abbrev EveryProductOpenIsUnionOfCommonRadiusBoxes := @exercise_5_14

include indices in
theorem example_5_2_6 {space : MetricSpace (∀ i, X i)}
    (product : definition_4_5_2_metric (X := X) space)
    {U : Set (∀ i, X i)} (opened : U ∈ MetricTopology space) :
    U = ⋃₀ {B | B ∈ ballBoxes X ∧ B ⊆ U} :=
  exercise_5_14 (show U ∈ definition_4_5_2_topology X from
    (show MetricTopology space = definition_4_5_2_topology X from product).subset opened)
abbrev ProductMetricOpensAreUnionsOfBallBoxes := @example_5_2_6

include indices in
theorem p299_l72 {U : Set (∀ i, X i)} (opened : U ∈ definition_4_5_2_topology X)
    {x : ∀ i, X i} (inside : x ∈ U) :
    ∃ (V : ∀ i, Set (X i)) (r : ι → ℝ),
      (∀ i, IsOpen (V i) ∧ 0 < r i ∧ ball (x i) (r i) ⊆ V i) ∧
      x ∈ univ.pi (fun i => ball (x i) (r i)) ∧
      univ.pi (fun i => ball (x i) (r i)) ⊆ univ.pi V ∧ univ.pi V ⊆ U := by
  obtain ⟨V, neighborhoods, contained⟩ :=
    isOpen_pi_iff'.mp ((boxTopology U).mp opened) x inside
  choose r positive localSubset using fun i =>
    Metric.isOpen_iff.mp (neighborhoods i).1 (x i) (neighborhoods i).2
  exact ⟨V, r, fun i => ⟨(neighborhoods i).1, positive i, localSubset i⟩,
    fun i _ => mem_ball_self (positive i), fun _ near i h => localSubset i (near i h), contained⟩
abbrev CoordinatewiseBallRefinementOfAnOpenBox := @p299_l72

end FiniteProduct

def planeRectangle (A B : Set ℝ) : Set (Euclidean 2) := {x | x 0 ∈ A ∧ x 1 ∈ B}

theorem example_5_3_3_cover (center : Euclidean 2) {r : ℝ} (positive : 0 < r) :
    ball center r = ⋃₀ {B | ∃ a b c d : ℝ, a < b ∧ c < d ∧
      B = planeRectangle (Ioo a b) (Ioo c d) ∧ B ⊆ ball center r} := by
  have proper : ball center r ≠ univ := by
    intro full
    have near : (!₂[center 0+r,center 1] : Euclidean 2) ∈ ball center r := full.symm.subset trivial
    rw [mem_ball, dist_comm, example_1_1_8.1, Real.sqrt_lt' positive] at near
    simp at near
  refine Subset.antisymm ?_ (sUnion_subset fun _ ⟨_, _, _, _, _, _, _, contained⟩ => contained)
  intro x inside
  let t := infDist x (ball center r)ᶜ / √2
  have posT : 0 < t := div_pos (clearance isOpen_ball proper inside) (by positivity)
  have contained : squareAt x t ⊆ ball center r := by
    exact (subset_iUnion₂ (s := fun y (_ : y ∈ ball center r) =>
      squareAt y (infDist y (ball center r)ᶜ / √2)) x inside).trans
      (example_5_2_6_proper isOpen_ball proper).symm.subset
  exact mem_sUnion.mpr ⟨squareAt x t,
    ⟨x 0-t, x 0+t, x 1-t, x 1+t, by linarith, by linarith, p094_l38 x t, contained⟩,
    mem_ball_self posT, mem_ball_self posT⟩
abbrev EuclideanDiscIsUnionOfInscribedOpenRectangles := @example_5_3_3_cover

theorem example_5_3_3_infinite (center : Euclidean 2) {r : ℝ} (positive : 0 < r)
    {family : Set (Set (Euclidean 2))}
    (rectangles : ∀ B ∈ family, ∃ A C, B = planeRectangle A C)
    (cover : ball center r = ⋃₀ family) : family.Infinite := by
  let expand (p : ℝ × ℝ) : Euclidean 2 := !₂[center 0+r*p.1, center 1+r*p.2]
  let pull (B : Set (Euclidean 2)) := expand ⁻¹' B
  have normalized : unitDisk = pull (ball center r) := by
    ext p
    change p.1^2 + p.2^2 < 1 ↔ expand p ∈ ball center r
    rw [mem_ball, dist_comm, example_1_1_8.1, Real.sqrt_lt' positive]
    change _ ↔ (center 0+r*p.1-center 0)^2 + (center 1+r*p.2-center 1)^2 < r^2
    rw [show (center 0+r*p.1-center 0)^2 + (center 1+r*p.2-center 1)^2 =
      r^2 * (p.1^2+p.2^2) by ring]
    exact ⟨fun small => by simpa using mul_lt_mul_of_pos_left small (sq_pos_of_pos positive),
      fun small => (mul_lt_mul_iff_right₀ (sq_pos_of_pos positive)).mp (by simpa using small)⟩
  have infinite : (pull '' family).Infinite := by
    apply p081_l66
    · rintro _ ⟨B, member, rfl⟩
      obtain ⟨A, C, rfl⟩ := rectangles B member
      exact ⟨(fun x => center 0+r*x) ⁻¹' A, (fun y => center 1+r*y) ⁻¹' C, rfl⟩
    rw [normalized, cover]
    ext p
    constructor
    · intro inside
      obtain ⟨B, member, point⟩ := mem_sUnion.mp (show expand p ∈ ⋃₀ family from inside)
      exact mem_sUnion.mpr ⟨_, mem_image_of_mem pull member, point⟩
    intro inside
    obtain ⟨_, ⟨B, member, rfl⟩, point⟩ := mem_sUnion.mp inside
    exact mem_sUnion.mpr ⟨B, member, point⟩
  exact fun finite => infinite (finite.image pull)
abbrev NoFiniteFamilyOfRectanglesCoversADiscExactly := @example_5_3_3_infinite

theorem example_5_3_3 (center : Euclidean 2) {r : ℝ} (positive : 0 < r) (A B : Set ℝ) :
    ball center r ≠ planeRectangle A B := by
  intro equal
  have infinite := example_5_3_3_infinite center positive
    (family := {planeRectangle A B})
    (fun _ member => ⟨A, B, mem_singleton_iff.mp member⟩) (by simpa using equal)
  exact infinite (finite_singleton _)
abbrev EuclideanDiscIsNotACartesianProduct := @example_5_3_3

end OSearcoid.MetricSpaces.Chapter05
