import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Cauchy
import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.HausdorffDistance
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

universe u
variable {X : Type u} [MetricSpace X]

/-- The sets of an open cover are open in the ambient space. -/
def p251_l12 {ι : Type*} (K : Set X) (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i
abbrev AmbientOpenCover := @p251_l12 -- 251:12-13

/-- The forward direction works for an index set in any
universe, in particular for countable covers of any space. -/
theorem selectFiniteSubcover {K : Set X} (compact : IsCompact K)
    {ι : Type*} (U : ι → Set X) (covering : AmbientOpenCover K U) :
    ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i := by
  classical
  obtain ⟨openSets, cover⟩ := covering
  by_contra noFinite
  have missed (t : Finset ι) : ∃ x ∈ K, x ∉ ⋃ i ∈ t, U i :=
    Set.not_subset.mp fun covers => noFinite ⟨t, covers⟩
  choose x member outside using missed
  have supported : Filter.map x Filter.atTop ≤ Filter.principal K :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' member))
  obtain ⟨p, inSet, cluster⟩ := compact supported
  obtain ⟨i, inside⟩ := Set.mem_iUnion.mp (cover inSet)
  have often := clusterPt_iff_frequently.mp cluster (U i) ((openSets i).mem_nhds inside)
  obtain ⟨t, larger, hit⟩ := Filter.frequently_atTop.mp
    (Filter.frequently_map.mp often) {i}
  exact outside t (Set.mem_iUnion₂.mpr ⟨i, larger (Finset.mem_singleton_self i), hit⟩)

/-- Definition A.4.7. To compare with filter compactness, use
points missed by each finite family. Conversely, if a filter
on K had no cluster point in K, the complements of closures
of its sets would cover K. -/
theorem definition_A_4_7 {K : Set X} :
    IsCompact K ↔ ∀ {ι : Type u} (U : ι → Set X), AmbientOpenCover K U →
      ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i := by
  classical
  constructor
  · exact fun compact _ U cover => selectFiniteSubcover compact U cover
  · intro finite F proper supported
    by_contra noCluster
    let indices := {A : Set X // A ∈ F}
    let U (i : indices) := (closure i.val)ᶜ
    have cover : AmbientOpenCover K U := by
      refine ⟨fun i => (ClosureProperties i.val).1.isOpen_compl, ?_⟩
      intro p member
      by_contra missed
      refine noCluster ⟨p, member, clusterPt_iff_forall_mem_closure.mpr ?_⟩
      intro A belongs
      by_contra outside
      exact missed (Set.mem_iUnion.mpr ⟨⟨A, belongs⟩, outside⟩)
    obtain ⟨t, covers⟩ := finite U cover
    have common : (⋂ i ∈ t, i.val) ∈ F :=
      (Filter.biInter_finset_mem t).mpr fun i _ => i.property
    obtain ⟨p, member, shared⟩ := proper.nonempty_of_mem
      (Filter.inter_mem (Filter.le_principal_iff.mp supported) common)
    obtain ⟨i, chosen, outside⟩ := Set.mem_iUnion₂.mp (covers member)
    exact outside ((ClosureProperties i.val).2.1 (Set.mem_iInter₂.mp shared i chosen))
abbrev FiniteSubcoverCriterion := @definition_A_4_7 -- 251:4-13

/-- A countable open cover with no finite subcover. -/
def NoFiniteSubcover (K : Set X) (U : ℕ → Set X) : Prop :=
  AmbientOpenCover K U ∧ ∀ t : Finset ℕ, ¬ K ⊆ ⋃ i ∈ t, U i

/-- Each finite subfamily is contained in a single member
of the growing family. A point missed by that member suffices. -/
private theorem growingCover {K : Set ℝ} {U : ℕ → Set ℝ}
    (openSets : ∀ n, IsOpen (U n)) (growing : Monotone U)
    (covers : ∀ x ∈ K, ∃ n, x ∈ U n) (misses : ∀ n, ∃ x ∈ K, x ∉ U n) :
    NoFiniteSubcover K U ∧ ¬ IsCompact K := by
  have cover : AmbientOpenCover K U :=
    ⟨openSets, fun x member => Set.mem_iUnion.mpr (covers x member)⟩
  have fails (t : Finset ℕ) : ¬ K ⊆ ⋃ i ∈ t, U i := by
    intro finite
    obtain ⟨x, member, outside⟩ := misses (t.sup id)
    obtain ⟨i, chosen, inside⟩ := Set.mem_iUnion₂.mp (finite member)
    exact outside (growing (Finset.le_sup (f := id) chosen) inside)
  refine ⟨⟨cover, fails⟩, ?_⟩
  intro compact
  obtain ⟨t, finite⟩ := FiniteSubcoverCriterion.mp compact U cover
  exact fails t finite

/-- Lebl starts the interval cover at denominator 3. -/
def innerIntervals (n : ℕ) : Set ℝ :=
  Set.Ioo (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))

/-- Sequential compactness on p. 252. Every sequence in K has
a subsequence converging to a point of K. -/
def p252_l45 (K : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n, u n ∈ K) →
    ∃ v : ℕ → X, IsSubsequence u v ∧ ∃ p ∈ K, SequenceLimit v p
abbrev InSetSubsequenceProperty := @p252_l45 -- 252:45-48

/-- The index map in Definition A.3.1 records the terms chosen
for the subsequence. Keep the same limit and its membership
in K in both directions. -/
theorem inSetSubsequenceProperty_iff {K : Set X} :
    InSetSubsequenceProperty K ↔ IsSeqCompact K := by
  constructor
  · intro subsequences u member
    obtain ⟨v, ⟨indices, increasing, selected⟩, p, inSet, converges⟩ := subsequences u member
    subst v
    exact ⟨p, inSet, indices, increasing, converges⟩
  · intro compact u member
    obtain ⟨p, inSet, indices, increasing, converges⟩ := compact member
    exact ⟨u ∘ indices, ⟨indices, increasing, rfl⟩, p, inSet, converges⟩

/-- A Lebesgue number uses full ambient balls at all points
of K, even if K is a proper subset of the space. -/
def p253_l51 {ι : Type*} (K : Set X) (U : ι → Set X) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x ∈ K, ∃ i, Metric.ball x r ⊆ U i
abbrev LebesgueCoverNumber := @p253_l51 -- 253:51

/-- The half-radius inclusion in Figure A.10. -/
theorem shiftedHalfBall {x y : X} {r : ℝ} (inside : y ∈ Metric.ball x (r / 2)) :
    Metric.ball y (r / 2) ⊆ Metric.ball x r := by
  intro z near
  apply Metric.mem_ball.mpr
  calc
    dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add (Metric.mem_ball.mp near) (Metric.mem_ball.mp inside)
    _ = r := add_halves r
abbrev p253_l14 := @shiftedHalfBall
abbrev NestHalfBalls := @p253_l14 -- 253:12-29

/-- If no radius works, pick one failing center at each
reciprocal scale. Near a fixed point of K, a containing
member of the cover excludes all late centers. -/
theorem escapingCoverCenters {K : Set X} {ι : Type*} {U : ι → Set X}
    (cover : AmbientOpenCover K U) (failure : ¬ ∃ r, LebesgueCoverNumber K U r) :
    ∃ u : ℕ → X, (∀ n, u n ∈ K ∧ ∀ i, ¬ Metric.ball (u n) (reciprocalTerm n) ⊆ U i) ∧
      ∀ x ∈ K, ∃ r > 0, ∀ᶠ n in Filter.atTop, u n ∉ Metric.ball x r := by
  have bad (n : ℕ) : ∃ y ∈ K, ∀ i, ¬ Metric.ball y (reciprocalTerm n) ⊆ U i := by
    by_contra none
    apply failure
    refine ⟨reciprocalTerm n, (ReciprocalsLoseLimit.1 n).1, ?_⟩
    intro y member
    by_contra missed
    exact none ⟨y, member, fun i fits => missed ⟨i, fits⟩⟩
  choose u centers outside using bad
  refine ⟨u, fun n => ⟨centers n, outside n⟩, ?_⟩
  intro x member
  obtain ⟨i, inside⟩ := Set.mem_iUnion.mp (cover.2 member)
  obtain ⟨ε, positive, fits⟩ := (OpenAndClosedCriteria (U i)).1.mp (cover.1 i) x inside
  obtain ⟨M, small⟩ := exists_nat_one_div_lt (half_pos positive)
  refine ⟨ε / 2, half_pos positive, Filter.eventually_atTop.mpr ⟨M, ?_⟩⟩
  intro n later near
  have smaller : reciprocalTerm n ≤ reciprocalTerm M :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr later) 1)
  apply outside n i
  calc
    Metric.ball (u n) (reciprocalTerm n) ⊆ Metric.ball (u n) (reciprocalTerm M) :=
      Metric.ball_subset_ball smaller
    _ ⊆ Metric.ball (u n) (ε / 2) := Metric.ball_subset_ball small.le
    _ ⊆ Metric.ball x ε := NestHalfBalls near
    _ ⊆ U i := fits
abbrev p253_l08 := @escapingCoverCenters
abbrev CentersAvoidEachPoint := @p253_l08 -- 253:8-18

/-- Lemma A.4.10. At the limit of an in-set subsequence,
the forbidden neighborhood must contain a late center. -/
theorem lemma_A_4_10 {K : Set X} {ι : Type*} (compact : IsSeqCompact K)
    {U : ι → Set X} (cover : AmbientOpenCover K U) :
    ∃ r, LebesgueCoverNumber K U r := by
  by_contra failure
  obtain ⟨u, centers, avoids⟩ := CentersAvoidEachPoint cover failure
  obtain ⟨v, ⟨indices, increasing, selected⟩, p, member, converges⟩ :=
    inSetSubsequenceProperty_iff.mpr compact u (fun n => (centers n).1)
  subst v
  obtain ⟨r, positive, eventuallyOutside⟩ := avoids p member
  obtain ⟨M, outside⟩ := Filter.eventually_atTop.mp eventuallyOutside
  obtain ⟨N, close⟩ := LimitByTails.mp converges r positive
  let j := max M N
  have late : M ≤ indices j := (le_max_left M N).trans (increasing.id_le j)
  exact outside _ late (Metric.mem_ball.mpr (close j (le_max_right M N)))
abbrev UniformCoverRadius := @lemma_A_4_10 -- 253:3-32

/-- Lebl's intervals with integer endpoints. -/
def integerIntervals (n : ℤ) : Set ℝ := Set.Ioo n ((n : ℝ) + 2)

/-- Halve both endpoints of each interval. -/
def halfIntegerIntervals (n : ℤ) : Set ℝ :=
  Set.Ioo ((n : ℝ) / 2) (((n : ℝ) + 2) / 2)

/-- Split the unit interval containing x at its midpoint.
The left half uses the preceding index. -/
private theorem fitHalfRadius (x : ℝ) :
    ∃ n : ℤ, Metric.ball x (1 / 2) ⊆ integerIntervals n := by
  let n := ⌊x⌋
  have lower : (n : ℝ) ≤ x := Int.floor_le x
  have upper : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  rw [(SymmetricIntervals x _).1]
  by_cases left : x < (n : ℝ) + 1 / 2
  · refine ⟨n - 1, ?_⟩
    intro y inside
    obtain ⟨lo, hi⟩ := Set.mem_Ioo.mp inside
    rw [integerIntervals, Set.mem_Ioo, Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  · refine ⟨n, ?_⟩
    intro y inside
    obtain ⟨lo, hi⟩ := Set.mem_Ioo.mp inside
    exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩

/-- Supplied details for the second cover. Doubling the
center and the test point reduces the inclusion to the
first cover. At 1/4 any larger ball contains both 0 and
1/2, which no one open interval of this cover can do. -/
private theorem bestQuarterRadius :
    IsGreatest {r | LebesgueCoverNumber (Set.Icc (-10) 10) halfIntegerIntervals r}
      (1 / 4) := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro x _
    obtain ⟨n, fits⟩ := fitHalfRadius (2 * x)
    refine ⟨n, ?_⟩
    rw [(SymmetricIntervals (2 * x) _).1] at fits
    rw [(SymmetricIntervals x _).1]
    intro y inside
    obtain ⟨lo, hi⟩ := Set.mem_Ioo.mp inside
    have doubled : 2 * y ∈ integerIntervals n :=
      fits (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
    obtain ⟨lower, upper⟩ := Set.mem_Ioo.mp doubled
    exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
  · intro r works
    by_contra! larger
    obtain ⟨n, fits⟩ := works.2 (1 / 4) (by constructor <;> norm_num)
    rw [(SymmetricIntervals (1 / 4) r).1] at fits
    have zero : (0 : ℝ) ∈ halfIntegerIntervals n :=
      fits (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
    have half : (1 / 2 : ℝ) ∈ halfIntegerIntervals n :=
      fits (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
    have below : (n : ℝ) < 0 := by linarith [(Set.mem_Ioo.mp zero).1]
    have above : (-1 : ℝ) < n := by linarith [(Set.mem_Ioo.mp half).2]
    have negative : n < 0 := by exact_mod_cast below
    have greater : -1 < n := by exact_mod_cast above
    omega

/-- The two covers of [-10,10] on p. 253. Each ball
contains its center, so the inclusions also give coverage. -/
theorem p253_l33 :
    AmbientOpenCover (Set.Icc (-10) 10) integerIntervals ∧
    LebesgueCoverNumber (Set.Icc (-10) 10) integerIntervals (1 / 2) ∧
    AmbientOpenCover (Set.Icc (-10) 10) halfIntegerIntervals ∧
    IsGreatest {r | LebesgueCoverNumber (Set.Icc (-10) 10) halfIntegerIntervals r}
      (1 / 4) := by
  have covers {U : ℤ → Set ℝ} {r : ℝ} (openSets : ∀ n, IsOpen (U n))
      (works : LebesgueCoverNumber (Set.Icc (-10) 10) U r) :
      AmbientOpenCover (Set.Icc (-10) 10) U := by
    refine ⟨openSets, ?_⟩
    intro x member
    obtain ⟨n, fits⟩ := works.2 x member
    exact Set.mem_iUnion.mpr ⟨n, fits (Metric.mem_ball_self works.1)⟩
  have first : LebesgueCoverNumber (Set.Icc (-10) 10) integerIntervals (1 / 2) :=
    ⟨by norm_num, fun x _ => fitHalfRadius x⟩
  exact ⟨covers (fun _ => isOpen_Ioo) first, first,
    covers (fun _ => isOpen_Ioo) bestQuarterRadius.1, bestQuarterRadius⟩
abbrev TwoGridRadii := @p253_l33 -- 253:33-45

/-- First claim of Theorem A.4.11. Count the indices visiting
each ball, so repeated terms cause no difficulty. -/
theorem p253_l48 {K : Set X} {u : ℕ → X} (member : ∀ n, u n ∈ K)
    (few : ∀ p ∈ K, ∃ r > 0, {i | u i ∈ Metric.ball p r}.Finite) : ¬ IsCompact K := by
  intro compact
  choose radius positive finite using fun p : K => few p p.property
  let balls (p : K) := Metric.ball p.val (radius p)
  have cover : AmbientOpenCover K balls := by
    refine ⟨fun p => (BallMarginAndClosedBall p.val (positive p)).1, ?_⟩
    intro x inside
    exact Set.mem_iUnion.mpr ⟨⟨x, inside⟩, Metric.mem_ball_self (positive ⟨x, inside⟩)⟩
  obtain ⟨t, covers⟩ := selectFiniteSubcover compact balls cover
  have visits : (⋃ p ∈ t, {i | u i ∈ balls p}).Finite :=
    t.finite_toSet.biUnion (fun p _ => finite p)
  apply Set.infinite_univ (α := ℕ)
  apply visits.subset
  intro i _
  obtain ⟨p, selected, inside⟩ := Set.mem_iUnion₂.mp (covers (member i))
  exact Set.mem_iUnion₂.mpr ⟨p, selected, inside⟩
abbrev FiniteVisitObstruction := @p253_l48 -- 253:48-254:10

/-- Thus one point of K has infinitely many visits at every scale. -/
theorem p254_l11 {K : Set X} {u : ℕ → X} (compact : IsCompact K)
    (member : ∀ n, u n ∈ K) :
    ∃ p ∈ K, ∀ r > 0, {i | u i ∈ Metric.ball p r}.Infinite := by
  by_contra none
  refine FiniteVisitObstruction member (fun p inside => ?_) compact
  by_contra noRadius
  exact none ⟨p, inside, fun r positive finite => noRadius ⟨r, positive, finite⟩⟩
abbrev RecurrentPointOfSequence := @p254_l11 -- 254:11-13

/-- Start with a visit to the unit ball. Each next visit
must come later and lie in the next smaller reciprocal ball. -/
theorem p254_l13 {K : Set X} {u : ℕ → X} (compact : IsCompact K)
    (member : ∀ n, u n ∈ K) :
    ∃ p ∈ K, ∃ indices : ℕ → ℕ, StrictMono indices ∧
      (∀ j, dist (u (indices j)) p < reciprocalTerm j) ∧
      SequenceLimit (u ∘ indices) p := by
  obtain ⟨p, inside, recurrent⟩ := RecurrentPointOfSequence compact member
  have visits (j : ℕ) := recurrent (reciprocalTerm j) (ReciprocalsLoseLimit.1 j).1
  obtain ⟨first, near⟩ := (visits 0).nonempty
  choose later close after using fun j previous => (visits (j + 1)).exists_gt previous
  let indices : ℕ → ℕ := Nat.rec first later
  have increasing : StrictMono indices := strictMono_nat_of_lt_succ (fun j => after j (indices j))
  have bounds (j : ℕ) : dist (u (indices j)) p < reciprocalTerm j := by
    cases j with
    | zero => exact Metric.mem_ball.mp near
    | succ k => exact Metric.mem_ball.mp (close k (indices k))
  exact ⟨p, inside, indices, increasing, bounds,
    VanishingUpperBound.mpr ⟨reciprocalTerm, fun j => (bounds j).le, reciprocalTermsToZero⟩⟩
abbrev ReciprocalSubsequenceRate := @p254_l13 -- 254:13-17

/-- Figure A.11. Choose a member containing the full radius
ball at each center, then take a point missed by their union. -/
theorem p254_l21 {K : Set X} {ι : Type*} {U : ι → Set X} {r : ℝ}
    (uniform : LebesgueCoverNumber K U r)
    (noFinite : ∀ t : Finset ι, ¬ K ⊆ ⋃ i ∈ t, U i) (s : Finset K) :
    ∃ x ∈ K, ∀ y ∈ s, r ≤ dist x y.val := by
  classical
  choose index fits using fun p : K => uniform.2 p p.property
  obtain ⟨x, member, missed⟩ := Set.not_subset.mp (noFinite (s.image index))
  refine ⟨x, member, fun y selected => le_of_not_gt (fun near => ?_)⟩
  exact missed (Set.mem_iUnion₂.mpr ⟨index y, Finset.mem_image_of_mem index selected,
    fits y (Metric.mem_ball.mpr near)⟩)
abbrev EnlargeSeparatedCenters := @p254_l21 -- 254:18-42

/-- In each proposed Cauchy tail even two successive terms
of the subsequence remain at least δ apart. -/
theorem p254_l43 {u : ℕ → X} {δ : ℝ} (positive : 0 < δ)
    (separated : ∀ i j, i ≠ j → δ ≤ dist (u i) (u j))
    {indices : ℕ → ℕ} (increasing : StrictMono indices) :
    ¬ CauchySeq (u ∘ indices) := by
  intro cauchy
  obtain ⟨M, close⟩ := definition_A_4_1.mp cauchy δ positive
  exact (separated _ _ (increasing (Nat.lt_succ_self M)).ne).not_gt
    (close M le_rfl (M + 1) (Nat.le_succ M))
abbrev NoCauchySubsequence := @p254_l43 -- 254:43-48

/-- Theorem A.4.11. Recurrence gives the required subsequence.
Conversely, if a finite subcover never appears, iterate the
step in Figure A.11 to obtain an infinite separated sequence. -/
theorem theorem_A_4_11 {K : Set X} :
    IsCompact K ↔ ∀ u : ℕ → X, (∀ n, u n ∈ K) →
      ∃ p ∈ K, ∃ indices : ℕ → ℕ, StrictMono indices ∧ SequenceLimit (u ∘ indices) p := by
  constructor
  · intro compact u member
    obtain ⟨p, inside, indices, increasing, _, limit⟩ := ReciprocalSubsequenceRate compact member
    exact ⟨p, inside, indices, increasing, limit⟩
  intro subsequences
  have sequential : IsSeqCompact K := fun {u} member => subsequences u member
  apply FiniteSubcoverCriterion.mpr
  intro ι U cover
  obtain ⟨δ, uniform⟩ := UniformCoverRadius sequential cover
  by_contra none
  have noFinite (t : Finset ι) : ¬ K ⊆ ⋃ i ∈ t, U i := fun covers => none ⟨t, covers⟩
  obtain ⟨centers, _, apart⟩ := exists_seq_of_forall_finset_exists (fun _ : K => True)
    (fun earlier later => δ ≤ dist later.val earlier.val) (by
      intro s _
      obtain ⟨x, member, outside⟩ := EnlargeSeparatedCenters uniform noFinite s
      exact ⟨⟨x, member⟩, trivial, outside⟩)
  let u (n : ℕ) := (centers n).val
  have separated (i j : ℕ) (distinct : i ≠ j) : δ ≤ dist (u i) (u j) := by
    rcases lt_or_gt_of_ne distinct with before | after
    · rw [dist_comm]
      exact apart _ _ before
    · exact apart _ _ after
  obtain ⟨p, _, indices, increasing, limit⟩ := subsequences u (fun n => (centers n).property)
  exact NoCauchySubsequence uniform.1 separated increasing (proposition_A_4_2 limit)
abbrev CompactnessBySubsequences := @theorem_A_4_11 -- 253:46-254:48

/-- Supplied proof of real Bolzano–Weierstrass, invoked on
p. 254. A monotone subsequence has a supremum or infimum
limit by the two bounds from Definition A.1.10. -/
theorem p254_l49 {u : ℕ → ℝ} (bounded : BoundedAboutSomePoint (Set.range u)) :
    ∃ p, ∃ indices : ℕ → ℕ, StrictMono indices ∧ SequenceLimit (u ∘ indices) p := by
  obtain ⟨center, radius, bound⟩ := bounded
  obtain ⟨indices, order⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) u
  have bounds (n : ℕ) :
      center - radius ≤ (u ∘ indices) n ∧ (u ∘ indices) n ≤ center + radius := by
    have close := bound ((u ∘ indices) n) (Set.mem_range_self _)
    rw [Real.dist_eq, abs_le] at close
    constructor <;> linarith
  have limit : ∃ p, SequenceLimit (u ∘ indices) p := by
    rcases order with increasing | decreasing
    · have strict : StrictMono (u ∘ indices) := fun _ _ earlier => increasing _ _ earlier
      exact ⟨_, tendsto_atTop_ciSup strict.monotone
        ⟨center + radius, by rintro _ ⟨n, rfl⟩; exact (bounds n).2⟩⟩
    · have falling : Antitone (u ∘ indices) := by
        intro i j earlier
        rcases earlier.eq_or_lt with rfl | before
        · exact le_rfl
        · exact le_of_not_gt (decreasing _ _ before)
      exact ⟨_, tendsto_atTop_ciInf falling
        ⟨center - radius, by rintro _ ⟨n, rfl⟩; exact (bounds n).1⟩⟩
  obtain ⟨p, converges⟩ := limit
  exact ⟨p, indices, indices.strictMono, converges⟩
abbrev BoundedRealSubsequence := @p254_l49 -- 254:49-50

/-- Example A.4.12, also used on p. 251. The two weak
inequalities for the selected terms pass to their limit. -/
theorem example_A_4_12 (a b : ℝ) :
    IsSeqCompact (Set.Icc a b) ∧ IsCompact (Set.Icc a b) := by
  have sequential : IsSeqCompact (Set.Icc a b) := by
    intro u member
    have bounded : BoundedAboutSomePoint (Set.range u) := by
      refine ⟨a, b - a, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (member n).1)]
      exact sub_le_sub (member n).2 le_rfl
    obtain ⟨p, indices, increasing, converges⟩ := BoundedRealSubsequence bounded
    have lower (n : ℕ) : a ≤ (u ∘ indices) n := (member _).1
    have upper (n : ℕ) : (u ∘ indices) n ≤ b := (member _).2
    exact ⟨p, ⟨ge_of_tendsto converges (Filter.Eventually.of_forall lower),
      le_of_tendsto converges (Filter.Eventually.of_forall upper)⟩,
      indices, increasing, converges⟩
  exact ⟨sequential, CompactnessBySubsequences.mpr (fun _ member => sequential member)⟩
abbrev SegmentSequentialAndCoverCompactness := @example_A_4_12 -- 254:49-255:5

/-- Example A.4.8. The increasing covers exhaust the line
and the open interval respectively. One member covers {0}. -/
theorem example_A_4_8 :
    NoFiniteSubcover (Set.univ : Set ℝ) (fun n => Set.Ioo (-(n+1 : ℝ)) (n+1)) ∧
    NoFiniteSubcover (Set.Ioo (0 : ℝ) 1) innerIntervals ∧
    ¬ IsCompact (Set.univ : Set ℝ) ∧ ¬ IsCompact (Set.Ioo (0 : ℝ) 1) ∧
    IsCompact ({0} : Set ℝ) ∧ ∀ a b : ℝ, IsCompact (Set.Icc a b) := by
  have line : NoFiniteSubcover (Set.univ : Set ℝ)
      (fun n => Set.Ioo (-(n+1 : ℝ)) (n+1)) ∧ ¬ IsCompact (Set.univ : Set ℝ) := by
    apply growingCover (fun _ => isOpen_Ioo)
    · intro i j earlier
      have bound := add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr earlier) 1
      exact Set.Ioo_subset_Ioo (neg_le_neg bound) bound
    · intro x _
      obtain ⟨n, large⟩ := exists_nat_gt |x|
      exact ⟨n, abs_lt.mp (large.trans (lt_add_one _))⟩
    · intro n
      exact ⟨(n : ℝ) + 1, Set.mem_univ _, fun inside => (lt_irrefl _) inside.2⟩
  have interval : NoFiniteSubcover (Set.Ioo (0 : ℝ) 1) innerIntervals ∧
      ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
    apply growingCover (fun _ => isOpen_Ioo)
    · intro i j earlier
      have bound := one_div_le_one_div_of_le (show 0 < (i : ℝ) + 3 by positivity)
        (add_le_add_left (Nat.cast_le.mpr earlier) 3)
      exact Set.Ioo_subset_Ioo bound (sub_le_sub_left bound _)
    · rintro x ⟨positive, below⟩
      obtain ⟨n, small⟩ := exists_nat_one_div_lt (lt_min positive (sub_pos.mpr below))
      have smaller := one_div_le_one_div_of_le (show 0 < (n : ℝ) + 1 by positivity)
        (show (n : ℝ) + 1 ≤ n + 3 by linarith)
      obtain ⟨left, right⟩ := lt_min_iff.mp (smaller.trans_lt small)
      exact ⟨n, left, lt_sub_comm.mp right⟩
    · intro n
      have positive : 0 < (n : ℝ) + 3 := by positivity
      have below : 1 / ((n : ℝ) + 3) < 1 := by
        rw [div_lt_iff₀ positive, one_mul]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨_, ⟨one_div_pos.mpr positive, below⟩, fun inside => (lt_irrefl _) inside.1⟩
  refine ⟨line.1, interval.1, line.2, interval.2, ?_,
    fun a b => (SegmentSequentialAndCoverCompactness a b).2⟩
  apply FiniteSubcoverCriterion.mpr
  intro ι U cover
  obtain ⟨i, inside⟩ := Set.mem_iUnion.mp (cover.2 (Set.mem_singleton (0 : ℝ)))
  refine ⟨{i}, ?_⟩
  rintro x (rfl : x = 0)
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self _, inside⟩
abbrev CoverExamplesOnLine := @example_A_4_8 -- 251:14-24

/-- Exercise A.4.2. Choose one member of the cover for each
point, as for the singleton in Example A.4.8. The image of
the finite set of points gives the subcover indices. -/
theorem exercise_A_4_2 {K : Set X} (finite : K.Finite) : IsCompact K := by
  classical
  apply FiniteSubcoverCriterion.mpr
  intro ι U cover
  have covered (x : K) : ∃ i, x.val ∈ U i := Set.mem_iUnion.mp (cover.2 x.property)
  choose index inside using covered
  letI := finite.fintype
  refine ⟨Finset.univ.image index, ?_⟩
  intro x member
  let point : K := ⟨x, member⟩
  have chosen := Finset.mem_image_of_mem index (Finset.mem_univ point)
  exact Set.mem_iUnion₂.mpr ⟨index point, chosen, inside point⟩
abbrev CompactFiniteSet := @exercise_A_4_2 -- 251:25-26

/-- Exercise A.4.3(a). The rays to the right of the successive
reciprocals cover the set, but each ray misses its endpoint.
The finite-subfamily argument of Example A.4.8 applies. -/
theorem exercise_A_4_3_a : ¬ IsCompact (Set.range reciprocalTerm) := by
  let rays (n : ℕ) := Set.Ioi (reciprocalTerm n)
  have grows : Monotone rays := by
    intro i j earlier
    apply Set.Ioi_subset_Ioi
    exact one_div_le_one_div_of_le (show 0 < (i : ℝ) + 1 by positivity)
      (add_le_add_left (Nat.cast_le.mpr earlier) 1)
  have covers (x : ℝ) (member : x ∈ Set.range reciprocalTerm) : ∃ n, x ∈ rays n := by
    obtain ⟨k, rfl⟩ := member
    exact exists_nat_one_div_lt (ReciprocalsLoseLimit.1 k).1
  have misses (n : ℕ) : ∃ x ∈ Set.range reciprocalTerm, x ∉ rays n :=
    ⟨reciprocalTerm n, Set.mem_range_self n, lt_irrefl (reciprocalTerm n)⟩
  exact (growingCover (fun _ => isOpen_Ioi) grows covers misses).2
abbrev ReciprocalCoverFails := @exercise_A_4_3_a -- 251:27-28

/-- Exercise A.4.3(b). The cover member containing zero
also contains all but finitely many reciprocals. Add one
member for each of the remaining terms. -/
theorem exercise_A_4_3_b : IsCompact (Set.range reciprocalTerm ∪ {0}) := by
  classical
  apply FiniteSubcoverCriterion.mpr
  intro ι U cover
  obtain ⟨i, atZero⟩ := Set.mem_iUnion.mp (cover.2 (Or.inr rfl))
  obtain ⟨M, tail⟩ := OpenSetsDetermineLimits.mp reciprocalTermsToZero
    (U i) ⟨cover.1 i, atZero⟩
  have covered (n : ℕ) : ∃ j, reciprocalTerm n ∈ U j :=
    Set.mem_iUnion.mp (cover.2 (Or.inl (Set.mem_range_self n)))
  choose index inside using covered
  refine ⟨insert i ((Finset.range M).image index), ?_⟩
  rintro x (⟨n, rfl⟩ | (rfl : x = 0))
  · rcases lt_or_ge n M with early | later
    · have chosen := Finset.mem_image_of_mem index (Finset.mem_range.mpr early)
      exact Set.mem_iUnion₂.mpr ⟨index n, Finset.mem_insert_of_mem chosen, inside n⟩
    · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, tail n later⟩
  · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, atZero⟩
abbrev ReciprocalCoverWithZero := @exercise_A_4_3_b -- 251:29-29

/-- Exercise A.4.4(a). Cover each compact set with finitely
many members of the given cover. The union of their finite
index sets is finite because there are only finitely many sets. -/
theorem exercise_A_4_4_a {ι : Type*} [Finite ι] {s : ι → Set X}
    (compact : ∀ i, IsCompact (s i)) : IsCompact (⋃ i, s i) := by
  classical
  apply FiniteSubcoverCriterion.mpr
  intro J U cover
  have restricted (i : ι) : AmbientOpenCover (s i) U :=
    ⟨cover.1, (Set.subset_iUnion s i).trans cover.2⟩
  choose indices covers using fun i =>
    FiniteSubcoverCriterion.mp (compact i) U (restricted i)
  letI := Fintype.ofFinite ι
  refine ⟨Finset.univ.biUnion indices, ?_⟩
  intro x member
  obtain ⟨i, inSet⟩ := Set.mem_iUnion.mp member
  obtain ⟨j, selected, inside⟩ := Set.mem_iUnion₂.mp (covers i inSet)
  have chosen := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, selected⟩
  exact Set.mem_iUnion₂.mpr ⟨j, chosen, inside⟩
abbrev UnionOfFinitelyManyCompacts := @exercise_A_4_4_a -- 251:30-31

/-- Exercise A.4.4(b). The compact singletons of the real line
have the whole noncompact line as their union. -/
theorem exercise_A_4_4_b :
    (∀ x : ℝ, IsCompact ({x} : Set ℝ)) ∧ ¬ IsCompact (⋃ x : ℝ, ({x} : Set ℝ)) := by
  have line : (⋃ x : ℝ, ({x} : Set ℝ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, rfl⟩
  rw [line]
  obtain ⟨_, _, noncompact, _⟩ := CoverExamplesOnLine
  exact ⟨fun x => CompactFiniteSet (Set.finite_singleton x), noncompact⟩
abbrev InfiniteUnionMayFail := @exercise_A_4_4_b -- 251:32-32

/-- Counterexample to the boundedness assertion of Proposition
A.4.9 under Definition A.1.10. Exercise A.1.1 allows the
discrete metric even on the empty space. Its empty subset
is finite, but there is no possible center for a bound. -/
theorem proposition_A_4_9_counterexample :
    IsCompact (∅ : Set Empty) ∧
      ¬ ∃ p : Empty, ∃ B : ℝ, ∀ x ∈ (∅ : Set Empty), UnitOffDiagonal p x ≤ B := by
  refine ⟨CompactFiniteSet Set.finite_empty, ?_⟩
  rintro ⟨center, _⟩
  exact Empty.elim center
abbrev CompactButNoCenter := @proposition_A_4_9_counterexample -- 251:33-34

/-- First step of Proposition A.4.9. Given a center, bound
the indices of the finite subcover by their maximum. For an
empty family the default index zero gives a ball of radius one. -/
theorem compactInIntegerBall {K : Set X} (compact : IsCompact K) (p : X) :
    AmbientOpenCover K (fun n : ℕ => Metric.ball p ((n : ℝ) + 1)) ∧
    ∃ n : ℕ, K ⊆ Metric.ball p ((n : ℝ) + 1) := by
  let balls (n : ℕ) := Metric.ball p ((n : ℝ) + 1)
  have cover : AmbientOpenCover K balls := by
    refine ⟨fun n => (BallMarginAndClosedBall p (show 0 < (n : ℝ) + 1 by positivity)).1, ?_⟩
    intro x _
    obtain ⟨n, larger⟩ := exists_nat_gt (dist x p)
    exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (larger.trans (lt_add_one _))⟩
  obtain ⟨t, covers⟩ := selectFiniteSubcover compact balls cover
  refine ⟨cover, t.sup id, ?_⟩
  intro x member
  obtain ⟨i, chosen, inside⟩ := Set.mem_iUnion₂.mp (covers member)
  have earlier : i ≤ t.sup id := Finset.le_sup (f := id) chosen
  exact Metric.ball_subset_ball (add_le_add_left (Nat.cast_le.mpr earlier) 1) inside

/-- Second step of Proposition A.4.9. At a missing closure
point the complements of the shrinking closed balls form a
cover, but no finite family can reach the points of K inside
the smallest of its closed balls. -/
theorem omittedClosurePointCover {K : Set X} {x : X}
    (nearby : x ∈ closure K) (missing : x ∉ K) :
    NoFiniteSubcover K (fun n => (Metric.closedBall x (reciprocalTerm n))ᶜ) := by
  let outside (n : ℕ) := (Metric.closedBall x (reciprocalTerm n))ᶜ
  have positive (n : ℕ) : 0 < reciprocalTerm n := (ReciprocalsLoseLimit.1 n).1
  have cover : AmbientOpenCover K outside := by
    refine ⟨fun n => (BallMarginAndClosedBall x (positive n)).2.1.isOpen_compl, ?_⟩
    intro y member
    have different : y ≠ x := fun same => missing (same ▸ member)
    obtain ⟨n, small⟩ := exists_nat_one_div_lt (dist_pos.mpr different)
    exact Set.mem_iUnion.mpr ⟨n, fun inside => small.not_ge (Metric.mem_closedBall.mp inside)⟩
  refine ⟨cover, ?_⟩
  intro t covers
  obtain ⟨y, close, member⟩ := ApproachFromWithin.mp nearby _ (positive (t.sup id))
  obtain ⟨i, chosen, excluded⟩ := Set.mem_iUnion₂.mp (covers member)
  have earlier : i ≤ t.sup id := Finset.le_sup (f := id) chosen
  have smaller : reciprocalTerm (t.sup id) ≤ reciprocalTerm i :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr earlier) 1)
  exact excluded (Metric.closedBall_subset_closedBall smaller (Metric.ball_subset_closedBall close))

/-- The closedness argument needs no chosen center. -/
theorem closedByMissingPointCover {K : Set X} (compact : IsCompact K) : IsClosed K := by
  apply isClosed_of_closure_subset
  intro x nearby
  by_contra missing
  obtain ⟨cover, fails⟩ := omittedClosurePointCover nearby missing
  obtain ⟨t, covers⟩ := selectFiniteSubcover compact _ cover
  exact fails t covers

/-- Proposition A.4.9 with the ambient point needed by
Definition A.1.10. The original assertion fails for the
empty ambient space as shown above. -/
theorem proposition_A_4_9_corrected {K : Set X} [Nonempty X] (compact : IsCompact K) :
    IsClosed K ∧ BoundedAboutSomePoint K := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨n, contains⟩ := (compactInIntegerBall compact p).2
  refine ⟨closedByMissingPointCover compact, p, (n : ℝ) + 1, ?_⟩
  intro x member
  rw [dist_comm]
  exact (Metric.mem_ball.mp (contains member)).le
abbrev CompactBoundInNonemptySpace := @proposition_A_4_9_corrected -- 251:33-252:18

abbrev p251_l35 := @compactInIntegerBall
abbrev OneBallCoversCompact := @p251_l35 -- 251:35-252:6

abbrev p252_l07 := @omittedClosurePointCover
abbrev MissingClosurePointCover := @p252_l07 -- 252:7-18

/-- The first example after Proposition A.4.9. Inside (0,1)
the whole space is closed and bounded. Restrict the cover of
Example A.4.8 and omit the first term of the reciprocal sequence
on p. 250 to check the two failures. -/
theorem p252_l38 :
    let A := Set.Ioo (0 : ℝ) 1
    IsClosed (Set.univ : Set A) ∧ BoundedAboutSomePoint (Set.univ : Set A) ∧
    ¬ IsCompact (Set.univ : Set A) ∧ ¬ CompleteSpace A := by
  let A := Set.Ioo (0 : ℝ) 1
  refine ⟨isClosed_univ, ?_, ?_, ?_⟩
  · let center : A := ⟨1 / 2, by constructor <;> norm_num⟩
    refine ⟨center, 1 / 2, ?_⟩
    intro x _
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    change -(1 / 2 : ℝ) ≤ 1 / 2 - x.val ∧ 1 / 2 - x.val ≤ 1 / 2
    obtain ⟨positive, below⟩ := x.property
    constructor <;> linarith
  · intro compact
    obtain ⟨cover, fails⟩ := CoverExamplesOnLine.2.1
    let U (n : ℕ) : Set A := Subtype.val ⁻¹' innerIntervals n
    have restricted : AmbientOpenCover Set.univ U := by
      refine ⟨fun n => (RelativeOpenness A (U n)).mpr ⟨_, cover.1 n, rfl⟩, ?_⟩
      intro x _
      obtain ⟨n, inside⟩ := Set.mem_iUnion.mp (cover.2 x.property)
      exact Set.mem_iUnion.mpr ⟨n, inside⟩
    obtain ⟨t, finite⟩ := selectFiniteSubcover compact U restricted
    apply fails t
    intro x member
    obtain ⟨i, chosen, inside⟩ :=
      Set.mem_iUnion₂.mp (finite (Set.mem_univ (⟨x, member⟩ : A)))
    exact Set.mem_iUnion₂.mpr ⟨i, chosen, inside⟩
  · intro complete
    have terms (n : ℕ) : reciprocalTerm (n+1) ∈ A := by
      refine ⟨(ReciprocalsLoseLimit.1 (n+1)).1, ?_⟩
      unfold reciprocalTerm
      rw [div_lt_iff₀ (by positivity), one_mul]
      exact lt_add_of_pos_left _ (by positivity)
    let u (n : ℕ) : A := ⟨reciprocalTerm (n+1), terms n⟩
    have realLimit : SequenceLimit (fun n => (u n).val) 0 := by
      apply LimitByTails.mpr
      intro ε positive
      obtain ⟨M, close⟩ := LimitByTails.mp reciprocalTermsToZero ε positive
      exact ⟨M, fun n later => close (n+1) (later.trans (Nat.le_succ n))⟩
    have tails := CauchyTailTest.mp (ConvergenceGivesCauchy realLimit)
    have restricted : CauchySeq u := CauchyTailTest.mpr tails
    obtain ⟨p, converges⟩ := CompletenessBySequences.mp complete u restricted
    have close := LimitByTails.mp converges
    have ambient : SequenceLimit (fun n => (u n).val) p.val := LimitByTails.mpr close
    exact p.property.1.ne (UniqueMetricLimit realLimit ambient)
abbrev IncompleteUnitInterval := @p252_l38 -- 252:35-39

private def peakOffset (a b : ℝ) (n : ℕ) := (b - a) * (1 / 2 : ℝ)^n

/-- The hint of Exercise A.4.9 on [a,b]. The center starts
at b and moves halfway toward a each time. The radius is half
the distance of the center from a. -/
def intervalPeak (a b : ℝ) (n : ℕ) : IntervalFunctions a b :=
  ⟨fun x => max 0 (1 - |x.val - (a + peakOffset a b n)| / (peakOffset a b n / 2)),
    continuous_const.max (continuous_const.sub
      ((continuous_subtype_val.sub continuous_const).abs.div_const _))⟩

theorem intervalPeakDistances {a b : ℝ} (ordered : a < b) :
    (∀ n, dist (intervalPeak a b n) 0 = 1) ∧
    ∀ n m, n ≠ m → dist (intervalPeak a b n) (intervalPeak a b m) = 1 := by
  have positive (n : ℕ) : 0 < peakOffset a b n :=
    mul_pos (sub_pos.mpr ordered) (pow_pos (by norm_num) n)
  have bounded (n : ℕ) : peakOffset a b n ≤ b - a := by
    unfold peakOffset
    exact mul_le_of_le_one_right (sub_pos.mpr ordered).le
      (pow_le_one₀ (by norm_num) (by norm_num))
  let center (n : ℕ) : Set.Icc a b :=
    ⟨a + peakOffset a b n, by constructor <;> linarith [positive n, bounded n]⟩
  have peak (n : ℕ) : intervalPeak a b n (center n) = 1 := by
    simp [intervalPeak, center]
  have height (n : ℕ) (x : Set.Icc a b) : intervalPeak a b n x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    exact sub_le_self _ (div_nonneg (abs_nonneg _) (half_pos (positive n)).le)
  have vanishes {n m : ℕ} (earlier : n < m) : intervalPeak a b n (center m) = 0 := by
    have halfway : peakOffset a b m ≤ peakOffset a b n / 2 := by
      unfold peakOffset
      have powers := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/2 by norm_num)
        (by norm_num) (show n+1 ≤ m from earlier)
      rw [pow_succ] at powers
      calc
        _ ≤ (b - a) * ((1 / 2 : ℝ)^n * (1 / 2)) :=
          mul_le_mul_of_nonneg_left powers (sub_pos.mpr ordered).le
        _ = _ := by ring
    apply max_eq_left
    apply sub_nonpos.mpr
    rw [le_div_iff₀ (half_pos (positive n)), one_mul]
    apply le_trans _ (neg_le_abs _)
    change peakOffset a b n / 2 ≤ -(a + peakOffset a b m - (a + peakOffset a b n))
    linarith
  have apart {n m : ℕ} (earlier : n < m) :
      dist (intervalPeak a b n) (intervalPeak a b m) = 1 := by
    apply le_antisymm
    · apply (ContinuousMap.dist_le zero_le_one).mpr
      intro x
      rw [Real.dist_eq, abs_le]
      obtain ⟨lower, upper⟩ := height n x
      obtain ⟨lower', upper'⟩ := height m x
      constructor <;> linarith
    · have estimate := (BoundedAbsoluteDifference (intervalPeak a b n)
        (intervalPeak a b m)).2 (center m)
      simpa only [vanishes earlier, peak, zero_sub, abs_neg, abs_one] using estimate
  constructor
  · intro n
    apply le_antisymm
    · apply (ContinuousMap.dist_le zero_le_one).mpr
      intro x
      rw [Real.dist_eq, ContinuousMap.zero_apply, sub_zero, abs_of_nonneg (height n x).1]
      exact (height n x).2
    · have estimate := (BoundedAbsoluteDifference (intervalPeak a b n) 0).2 (center n)
      simpa only [peak, ContinuousMap.zero_apply, sub_zero, abs_one] using estimate
  · intro n m different
    rcases lt_or_gt_of_ne different with earlier | earlier
    · exact apart earlier
    · rw [dist_comm]
      exact apart earlier

/-- The second example on p. 252. A ball of radius 1/2
cannot contain two different peaks. Thus the cover by all
such balls has no finite subcover of the closed unit ball. -/
theorem p252_l39 {a b : ℝ} (ordered : a < b) :
    CompleteSpace (IntervalFunctions a b) ∧
    IsClosed (Metric.closedBall (0 : IntervalFunctions a b) 1) ∧
    BoundedAboutSomePoint (Metric.closedBall (0 : IntervalFunctions a b) 1) ∧
    ¬ IsCompact (Metric.closedBall (0 : IntervalFunctions a b) 1) := by
  refine ⟨UniformCompleteSegment a b, (BallMarginAndClosedBall _ zero_lt_one).2.1,
    ⟨0, 1, ?_⟩, ?_⟩
  · intro f member
    rw [dist_comm]
    exact Metric.mem_closedBall.mp member
  intro compact
  let balls (f : IntervalFunctions a b) := Metric.ball f (1/2)
  have cover : AmbientOpenCover (Metric.closedBall 0 1) balls :=
    ⟨fun f => (BallMarginAndClosedBall f (half_pos zero_lt_one)).1,
      fun f _ => Set.mem_iUnion.mpr ⟨f, Metric.mem_ball_self (half_pos zero_lt_one)⟩⟩
  obtain ⟨t, covers⟩ := selectFiniteSubcover compact balls cover
  obtain ⟨unit, apart⟩ := intervalPeakDistances ordered
  have covered (n : ℕ) : ∃ f : t, dist (intervalPeak a b n) f.val < 1/2 := by
    obtain ⟨f, chosen, contains⟩ := Set.mem_iUnion₂.mp
      (covers (Metric.mem_closedBall.mpr (unit n).le))
    exact ⟨⟨f, chosen⟩, Metric.mem_ball.mp contains⟩
  choose center near using covered
  obtain ⟨n, m, different, same⟩ := Finite.exists_ne_map_eq_of_infinite center
  have first := near n
  rw [same] at first
  have tooClose := (dist_triangle_right (intervalPeak a b n) (intervalPeak a b m)
    (center m).val).trans_lt (add_lt_add first (near m))
  rw [apart _ _ different, add_halves] at tooClose
  exact (lt_irrefl _) tooClose
abbrev NoncompactContinuousFunctionBall := @p252_l39 -- 252:39-44

/-- The first sentence of Proposition A.4.13. Since K is
closed, relative and ambient closedness agree for E ⊆ K. -/
theorem closedInCompact_iff {K E : Set X} (compact : IsCompact K) (subset : E ⊆ K) :
    IsClosed ((Subtype.val : K → X) ⁻¹' E) ↔ IsClosed E := by
  have trace : (Subtype.val : K → X) '' (Subtype.val ⁻¹' E) = E := by
    ext x
    constructor
    · rintro ⟨y, member, rfl⟩
      exact member
    · intro member
      exact ⟨⟨x, subset member⟩, member, rfl⟩
  have transfer := TransferThroughClosedSets (closedByMissingPointCover compact)
    ((Subtype.val : K → X) ⁻¹' E)
  rwa [trace] at transfer

/-- Proposition A.4.13. A subsequence furnished by compactness
of K still has all its terms in E. Closedness keeps its limit
in E as well. -/
theorem proposition_A_4_13 {K E : Set X} (compact : IsCompact K)
    (closed : IsClosed E) (subset : E ⊆ K) : IsCompact E := by
  apply CompactnessBySubsequences.mpr
  intro u member
  obtain ⟨p, _, indices, increasing, converges⟩ :=
    CompactnessBySubsequences.mp compact u (fun n => subset (member n))
  have selected (n : ℕ) : (u ∘ indices) n ∈ E := member (indices n)
  exact ⟨p, NoLimitOutsideClosedSet closed selected converges, indices, increasing, converges⟩
abbrev ClosedSubsetOfCompact := @proposition_A_4_13 -- 255:6-12

/-- First, the real case on p. 255. The selected limit
belongs to K because K is closed. -/
theorem p255_l18 {K : Set ℝ} (closed : IsClosed K)
    (bounded : BoundedAboutSomePoint K) : IsCompact K := by
  apply CompactnessBySubsequences.mpr
  intro u member
  obtain ⟨center, radius, bound⟩ := bounded
  have rangeBound : BoundedAboutSomePoint (Set.range u) := by
    refine ⟨center, radius, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact bound _ (member n)
  obtain ⟨p, indices, increasing, converges⟩ := BoundedRealSubsequence rangeBound
  have selected (j : ℕ) : (u ∘ indices) j ∈ K := member (indices j)
  exact ⟨p, NoLimitOutsideClosedSet closed selected converges, indices, increasing, converges⟩
abbrev ClosedBoundedRealSet := @p255_l18 -- 255:18-20

/-- Refine the subsequence for the first coordinate to get
convergence of the second. Example A.4.12 keeps each limit
in its closed interval. -/
theorem p255_l29 {a b c d : ℝ} {u : ℕ → RealCoordinates 2}
    (member : ∀ n, u n 0 ∈ Set.Icc a b ∧ u n 1 ∈ Set.Icc c d) :
    ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, ∃ φ ψ : ℕ → ℕ, StrictMono φ ∧ StrictMono ψ ∧
      SequenceLimit (fun j => u (φ j) 0) x ∧ SequenceLimit (fun j => u (φ (ψ j)) 1) y ∧
      SequenceLimit (u ∘ (φ ∘ ψ)) (WithLp.toLp 2 ![x,y]) := by
  obtain ⟨x, first, φ, increasing, converges⟩ :=
    CompactnessBySubsequences.mp (SegmentSequentialAndCoverCompactness a b).2
      (fun n => u n 0) (fun n => (member n).1)
  obtain ⟨y, second, ψ, refining, limit⟩ :=
    CompactnessBySubsequences.mp (SegmentSequentialAndCoverCompactness c d).2
      (fun j => u (φ j) 1) (fun j => (member (φ j)).2)
  refine ⟨x, first, y, second, φ, ψ, increasing, refining, converges, limit,
    LimitTupleCoordinates.mpr ?_⟩
  intro i
  fin_cases i
  · exact (SubsequencesAndFiniteShifts _ _).1 converges _ ⟨ψ, refining, rfl⟩
  · exact limit
abbrev RefineOncePerCoordinate := @p255_l29 -- 255:24-48

/-- The distance bound controls each coordinate separately. -/
private theorem encloseInBox {n : ℕ} {K : Set (RealCoordinates n)}
    (bounded : BoundedAboutSomePoint K) :
    ∃ a b : Fin n → ℝ, K ⊆ {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  obtain ⟨center, radius, bound⟩ := bounded
  refine ⟨fun i => center i - radius, fun i => center i + radius, ?_⟩
  intro x inside i
  have close := abs_le.mp ((CoordinateDistanceBound center x i).trans (bound x inside))
  exact ⟨by linarith [close.2], by linarith [close.1]⟩

/-- The planar rectangle from p. 255 is compact by the two
successive extractions above. -/
theorem p255_l21 {K : Set (RealCoordinates 2)} (bounded : BoundedAboutSomePoint K) :
    (∃ a b : Fin 2 → ℝ, K ⊆ {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}) ∧
    ∀ a b : Fin 2 → ℝ, IsCompact {x : RealCoordinates 2 | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  refine ⟨encloseInBox bounded, ?_⟩
  intro a b
  apply CompactnessBySubsequences.mpr
  intro u member
  obtain ⟨x, first, y, second, φ, ψ, increasing, refining, _, _, converges⟩ :=
    RefineOncePerCoordinate (u := u) (fun n => ⟨member n 0, member n 1⟩)
  refine ⟨WithLp.toLp 2 ![x,y], ?_, φ ∘ ψ, increasing.comp refining, converges⟩
  intro i
  fin_cases i
  · exact first
  · exact second
abbrev CompactEuclideanRectangles := @p255_l21 -- 255:21-49

/-- Repeat the planar step over a finite set of coordinates.
Every refinement preserves the limits already obtained.
For the empty set of coordinates the identity map suffices. -/
private theorem compactCoordinateBox {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact {x : RealCoordinates n | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  apply CompactnessBySubsequences.mpr
  intro u member
  have refineCoordinates (s : Finset (Fin n)) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s,
        ∃ x ∈ Set.Icc (a i) (b i), SequenceLimit (fun j => u (φ j) i) x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert k s _ previous =>
      obtain ⟨φ, increasing, limits⟩ := previous
      obtain ⟨y, inside, ψ, refining, limit⟩ :=
        CompactnessBySubsequences.mp (SegmentSequentialAndCoverCompactness (a k) (b k)).2
          (fun j => u (φ j) k) (fun j => member (φ j) k)
      refine ⟨φ ∘ ψ, increasing.comp refining, ?_⟩
      intro i chosen
      rcases Finset.mem_insert.mp chosen with rfl | old
      · exact ⟨y, inside, limit⟩
      obtain ⟨x, inInterval, converges⟩ := limits i old
      exact ⟨x, inInterval, (SubsequencesAndFiniteShifts _ _).1 converges _ ⟨ψ, refining, rfl⟩⟩
  obtain ⟨indices, increasing, limits⟩ := refineCoordinates Finset.univ
  choose x inside converges using fun i => limits i (Finset.mem_univ i)
  exact ⟨WithLp.toLp 2 x, inside, indices, increasing, LimitTupleCoordinates.mpr converges⟩

/-- Theorem A.4.14, including the equivalence stated just
after the theorem. Enclose K in a compact box and use
Proposition A.4.13. The general case repeats the plane proof. -/
theorem theorem_A_4_14 {n : ℕ} (K : Set (RealCoordinates n)) :
    IsCompact K ↔ IsClosed K ∧ BoundedAboutSomePoint K := by
  refine ⟨CompactBoundInNonemptySpace, ?_⟩
  rintro ⟨closed, bounded⟩
  by_cases plane : n = 2
  · subst n
    obtain ⟨⟨a, b, contains⟩, rectangles⟩ := CompactEuclideanRectangles bounded
    exact ClosedSubsetOfCompact (rectangles a b) closed contains
  obtain ⟨a, b, contains⟩ := encloseInBox bounded
  exact ClosedSubsetOfCompact (compactCoordinateBox a b) closed contains
abbrev CompactEuclideanSets := @theorem_A_4_14 -- 255:13-49

/-- Exercise A.4.5 is the reverse implication, using the
finite coordinate induction in the proof of Theorem A.4.14. -/
abbrev exercise_A_4_5 {n : ℕ} {K : Set (RealCoordinates n)}
    (closed : IsClosed K) (bounded : BoundedAboutSomePoint K) : IsCompact K :=
  (CompactEuclideanSets K).mpr ⟨closed, bounded⟩
abbrev HeineBorelAllDimensions := @exercise_A_4_5 -- 255:50-52

/-- The contrapositive on p. 256. No nonemptiness assumption
is needed here. Complements of the compact sets cover the
first set, and one index bounds all those in a finite subcover. -/
theorem p256_l03 (s : ℕ → Set X) (compact : ∀ n, IsCompact (s n))
    (nested : ∀ n, s (n + 1) ⊆ s n) (empty : (⋂ n, s n) = ∅) : ∃ n, s n = ∅ := by
  let U (n : ℕ) := (s n)ᶜ
  have cover : AmbientOpenCover (s 0) U := by
    refine ⟨fun n => (closedByMissingPointCover (compact n)).isOpen_compl, ?_⟩
    intro x _
    by_contra missed
    have common : x ∈ ⋂ n, s n := by
      apply Set.mem_iInter.mpr
      intro n
      by_contra outside
      exact missed (Set.mem_iUnion.mpr ⟨n, outside⟩)
    exact Set.eq_empty_iff_forall_notMem.mp empty x common
  obtain ⟨indices, covers⟩ := selectFiniteSubcover (compact 0) U cover
  have decreasing : Antitone s := antitone_nat_of_succ_le nested
  let k := indices.sup id
  refine ⟨k, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x member
  have first : x ∈ s 0 := decreasing (Nat.zero_le k) member
  obtain ⟨n, chosen, outside⟩ := Set.mem_iUnion₂.mp (covers first)
  have earlier : n ≤ k := Finset.le_sup (f := id) chosen
  exact outside (decreasing earlier member)
abbrev EmptyStageOfNestedFamily := @p256_l03 -- 256:3-8

/-- Proposition A.4.15. If all the compact sets are nonempty
the empty stage found above is impossible. -/
theorem proposition_A_4_15 (s : ℕ → Set X) (compact : ∀ n, IsCompact (s n))
    (inhabited : ∀ n, (s n).Nonempty) (nested : ∀ n, s (n + 1) ⊆ s n) :
    (⋂ n, s n).Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro empty
  obtain ⟨k, missing⟩ := EmptyStageOfNestedFamily s compact nested empty
  exact (inhabited k).ne_empty missing
abbrev NestedNonemptyCompacts := @proposition_A_4_15 -- 255:53-256:8

/-- For the discrete metric, a ball of radius at most
one contains no point other than its center. -/
private theorem unitBallOnlyCenter (unit : ∀ x y : X, x ≠ y → dist x y = 1)
    {p x : X} (near : x ∈ Metric.ball p 1) : x = p := by
  by_contra different
  exact (unit x p different).not_lt (Metric.mem_ball.mp near)

/-- Supplied proof of Example A.4.16(i), also requested in
Exercise A.4.6(a). A Cauchy tail for tolerance one is constant. -/
theorem completeUnitDistances (unit : ∀ x y : X, x ≠ y → dist x y = 1) :
    CompleteSpace X := by
  apply CompletenessBySequences.mpr
  intro u cauchy
  obtain ⟨M, close⟩ := definition_A_4_1.mp cauchy 1 zero_lt_one
  refine ⟨u M, LimitByTails.mpr ?_⟩
  intro ε positive
  refine ⟨M, ?_⟩
  intro n later
  have same : u n = u M := unitBallOnlyCenter unit (Metric.mem_ball.mpr (close n later M le_rfl))
  rw [same, dist_self]
  exact positive
abbrev exercise_A_4_6_a := @completeUnitDistances
abbrev DiscreteCauchySequencesConverge := @exercise_A_4_6_a -- 256:21-22

/-- Supplied proof of (iii). A finite subcover by open
unit balls lists all points of the compact set. -/
theorem compactDiscreteSubset (unit : ∀ x y : X, x ≠ y → dist x y = 1) (K : Set X) :
    IsCompact K ↔ K.Finite := by
  refine ⟨?_, CompactFiniteSet⟩
  intro compact
  let balls (p : X) := Metric.ball p 1
  have cover : AmbientOpenCover K balls :=
    ⟨fun p => (BallMarginAndClosedBall p zero_lt_one).1,
      fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩⟩
  obtain ⟨centers, covers⟩ := selectFiniteSubcover compact balls cover
  apply centers.finite_toSet.subset
  intro x inside
  obtain ⟨p, chosen, near⟩ := Set.mem_iUnion₂.mp (covers inside)
  rw [unitBallOnlyCenter unit near]
  exact chosen

/-- Exercise A.4.6(b) is (iii) for the whole space. -/
abbrev exercise_A_4_6_b (unit : ∀ x y : X, x ≠ y → dist x y = 1) :
    CompactSpace X ↔ Finite X := by
  rw [← isCompact_univ_iff, compactDiscreteSubset unit, Set.finite_univ_iff]
abbrev DiscreteCompactIffFinite := @exercise_A_4_6_b -- 256:23-23

/-- Example A.4.16. For (ii), the complement of every
subset is open and one point bounds the whole space. For
(iv), take any cover member containing the center. -/
theorem example_A_4_16 [Infinite X] (unit : ∀ x y : X, x ≠ y → dist x y = 1) (K : Set X) :
    CompleteSpace X ∧ (IsClosed K ∧ BoundedAboutSomePoint K) ∧ (IsCompact K ↔ K.Finite) ∧
    ∀ {ι : Type*} (U : ι → Set X), AmbientOpenCover K U →
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1, LebesgueCoverNumber K U δ := by
  have closed : IsClosed K := by
    apply (OpenAndClosedCriteria K).2.mpr
    apply (OpenAndClosedCriteria Kᶜ).1.mpr
    intro p outside
    refine ⟨1, zero_lt_one, ?_⟩
    intro x near
    rw [unitBallOnlyCenter unit near]
    exact outside
  obtain ⟨p, radius, bound⟩ := NonemptyDiscreteBound unit
  refine ⟨completeUnitDistances unit, ⟨closed, p, radius, fun x _ => bound x (Set.mem_univ x)⟩,
    compactDiscreteSubset unit K, ?_⟩
  intro ι U cover δ small
  refine ⟨small.1, ?_⟩
  intro x inside
  obtain ⟨i, contains⟩ := Set.mem_iUnion.mp (cover.2 inside)
  refine ⟨i, ?_⟩
  intro y near
  have same : y = x := unitBallOnlyCenter unit (Metric.ball_subset_ball small.2.le near)
  exact same.symm ▸ contains
abbrev DiscreteSpacesAllSmallRadii := @example_A_4_16 -- 256:9-16

/-- The finite subcover condition with the distance explicit. -/
def CompactForDistance {Y : Type u} (d : Y → Y → ℝ) (K : Set Y) : Prop :=
  ∀ {ι : Type u} (U : ι → Set Y), (∀ i, OpenForDistance d (U i)) →
    K ⊆ ⋃ i, U i → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i

/-- Only the open sets enter the finite subcover criterion.
For convergence use Proposition A.3.10 and the fact that an
open ball for d is a neighborhood of its center. -/
private theorem compactnessAndLimitsFromOpens {d : X → X → ℝ}
    (metric : MetricConditions d) (opens : ∀ S, IsOpen S ↔ OpenForDistance d S) :
    (∀ K, IsCompact K ↔ CompactForDistance d K) ∧
    (∀ u p, SequenceLimit u p ↔ LimitByDistance d u p) := by
  constructor
  · intro K
    constructor
    · intro compact ι U openSets cover
      exact FiniteSubcoverCriterion.mp compact U ⟨fun i => (opens _).mpr (openSets i), cover⟩
    · intro finite
      apply FiniteSubcoverCriterion.mpr
      intro ι U cover
      exact finite U (fun i => (opens _).mp (cover.1 i)) cover.2
  intro u p
  rw [OpenSetsDetermineLimits]
  constructor
  · intro converges ε positive
    let B := {y | d y p < ε}
    have openBall : OpenForDistance d B := by
      intro x inside
      refine ⟨ε - d x p, sub_pos.mpr inside, ?_⟩
      intro y near
      exact (metric.2.2.2 y x p).trans_lt (lt_sub_iff_add_lt.mp near)
    exact converges B ⟨(opens B).mpr openBall, ((metric.2.1 p p).mpr rfl).trans_lt positive⟩
  · intro converges S around
    obtain ⟨r, positive, fits⟩ := (opens S).mp around.1 p around.2
    obtain ⟨M, close⟩ := converges r positive
    exact ⟨M, fun n later => fits (u n) (close n later)⟩

/-- A point with no suitable d-ball gives a sequence outside
S converging to that point. Thus if d-limits are e-limits,
each e-open set is d-open. -/
private theorem transferOpenByLimits {Y : Type*} {d e : Y → Y → ℝ}
    (transfer : ∀ u p, LimitByDistance d u p → LimitByDistance e u p)
    {S : Set Y} (openSet : OpenForDistance e S) : OpenForDistance d S := by
  intro p inside
  by_contra noBall
  have bad (n : ℕ) : ∃ x, d x p < reciprocalTerm n ∧ x ∉ S := by
    by_contra none
    apply noBall
    refine ⟨reciprocalTerm n, (ReciprocalsLoseLimit.1 n).1, ?_⟩
    intro x near
    by_contra outside
    exact none ⟨x, near, outside⟩
  choose u near outside using bad
  have limit : LimitByDistance d u p := by
    intro ε positive
    obtain ⟨M, small⟩ := LimitByTails.mp reciprocalTermsToZero ε positive
    refine ⟨M, ?_⟩
    intro n later
    have bound := small n later
    rw [Real.dist_eq, sub_zero, abs_of_pos (ReciprocalsLoseLimit.1 n).1] at bound
    exact (near n).trans bound
  obtain ⟨r, positive, fits⟩ := openSet p inside
  obtain ⟨M, close⟩ := transfer u p limit r positive
  exact outside M (fits (u M) (close M le_rfl))

/-- Restrict the distance of Exercise A.3.8 to finite points. -/
def compressedRealDistance (x y : ℝ) : ℝ := |compressReal x - compressReal y|

/-- Remark A.4.17, supplied proof. The natural numbers
approach the missing upper endpoint in the compressed
coordinate. They form a Cauchy sequence in this metric
but have no finite limit. -/
theorem remark_A_4_17 {d : X → X → ℝ} (metric : MetricConditions d)
    (opens : ∀ S, IsOpen S ↔ OpenForDistance d S) :
    (∀ K, IsCompact K ↔ CompactForDistance d K) ∧
    (∀ u p, SequenceLimit u p ↔ LimitByDistance d u p) ∧
    MetricConditions compressedRealDistance ∧
    (∀ S, IsOpen S ↔ OpenForDistance compressedRealDistance S) ∧
    (∃ u, CauchyByDistance compressedRealDistance u ∧ ¬CauchySeq u) ∧
    (CompleteSpace ℝ ∧ ¬∀ u, CauchyByDistance compressedRealDistance u →
      ∃ x, LimitByDistance compressedRealDistance u x) := by
  obtain ⟨compact, limits⟩ := compactnessAndLimitsFromOpens metric opens
  have restricted : MetricConditions compressedRealDistance := by
    obtain ⟨nonnegative, zero, symmetric, triangle⟩ := MetricWithInfiniteEndpoints
    exact ⟨fun x y => nonnegative x y, fun x y => (zero x y).trans EReal.coe_eq_coe_iff,
      fun x y => symmetric x y, fun x y z => triangle x y z⟩
  have same (u : ℕ → ℝ) (p : ℝ) :
      LimitByDistance compressedRealDistance u p ↔ LimitByDistance dist u p :=
    (OrdinaryLimitsAreFiniteLimits u p).trans LimitByTails
  have sameOpens (S : Set ℝ) : IsOpen S ↔ OpenForDistance compressedRealDistance S := by
    have ordinary : IsOpen S ↔ OpenForDistance dist S := by
      rw [(OpenAndClosedCriteria S).1]
      constructor
      · intro h p member
        obtain ⟨r, positive, inside⟩ := h p member
        exact ⟨r, positive, fun _ near => inside (Metric.mem_ball.mpr near)⟩
      · intro h p member
        obtain ⟨r, positive, inside⟩ := h p member
        exact ⟨r, positive, fun y near => inside y (Metric.mem_ball.mp near)⟩
    rw [ordinary]
    exact ⟨transferOpenByLimits (fun u p => (same u p).mp),
      transferOpenByLimits (fun u p => (same u p).mpr)⟩
  let u (n : ℕ) : ℝ := n
  have escapes (M : ℝ) : ∃ N : ℕ, ∀ n ≥ N, M ≤ u n := by
    obtain ⟨N, large⟩ := exists_nat_gt M
    exact ⟨N, fun n later => large.le.trans (Nat.cast_le.mpr later)⟩
  have approaches : SequenceLimit (fun n => compressReal (u n)) 1 := by
    apply LimitByTails.mpr
    intro ε positive
    obtain ⟨M, close⟩ := EscapeToUpperEndpoint u escapes ε positive
    refine ⟨M, ?_⟩
    intro n later
    rw [Real.dist_eq]
    exact close n later
  have compressedCauchy : CauchyByDistance compressedRealDistance u := by
    have tail := CauchyTailTest.mp (ConvergenceGivesCauchy approaches)
    simpa only [CauchyByDistance, Real.dist_eq, compressedRealDistance] using tail
  have notCauchy : ¬ CauchySeq u := by
    intro cauchy
    obtain ⟨M, close⟩ := CauchyTailTest.mp cauchy 1 zero_lt_one
    have near := close (M + 1) (Nat.le_succ M) M le_rfl
    simp [u] at near
  refine ⟨compact, limits, restricted, sameOpens, ⟨u, compressedCauchy, notCauchy⟩,
    inferInstance, ?_⟩
  intro complete
  obtain ⟨p, converges⟩ := complete u compressedCauchy
  exact notCauchy (ConvergenceGivesCauchy (LimitByTails.mpr ((same u p).mp converges)))
abbrev TopologyVersusCauchyStructure := @remark_A_4_17 -- 256:17-20

/-- Exercise A.4.7, supplied proof. Find a limit in K by
compactness, then bring every late term within ε of it using
a single late term of the convergent subsequence. -/
theorem exercise_A_4_7 {K : Set X} (compact : IsCompact K) : CompleteSpace K := by
  apply CompletenessBySequences.mpr
  intro u cauchy
  let points (n : ℕ) : X := (u n).val
  obtain ⟨p, inside, indices, increasing, converges⟩ :=
    CompactnessBySubsequences.mp compact points (fun n => (u n).property)
  refine ⟨⟨p, inside⟩, LimitByTails.mpr ?_⟩
  intro ε positive
  obtain ⟨M, pairwiseClose⟩ := CauchyTailTest.mp cauchy _ (half_pos positive)
  obtain ⟨N, nearLimit⟩ := LimitByTails.mp converges _ (half_pos positive)
  let j := max M N
  have late : M ≤ indices j := (le_max_left M N).trans (increasing.id_le j)
  have close : dist (points (indices j)) p < ε / 2 := nearLimit j (le_max_right M N)
  refine ⟨M, ?_⟩
  intro n later
  change dist (points n) p < ε
  calc
    dist (points n) p ≤ dist (points n) (points (indices j)) + dist (points (indices j)) p :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (pairwiseClose n later (indices j) late) close
    _ = ε := add_halves ε
abbrev CompactImpliesComplete := @exercise_A_4_7 -- 256:24-25

/-- Exercise A.4.8, supplied proof. Compression embeds the
line in the closed interval and inclusion embeds the interval
in the line. Use a bijection to measure distances there. -/
theorem exercise_A_4_8 :
    ∃ d : ℝ → ℝ → ℝ, MetricConditions d ∧ CompactForDistance d Set.univ := by
  let I := Set.Icc (-1 : ℝ) 1
  let embed (x : ℝ) : I := ⟨compressReal x, abs_le.mp (compressedGap x).2.le⟩
  have injective : Function.Injective embed := by
    intro x y same
    have equal : compressReal x = compressReal y := congrArg Subtype.val same
    rw [← recoverCompressed x, ← recoverCompressed y, equal]
  obtain ⟨f, bijective⟩ := Function.Embedding.schroeder_bernstein
    (g := (Subtype.val : I → ℝ)) injective Subtype.val_injective
  let e : ℝ ≃ I := Equiv.ofBijective f bijective
  let d (x y : ℝ) := dist (e x) (e y)
  have metric : MetricConditions d :=
    ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero.trans e.injective.eq_iff,
      fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  refine ⟨d, metric, ?_⟩
  intro ι U openSets covers
  -- Transfer each open set to I and choose an ambient open
  -- representative using Proposition A.2.10.
  have relative (i : ι) : IsOpen (e.symm ⁻¹' U i) := by
    apply (OpenAndClosedCriteria _).1.mpr
    intro x inside
    obtain ⟨r, positive, fits⟩ := openSets i (e.symm x) inside
    refine ⟨r, positive, ?_⟩
    intro y near
    apply fits (e.symm y)
    unfold d
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact Metric.mem_ball.mp near
  choose V ambient trace using fun i => (RelativeOpenness I _).mp (relative i)
  have transfer (i : ι) (x : I) : x.val ∈ V i ↔ e.symm x ∈ U i := by
    change x ∈ Subtype.val ⁻¹' V i ↔ _
    rw [trace i]
    exact Iff.rfl
  have cover : AmbientOpenCover I V := by
    refine ⟨ambient, ?_⟩
    intro x member
    let p : I := ⟨x, member⟩
    obtain ⟨i, inside⟩ := Set.mem_iUnion.mp (covers (Set.mem_univ (e.symm p)))
    exact Set.mem_iUnion.mpr ⟨i, (transfer i p).mpr inside⟩
  obtain ⟨t, finiteCover⟩ :=
    selectFiniteSubcover (SegmentSequentialAndCoverCompactness (-1) 1).2 V cover
  refine ⟨t, ?_⟩
  intro x _
  obtain ⟨i, chosen, inside⟩ := Set.mem_iUnion₂.mp (finiteCover (e x).property)
  refine Set.mem_iUnion₂.mpr ⟨i, chosen, ?_⟩
  have original := (transfer i (e x)).mp inside
  rwa [e.symm_apply_apply] at original
abbrev RemetrizeRealsCompactly := @exercise_A_4_8 -- 256:26-26

/-- The tents of Exercise A.4.9. Each center is a reciprocal.
The radius is the gap to the next center, so the tent vanishes
at that center and every later one. -/
def reciprocalTent (n : ℕ) : IntervalFunctions 0 1 :=
  ⟨fun t => max 0 (1 - |t.val - reciprocalTerm n| /
    (reciprocalTerm n - reciprocalTerm (n + 1))),
    continuous_const.max (continuous_const.sub
      ((continuous_subtype_val.sub continuous_const).abs.div_const _))⟩

/-- Verify both distances requested in the hint. -/
theorem p256_l30 :
    (∀ n, dist (reciprocalTent n) 0 = 1) ∧
    ∀ n m, n ≠ m → dist (reciprocalTent n) (reciprocalTent m) = 1 := by
  have decreasing : StrictAnti reciprocalTerm := by
    intro n m earlier
    unfold reciprocalTerm
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_left (Nat.cast_lt.mpr earlier) 1)
  have gap (n : ℕ) := sub_pos.mpr (decreasing (Nat.lt_succ_self n))
  let center (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
    ⟨reciprocalTerm n, (ReciprocalsLoseLimit.1 n).1.le, (ReciprocalsLoseLimit.1 n).2⟩
  have peak (n : ℕ) : reciprocalTent n (center n) = 1 := by
    simp [reciprocalTent, center]
  have height (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : reciprocalTent n t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (gap n).le))⟩
  have vanishes {n m : ℕ} (earlier : n < m) : reciprocalTent n (center m) = 0 := by
    apply max_eq_left
    apply sub_nonpos.mpr
    rw [le_div_iff₀ (gap n), one_mul]
    change reciprocalTerm n - reciprocalTerm (n + 1) ≤ |reciprocalTerm m - reciprocalTerm n|
    rw [abs_sub_comm]
    exact (sub_le_sub le_rfl (decreasing.antitone earlier)).trans (le_abs_self _)
  have apart {n m : ℕ} (earlier : n < m) : dist (reciprocalTent n) (reciprocalTent m) = 1 := by
    apply le_antisymm
    · apply (ContinuousMap.dist_le zero_le_one).mpr
      intro t
      rw [Real.dist_eq, abs_le]
      obtain ⟨lower, upper⟩ := height n t
      obtain ⟨lower', upper'⟩ := height m t
      constructor <;> linarith
    · have estimate := (BoundedAbsoluteDifference (reciprocalTent n) (reciprocalTent m)).2
        (center m)
      simpa only [vanishes earlier, peak, zero_sub, abs_neg, abs_one] using estimate
  constructor
  · intro n
    apply le_antisymm
    · apply (ContinuousMap.dist_le zero_le_one).mpr
      intro t
      rw [Real.dist_eq, ContinuousMap.zero_apply, sub_zero, abs_of_nonneg (height n t).1]
      exact (height n t).2
    · have estimate := (BoundedAbsoluteDifference (reciprocalTent n) 0).2 (center n)
      simpa only [peak, ContinuousMap.zero_apply, sub_zero, abs_one] using estimate
  · intro n m different
    rcases lt_or_gt_of_ne different with earlier | earlier
    · exact apart earlier
    · exact (dist_comm _ _).trans (apart earlier)
abbrev UnitSeparatedPeaks := @p256_l30 -- 256:30-31

/-- Supplied proof of Exercise A.4.9. A convergent sequence
in the range is eventually constant, but no subsequence of
the original tents is Cauchy. Use Proposition A.4.13 to
pass the obstruction from this closed range to the ball. -/
theorem exercise_A_4_9 :
    IsClosed (Set.range reciprocalTent) ∧ ¬ IsCompact (Set.range reciprocalTent) ∧
    IsClosed (Metric.closedBall (0 : IntervalFunctions 0 1) 1) ∧
    BoundedAboutSomePoint (Metric.closedBall (0 : IntervalFunctions 0 1) 1) ∧
    ¬ IsCompact (Metric.closedBall (0 : IntervalFunctions 0 1) 1) := by
  obtain ⟨unit, apart⟩ := UnitSeparatedPeaks
  have closed : IsClosed (Set.range reciprocalTent) := by
    apply isClosed_of_closure_subset
    intro p adherent
    obtain ⟨u, member, converges⟩ := SequentialClosure.mp adherent
    choose index terms using member
    obtain ⟨M, close⟩ := CauchyTailTest.mp (ConvergenceGivesCauchy converges) 1 zero_lt_one
    have constant : SequenceLimit u (u M) := by
      apply LimitByTails.mpr
      intro ε positive
      refine ⟨M, ?_⟩
      intro n later
      have same : index n = index M := by
        by_contra different
        have near := close n later M le_rfl
        rw [← terms n, ← terms M, apart _ _ different] at near
        exact lt_irrefl _ near
      rw [← terms n, same, terms M, dist_self]
      exact positive
    rw [UniqueMetricLimit converges constant]
    exact ⟨index M, terms M⟩
  have noncompact : ¬ IsCompact (Set.range reciprocalTent) := by
    intro compact
    obtain ⟨p, _, indices, increasing, converges⟩ :=
      CompactnessBySubsequences.mp compact reciprocalTent (fun n => Set.mem_range_self n)
    exact NoCauchySubsequence zero_lt_one (fun i j distinct => (apart i j distinct).ge)
      increasing (ConvergenceGivesCauchy converges)
  refine ⟨closed, noncompact, (BallMarginAndClosedBall _ zero_lt_one).2.1, ⟨0, 1, ?_⟩, ?_⟩
  · intro f member
    rw [dist_comm]
    exact Metric.mem_closedBall.mp member
  intro compact
  apply noncompact
  apply ClosedSubsetOfCompact compact closed
  rintro _ ⟨n, rfl⟩
  exact Metric.mem_closedBall.mpr (unit n).le
abbrev ContinuousUnitBallNotCompact := @exercise_A_4_9 -- 256:27-31

/-- Polynomials of degree at most two on the closed unit
interval. The quadratic coefficient may vanish. -/
def intervalQuadratic (a b c : ℝ) : IntervalFunctions 0 1 :=
  ⟨fun t => a + b * t.val + c * t.val ^ 2,
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).add
      (continuous_const.mul (continuous_subtype_val.pow 2))⟩

/-- Three evaluations bound all three coefficients. The
values at 0, 1/2, 1 give a, a + b/2 + c/4, a + b + c. -/
private theorem boundQuadraticCoefficients {a b c : ℝ}
    (bound : ∀ t, |intervalQuadratic a b c t| ≤ 1) :
    |a| ≤ 8 ∧ |b| ≤ 8 ∧ |c| ≤ 8 := by
  have left := bound ⟨0, by constructor <;> norm_num⟩
  have middle := bound ⟨1 / 2, by constructor <;> norm_num⟩
  have right := bound ⟨1, by constructor <;> norm_num⟩
  change |a + b * 0 + c * 0 ^ 2| ≤ 1 at left
  change |a + b * (1 / 2) + c * (1 / 2) ^ 2| ≤ 1 at middle
  change |a + b * 1 + c * 1 ^ 2| ≤ 1 at right
  obtain ⟨lower₀, upper₀⟩ := abs_le.mp left
  obtain ⟨lower₁, upper₁⟩ := abs_le.mp middle
  obtain ⟨lower₂, upper₂⟩ := abs_le.mp right
  refine ⟨abs_le.mpr ?_, abs_le.mpr ?_, abs_le.mpr ?_⟩ <;> constructor <;> linarith

/-- On [0,1] both t and its square are at most one. Thus
each coefficient contributes at most the Euclidean error
of the coefficient triple to the uniform error. -/
private theorem quadraticDistanceBound (p q : RealCoordinates 3) :
    dist (intervalQuadratic (p 0) (p 1) (p 2))
      (intervalQuadratic (q 0) (q 1) (q 2)) ≤ 3 * dist p q := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [Real.dist_eq]
  change |(p 0 + p 1 * t.val + p 2 * t.val ^ 2) -
    (q 0 + q 1 * t.val + q 2 * t.val ^ 2)| ≤ _
  have linear : |(p 1 - q 1) * t.val| ≤ dist p q := by
    rw [abs_mul, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) t.property.2).trans
      (CoordinateDistanceBound p q 1)
  have square : |(p 2 - q 2) * t.val ^ 2| ≤ dist p q := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t.val)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ t.property.1 t.property.2)).trans (CoordinateDistanceBound p q 2)
  rw [abs_le] at linear square ⊢
  obtain ⟨lo, hi⟩ := abs_le.mp (CoordinateDistanceBound p q 0)
  constructor <;> linarith

/-- Exercise A.4.10, supplied proof. Extract a subsequence
of coefficient triples in a compact box. Its uniform limit
belongs to the closed unit ball and is still a quadratic. -/
theorem exercise_A_4_10 :
    IsCompact {f : IntervalFunctions 0 1 |
      (∃ a b c, f = intervalQuadratic a b c) ∧ ∀ t, |f t| ≤ 1} := by
  apply CompactnessBySubsequences.mpr
  intro u member
  choose a b c formula using fun n => (member n).1
  let triples (n : ℕ) : RealCoordinates 3 := WithLp.toLp 2 ![a n, b n, c n]
  have inside (n : ℕ) (i : Fin 3) : triples n i ∈ Set.Icc (-8 : ℝ) 8 := by
    have bound := (member n).2
    rw [formula n] at bound
    obtain ⟨first, second, third⟩ := boundQuadraticCoefficients bound
    fin_cases i
    · exact abs_le.mp first
    · exact abs_le.mp second
    · exact abs_le.mp third
  have box := compactCoordinateBox (n := 3) (fun _ => -8) (fun _ => 8)
  obtain ⟨p, _, indices, increasing, converges⟩ :=
    CompactnessBySubsequences.mp box triples inside
  let f := intervalQuadratic (p 0) (p 1) (p 2)
  have uniform : SequenceLimit (u ∘ indices) f := by
    apply LimitByTails.mpr
    intro ε positive
    obtain ⟨M, close⟩ := LimitByTails.mp converges (ε / 3) (by positivity)
    refine ⟨M, ?_⟩
    intro n later
    rw [Function.comp_apply, formula]
    apply (quadraticDistanceBound (triples (indices n)) p).trans_lt
    have near : dist (triples (indices n)) p < ε / 3 := close n later
    linarith
  have inBall (n : ℕ) : (u ∘ indices) n ∈ Metric.closedBall (0 : IntervalFunctions 0 1) 1 := by
    apply Metric.mem_closedBall.mpr
    apply (ContinuousMap.dist_le zero_le_one).mpr
    intro t
    rw [Real.dist_eq, ContinuousMap.zero_apply, sub_zero]
    exact (member (indices n)).2 t
  have closed := (BallMarginAndClosedBall (0 : IntervalFunctions 0 1) zero_lt_one).2.1
  have limitInBall := NoLimitOutsideClosedSet closed inBall uniform
  refine ⟨f, ⟨⟨p 0, p 1, p 2, rfl⟩, ?_⟩, indices, increasing, uniform⟩
  intro t
  have estimate := (ContinuousMap.dist_le zero_le_one).mp
    (Metric.mem_closedBall.mp limitInBall) t
  rwa [Real.dist_eq, ContinuousMap.zero_apply, sub_zero] at estimate
abbrev CompactQuadraticFamily := @exercise_A_4_10 -- 256:32-41

/-- Lebl's finite centers may be anywhere in the ambient space. -/
theorem p256_l45 (K : Set X) : TotallyBounded K ↔
    ∀ ε > 0, ∃ t : Set X, t.Finite ∧ K ⊆ ⋃ y ∈ t, Metric.ball y ε :=
  Metric.totallyBounded_iff
abbrev TotalBoundednessByNets := @p256_l45 -- 256:43-46

/-- At a given scale, one ball of a finite cover contains
terms from infinitely many of the remaining indices. Keep
just those indices. The new terms are pairwise close. -/
private theorem refineInfiniteIndices {K : Set X} {u : ℕ → X}
    (member : ∀ n, u n ∈ K)
    (nets : ∀ ε > 0, ∃ t : Set X, t.Finite ∧ K ⊆ ⋃ y ∈ t, Metric.ball y ε)
    (n : ℕ) (pool : {A : Set ℕ // A.Infinite}) :
    ∃ next : {A : Set ℕ // A.Infinite}, next.val ⊆ pool.val ∧
      ∀ i ∈ next.val, ∀ j ∈ next.val, dist (u i) (u j) < reciprocalTerm n := by
  let r := reciprocalTerm n / 2
  obtain ⟨centers, finite, cover⟩ := nets r (half_pos (ReciprocalsLoseLimit.1 n).1)
  let hits (p : X) := {i ∈ pool.val | u i ∈ Metric.ball p r}
  have frequent : ∃ p ∈ centers, (hits p).Infinite := by
    by_contra none
    have few (p : X) (chosen : p ∈ centers) : (hits p).Finite := by
      by_contra many
      exact none ⟨p, chosen, many⟩
    apply pool.property
    apply (finite.biUnion few).subset
    intro i inside
    obtain ⟨p, chosen, near⟩ := Set.mem_iUnion₂.mp (cover (member i))
    exact Set.mem_iUnion₂.mpr ⟨p, chosen, inside, near⟩
  obtain ⟨p, _, many⟩ := frequent
  refine ⟨⟨hits p, many⟩, fun _ h => h.1, ?_⟩
  intro i first j second
  calc
    dist (u i) (u j) ≤ dist (u i) p + dist (u j) p := dist_triangle_right _ _ _
    _ < r + r := add_lt_add (Metric.mem_ball.mp first.2) (Metric.mem_ball.mp second.2)
    _ = reciprocalTerm n := add_halves _

/-- Iterate the finite cover argument. Pick a later index
from each successive infinite set. All later choices remain
in that set, which gives the Cauchy bound for a whole tail. -/
private theorem cauchySubsequenceFromNets {K : Set X} {u : ℕ → X}
    (member : ∀ n, u n ∈ K)
    (nets : ∀ ε > 0, ∃ t : Set X, t.Finite ∧ K ⊆ ⋃ y ∈ t, Metric.ball y ε) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ CauchySeq (u ∘ indices) := by
  choose refinePool smaller close using refineInfiniteIndices member nets
  let pools : ℕ → {A : Set ℕ // A.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ refinePool
  have nested : Antitone (fun n => (pools n).val) :=
    antitone_nat_of_succ_le (fun n => smaller n (pools n))
  obtain ⟨first, inside⟩ := (pools 0).property.nonempty
  choose pick selected later using fun n previous => (pools (n + 1)).property.exists_gt previous
  let indices : ℕ → ℕ := Nat.rec first pick
  have increasing : StrictMono indices := strictMono_nat_of_lt_succ (fun n => later n (indices n))
  have stays (n : ℕ) : indices n ∈ (pools n).val := by
    cases n with
    | zero => exact inside
    | succ k => exact selected k (indices k)
  refine ⟨indices, increasing, CauchyTailTest.mpr ?_⟩
  intro ε positive
  obtain ⟨n, small⟩ := exists_nat_one_div_lt positive
  refine ⟨n + 1, ?_⟩
  intro i lateI j lateJ
  exact (close n (pools n) (indices i) (nested lateI (stays i))
    (indices j) (nested lateJ (stays j))).trans small

/-- Exercise A.4.11, supplied proof. A compact set admits
a finite subcover by balls at any positive scale. Conversely
completeness gives the Cauchy subsequence a limit, which
closedness puts back in K. -/
theorem exercise_A_4_11 {K : Set X} [CompleteSpace X] :
    IsCompact K ↔ IsClosed K ∧
      ∀ ε > 0, ∃ t : Set X, t.Finite ∧ K ⊆ ⋃ y ∈ t, Metric.ball y ε := by
  constructor
  · intro compact
    refine ⟨closedByMissingPointCover compact, ?_⟩
    intro ε positive
    let balls (p : X) := Metric.ball p ε
    have cover : AmbientOpenCover K balls :=
      ⟨fun p => (BallMarginAndClosedBall p positive).1,
        fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self positive⟩⟩
    obtain ⟨t, covers⟩ := selectFiniteSubcover compact balls cover
    exact ⟨t, t.finite_toSet, covers⟩
  rintro ⟨closed, nets⟩
  apply CompactnessBySubsequences.mpr
  intro u member
  obtain ⟨indices, increasing, cauchy⟩ := cauchySubsequenceFromNets member nets
  obtain ⟨p, converges⟩ :=
    CompletenessBySequences.mp (inferInstance : CompleteSpace X) (u ∘ indices) cauchy
  have selected (j : ℕ) : (u ∘ indices) j ∈ K := member (indices j)
  exact ⟨p, NoLimitOutsideClosedSet closed selected converges, indices, increasing, converges⟩
abbrev CompleteSpaceFiniteNetTest := @exercise_A_4_11 -- 256:42-46

/-- Index n represents the positive integer n + 1. -/
def positiveIntegerPoints : Set ℝ := Set.range (fun n : ℕ => (n : ℝ) + 1)

/-- The interval at k has radius 1/k. -/
def shrinkingIntegerIntervals (n : ℕ) : Set ℝ :=
  Set.Ioo ((n : ℝ) + 1 - reciprocalTerm n) ((n : ℝ) + 1 + reciprocalTerm n)

/-- Exercise A.4.12, supplied construction. Each integer
belongs only to its own interval. A proposed uniform ambient
ball would eventually contain that interval's right endpoint. -/
theorem exercise_A_4_12 :
    AmbientOpenCover positiveIntegerPoints shrinkingIntegerIntervals ∧
    (¬ ∃ δ, LebesgueCoverNumber positiveIntegerPoints shrinkingIntegerIntervals δ) ∧
    ¬ IsSeqCompact positiveIntegerPoints := by
  have cover : AmbientOpenCover positiveIntegerPoints shrinkingIntegerIntervals := by
    refine ⟨fun _ => isOpen_Ioo, ?_⟩
    rintro _ ⟨n, rfl⟩
    have positive := (ReciprocalsLoseLimit.1 n).1
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_Ioo.mpr
      ⟨sub_lt_self _ positive, lt_add_of_pos_right _ positive⟩⟩
  have unique (n m : ℕ) (inside : (n : ℝ) + 1 ∈ shrinkingIntegerIntervals m) : n = m := by
    obtain ⟨lower, upper⟩ := Set.mem_Ioo.mp inside
    have radius := (ReciprocalsLoseLimit.1 m).2
    rcases lt_trichotomy n m with earlier | same | later
    · have gap : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m from earlier)
      linarith
    · exact same
    · have gap : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n from later)
      linarith
  have noRadius : ¬ ∃ δ, LebesgueCoverNumber positiveIntegerPoints shrinkingIntegerIntervals δ := by
    rintro ⟨δ, positive, fits⟩
    obtain ⟨n, small⟩ := exists_nat_one_div_lt positive
    have member : (n : ℝ) + 1 ∈ positiveIntegerPoints := ⟨n, rfl⟩
    obtain ⟨m, contains⟩ := fits _ member
    have same := unique n m (contains (Metric.mem_ball_self positive))
    subst m
    rw [(SymmetricIntervals _ _).1] at contains
    have endpoint : (n : ℝ) + 1 + reciprocalTerm n ∈ shrinkingIntegerIntervals n := by
      apply contains
      have gap : reciprocalTerm n < δ := small
      have radius := (ReciprocalsLoseLimit.1 n).1
      constructor <;> linarith
    exact (lt_irrefl _) (Set.mem_Ioo.mp endpoint).2
  exact ⟨cover, noRadius, fun compact => noRadius (UniformCoverRadius compact cover)⟩
abbrev IntegerCoverWithoutUniformRadius := @exercise_A_4_12 -- 257:3-4

/-- Exercise A.4.13, supplied proof of Bolzano–Weierstrass
in every finite dimension. Enclose the range in the compact
box from the Heine–Borel proof. The limit can lie outside
the range, so no closedness of the range is required. -/
theorem exercise_A_4_13 {n : ℕ} {u : ℕ → RealCoordinates n}
    (bounded : BoundedAboutSomePoint (Set.range u)) :
    ∃ p, ∃ indices : ℕ → ℕ, StrictMono indices ∧ SequenceLimit (u ∘ indices) p := by
  obtain ⟨a, b, contains⟩ := encloseInBox bounded
  have inside (j : ℕ) : ∀ i, u j i ∈ Set.Icc (a i) (b i) :=
    contains (Set.mem_range_self j)
  obtain ⟨p, _, indices, increasing, converges⟩ :=
    CompactnessBySubsequences.mp (compactCoordinateBox a b) u inside
  exact ⟨p, indices, increasing, converges⟩
abbrev BoundedTupleSubsequence := @exercise_A_4_13 -- 257:5-6

/-- In Exercise A.1.5 the distance is defined for nonempty
bounded sets. A point of a nonempty compact set provides
the ambient point needed for the bound in Proposition A.4.9. -/
abbrev CompactDistanceDomain (X : Type*) [MetricSpace X] :=
  {A : NonemptyBoundedSet X // IsCompact A.val}

def compactDistanceArgument {A : Set X} (nonempty : A.Nonempty)
    (compact : IsCompact A) : CompactDistanceDomain X := by
  letI : Nonempty X := ⟨nonempty.choose⟩
  exact ⟨⟨A, nonempty, (CompactBoundInNonemptySpace compact).2⟩, compact⟩

/-- If a point of A were outside B, the open complement
of B would contain a whole ball around that point. But
distance zero gives a point of B even in that ball. -/
private theorem subsetOfZeroHausdorff (A B : CompactDistanceDomain X)
    (zero : symmetricDistance A.val B.val = 0) : A.val.val ⊆ B.val.val := by
  intro x inside
  by_contra outside
  have closed := closedByMissingPointCover B.property
  obtain ⟨r, positive, fits⟩ :=
    (OpenAndClosedCriteria B.val.valᶜ).1.mp closed.isOpen_compl x outside
  have bound : Metric.infDist x B.val.val ≤ symmetricDistance A.val B.val := by
    rw [(DirectedAndSymmetricDistances A.val B.val).2]
    exact Metric.infDist_le_hausdorffDist_of_mem inside
      (finiteHausdorffDistance A.val B.val)
  rw [zero] at bound
  obtain ⟨y, member, close⟩ :=
    (Metric.infDist_lt_iff (x := x) B.val.property.1).mp (bound.trans_lt positive)
  exact fits (Metric.mem_ball.mpr ((dist_comm y x).trans_lt close)) member

/-- Exercise A.4.14, supplied proof. Use both inclusions
for separation. All other laws hold already by Exercise A.1.5. -/
theorem exercise_A_4_14 (X : Type*) [MetricSpace X] :
    MetricConditions (fun A B : CompactDistanceDomain X => symmetricDistance A.val B.val) := by
  have laws (A B C : CompactDistanceDomain X) :=
    HausdorffPseudometricLaws A.val B.val C.val
  refine ⟨fun A B => (laws A B A).1, ?_, fun A B => (laws A B A).2.2.1,
    fun A B C => (laws A B C).2.2.2⟩
  intro A B
  constructor
  · intro zero
    have reversed := (laws A B A).2.2.1.symm.trans zero
    exact Subtype.ext (Subtype.ext (Set.Subset.antisymm
      (subsetOfZeroHausdorff A B zero) (subsetOfZeroHausdorff B A reversed)))
  · rintro rfl
    exact (laws A A A).2.1
abbrev HausdorffSeparatesCompacts := @exercise_A_4_14 -- 257:7-11

/-- The last sentence of the exercise, with only the printed
nonemptiness and compactness assumptions on the two sets. -/
theorem zeroHausdorffOnCompactSets {A B : Set X} (nonemptyA : A.Nonempty)
    (compactA : IsCompact A) (nonemptyB : B.Nonempty) (compactB : IsCompact B) :
    max (directedDistance A B) (directedDistance B A) = 0 ↔ A = B := by
  let L := compactDistanceArgument nonemptyA compactA
  let K := compactDistanceArgument nonemptyB compactB
  change symmetricDistance L.val K.val = 0 ↔ A = B
  rw [(HausdorffSeparatesCompacts X).2.1 L K]
  exact ⟨fun same => congrArg (fun S : CompactDistanceDomain X => S.val.val) same,
    fun same => Subtype.ext (Subtype.ext same)⟩

/-- Exercise A.4.15, supplied proof. Take the closure of
the range of a Cauchy sequence without a limit. A closed
ball contains this closure, but compactness would make the
subspace complete and force a limit in the original space. -/
theorem exercise_A_4_15 (incomplete : ¬ CompleteSpace X) :
    ∃ E : Set X, IsClosed E ∧ BoundedAboutSomePoint E ∧ ¬ IsCompact E := by
  have bad : ∃ u : ℕ → X, CauchySeq u ∧ ¬ ∃ p, SequenceLimit u p := by
    by_contra none
    apply incomplete
    apply CompletenessBySequences.mpr
    intro u cauchy
    by_contra noLimit
    exact none ⟨u, cauchy, noLimit⟩
  obtain ⟨u, cauchy, noLimit⟩ := bad
  obtain ⟨M, tail⟩ := CauchyTailTest.mp cauchy 1 zero_lt_one
  -- Enlarge the unit radius to include all the terms before M.
  let distance (n : ℕ) := dist (u n) (u M)
  obtain ⟨B, bound⟩ := ((Set.finite_Iio M).image distance).bddAbove
  let R := max 1 B
  have positive : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have contains : Set.range u ⊆ Metric.closedBall (u M) R := by
    rintro _ ⟨n, rfl⟩
    apply Metric.mem_closedBall.mpr
    rcases lt_or_ge n M with early | late
    · have first : distance n ≤ B := bound (Set.mem_image_of_mem distance early)
      exact first.trans (le_max_right _ _)
    · exact (tail n late M le_rfl).le.trans (le_max_left _ _)
  let E := closure (Set.range u)
  obtain ⟨closed, subset, _⟩ := ClosureProperties (Set.range u)
  have inBall : E ⊆ Metric.closedBall (u M) R :=
    closure_minimal contains (BallMarginAndClosedBall (u M) positive).2.1
  refine ⟨E, closed, ⟨u M, R, ?_⟩, ?_⟩
  · intro x inside
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (inBall inside)
  intro compact
  let v (n : ℕ) : E := ⟨u n, subset (Set.mem_range_self n)⟩
  have ambientTails := CauchyTailTest.mp cauchy
  have restricted : CauchySeq v := CauchyTailTest.mpr ambientTails
  obtain ⟨p, converges⟩ := CompletenessBySequences.mp (CompactImpliesComplete compact) v restricted
  have subspaceLimit := LimitByTails.mp converges
  exact noLimit ⟨p.val, LimitByTails.mpr subspaceLimit⟩
abbrev IncompletenessObstructsHeineBorel := @exercise_A_4_15 -- 257:12-13

/-- Exercise A.4.16, supplied proof. In either direction,
keep both the indices and the limit supplied by Theorem
A.4.11. The distances to that limit are unchanged by
Definition A.1.9, so the very same tails work. -/
theorem exercise_A_4_16 {K : Set X} :
    IsCompact K ↔ IsCompact (Set.univ : Set K) := by
  rw [CompactnessBySubsequences, CompactnessBySubsequences]
  constructor
  · intro ambient u _
    let points (n : ℕ) : X := (u n).val
    obtain ⟨p, inside, indices, increasing, converges⟩ :=
      ambient points (fun n => (u n).property)
    have tails := LimitByTails.mp converges
    exact ⟨⟨p, inside⟩, Set.mem_univ _, indices, increasing, LimitByTails.mpr tails⟩
  · intro subspace u member
    let points (n : ℕ) : K := ⟨u n, member n⟩
    obtain ⟨p, _, indices, increasing, converges⟩ :=
      subspace points (fun n => Set.mem_univ _)
    have tails := LimitByTails.mp converges
    exact ⟨p.val, p.property, indices, increasing, LimitByTails.mpr tails⟩
abbrev CompactnessIntrinsic := @exercise_A_4_16 -- 257:14-15

/-- Relative compactness on p. 257 refers to closure in X. -/
def p257_l16 (S : Set X) : Prop := IsCompact (closure S)
abbrev CompactClosureProperty := @p257_l16 -- 257:16-17

/-- Exercise A.4.17, supplied proof. Approximate the nth
term in the closure by a point of S at reciprocal distance.
The selected errors tend to zero, so the same indices work
in the closure. This also proves the criterion without
assuming that the ambient space is complete. -/
theorem exercise_A_4_17 {K : Set X} :
    IsCompact (closure K) ↔ ∀ u : ℕ → X, (∀ n, u n ∈ K) →
      ∃ p, ∃ indices : ℕ → ℕ, StrictMono indices ∧ SequenceLimit (u ∘ indices) p := by
  constructor
  · intro compact u member
    obtain ⟨p, _, indices, increasing, converges⟩ :=
      CompactnessBySubsequences.mp compact u (fun n => (ClosureProperties K).2.1 (member n))
    exact ⟨p, indices, increasing, converges⟩
  intro subsequences
  apply CompactnessBySubsequences.mpr
  intro u member
  have approximate (n : ℕ) : ∃ y ∈ K, dist (u n) y < reciprocalTerm n := by
    obtain ⟨y, near, belongs⟩ :=
      ApproachFromWithin.mp (member n) _ (ReciprocalsLoseLimit.1 n).1
    exact ⟨y, belongs, (dist_comm _ _).trans_lt (Metric.mem_ball.mp near)⟩
  choose v inside error using approximate
  obtain ⟨p, indices, increasing, converges⟩ := subsequences v inside
  have selected (j : ℕ) : (v ∘ indices) j ∈ K := inside (indices j)
  refine ⟨p, exercise_A_3_11 selected converges, indices, increasing, LimitByTails.mpr ?_⟩
  intro ε positive
  obtain ⟨M, small⟩ := LimitByTails.mp reciprocalTermsToZero _ (half_pos positive)
  obtain ⟨N, near⟩ := LimitByTails.mp converges _ (half_pos positive)
  refine ⟨max M N, ?_⟩
  intro j later
  have late : M ≤ indices j := ((le_max_left M N).trans later).trans (increasing.id_le j)
  have bound := small (indices j) late
  rw [Real.dist_eq, sub_zero, abs_of_pos (ReciprocalsLoseLimit.1 _).1] at bound
  calc
    dist (u (indices j)) p ≤ dist (u (indices j)) (v (indices j)) + dist (v (indices j)) p :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((error _).trans bound)
      (near j ((le_max_right M N).trans later))
    _ = ε := add_halves ε
abbrev RelativeCompactnessCriterion := @exercise_A_4_17 -- 257:16-18

/-- The printed formulation with a complete ambient space. -/
theorem relativeCompactnessInCompleteSpace [CompleteSpace X] {S : Set X} :
    CompactClosureProperty S ↔ ∀ u : ℕ → X, (∀ n, u n ∈ S) →
      ∃ p, ∃ indices : ℕ → ℕ, StrictMono indices ∧ SequenceLimit (u ∘ indices) p :=
  RelativeCompactnessCriterion

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
