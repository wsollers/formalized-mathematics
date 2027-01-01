import Vasudeva.MetricSpaces.Chapter06.SeriesMetric

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set Filter Metric Topology Chapter02 TopologicalSpace
variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)]

-- Index m includes coordinates 0 through m, hence m+1 printed factors.
def p216_l68 (x : ∀ i, X i) (m : ℕ) (r : ℝ) :=
  (Iic m).pi (fun i => ball (x i) r)
abbrev PrefixBox := @p216_l68

def p216_l81 (X : ℕ → Type*) [∀ i, MetricSpace (X i)] :=
  {U : Set (∀ i, X i) | ∃ x m, ∃ r > 0, U = p216_l68 x m r}
abbrev PrefixBoxFamily := p216_l81

lemma prefixOpen (x : ∀ i, X i) (m : ℕ) (r : ℝ) : IsOpen (p216_l68 x m r) :=
  isOpen_set_pi (finite_Iic m) fun _ _ => isOpen_ball

lemma prefixSelf (x : ∀ i, X i) (m : ℕ) {r : ℝ} (positive : 0 < r) :
    x ∈ p216_l68 x m r := fun _ _ => mem_ball_self positive

private lemma refineOpen (x : ∀ i, X i) {G : Set (∀ i, X i)}
    (opened : IsOpen G) (inside : x ∈ G) :
    ∃ m, ∃ r > 0, p216_l68 x m r ⊆ G := by
  obtain ⟨indices, U, neighborhoods, fits⟩ := isOpen_pi_iff.mp opened x inside
  have restrict (i : ℕ) : ∃ r > 0, i ∈ indices → ball (x i) r ⊆ U i := by
    by_cases used : i ∈ indices
    · obtain ⟨openU, member⟩ := neighborhoods i used
      obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp openU _ member
      exact ⟨r, positive, fun _ => contained⟩
    exact ⟨1, one_pos, fun present => (used present).elim⟩
  choose radius positive contained using restrict
  let support := insert 0 indices
  have inhabited : support.Nonempty := ⟨0, Finset.mem_insert_self ..⟩
  refine ⟨indices.sup id, support.inf' inhabited radius,
    (Finset.lt_inf'_iff _).mpr fun i _ => positive i, fun y near => fits ?_⟩
  intro i used
  exact contained i used
    (ball_subset_ball (Finset.inf'_le radius (Finset.mem_insert_of_mem used))
      (near i (Finset.le_sup (f := id) (show i ∈ indices from used))))

variable [∀ i, Nonempty (X i)] (bounded : UnitDiameters X)

theorem proposition_6_3_2 :
    letI := productMetric bounded
    definition_2_3_4 (p216_l81 X) := by
  letI := productMetric bounded
  constructor
  · rintro ⟨x, m, r, positive, equality⟩
    exact (show (p216_l68 x m r).Nonempty from ⟨x, prefixSelf x m positive⟩).ne_empty equality.symm
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨x, m, r, _, rfl⟩
      exact prefixOpen x m r
    · intro x G inside opened
      obtain ⟨m, r, positive, fits⟩ := refineOpen x opened inside
      exact ⟨_, ⟨x, m, r, positive, rfl⟩, prefixSelf x m positive, fits⟩
abbrev PrefixBoxesFormBasis := @proposition_6_3_2

def prefixTuple (m : ℕ) (x : ∀ i, X i) : ∀ i : Fin (m+1), X i.val := fun i => x i.val

def headDistance (m : ℕ) (x y : ∀ i, X i) :=
  dist (prefixTuple m x) (prefixTuple m y)

private lemma headTest {x y : ∀ i, X i} {m : ℕ} {r : ℝ} (positive : 0 < r) :
    y ∈ p216_l68 x m r ↔ headDistance m y x < r := by
  rw [headDistance, dist_pi_lt_iff positive]
  exact ⟨fun near i => near i.val (Nat.le_of_lt_succ i.isLt),
    fun near i used => near ⟨i, Nat.lt_succ_of_le used⟩⟩

theorem p217_l01 {x a b : ∀ i, X i} {m n : ℕ} {r s : ℝ} (first : 0 < r) (second : 0 < s)
    (inside : x ∈ p216_l68 a m r ∩ p216_l68 b n s) :
    let margin := min (r - headDistance m x a) (s - headDistance n x b)
    0 < margin ∧ p216_l68 x (max m n) margin ⊆ p216_l68 a m r ∩ p216_l68 b n s := by
  intro margin
  have positive : 0 < margin := lt_min (sub_pos.mpr ((headTest first).mp inside.1))
    (sub_pos.mpr ((headTest second).mp inside.2))
  refine ⟨positive, fun y near => ?_⟩
  have fits {z : ∀ i, X i} {k : ℕ} {t : ℝ} (order : k ≤ max m n)
      (bound : margin ≤ t - headDistance k x z) : y ∈ p216_l68 z k t := by
    intro i used
    have close := mem_ball.mp (near i (le_trans (show i ≤ k from used) order))
    have part : dist (x i) (z i) ≤ headDistance k x z :=
      dist_le_pi_dist (prefixTuple k x) (prefixTuple k z) ⟨i, Nat.lt_succ_of_le used⟩
    exact mem_ball.mpr ((dist_triangle _ (x i) _).trans_lt (by linarith))
  exact ⟨fits (le_max_left _ _) (min_le_left _ _), fits (le_max_right _ _) (min_le_right _ _)⟩
abbrev RefineIntersectionByMinimumMargin := @p217_l01

theorem p217_l24_counterexample :
    let margin := min ((1:ℝ) - dist (0:ℝ) 0) (2 - dist (0:ℝ) 0)
    dist (0:ℝ) 0 < margin ∧ ¬ margin + dist (0:ℝ) 0 < 1 := by norm_num
abbrev MarginCanReachOriginalRadius := p217_l24_counterexample

-- Weak middle inequality because of Errata Vasudeva-050.
theorem p217_l24_corrected {r margin distance step : ℝ}
    (slack : margin ≤ r - distance) (short : step < margin) :
    margin + distance ≤ r ∧ step + distance < r := by constructor <;> linarith
abbrev WeakMarginSufficesForStrictStep := @p217_l24_corrected

theorem remark_6_3_3 (x : ∀ i, X i) :
    letI := productMetric bounded
    definition_2_3_1 x {U | ∃ m, ∃ r > 0, U = p216_l68 x m r} := by
  constructor
  · rintro _ ⟨m, r, positive, rfl⟩
    exact ⟨prefixOpen _ _ _, prefixSelf _ _ positive⟩
  · intro G opened inside
    obtain ⟨m, r, positive, fits⟩ := refineOpen x opened inside
    exact ⟨_, ⟨m, r, positive, rfl⟩, fits⟩
abbrev CenteredPrefixLocalBasis := @remark_6_3_3

theorem proposition_6_3_4_limit (u : ℕ → ∀ i, X i) (x : ∀ i, X i) :
    letI := productMetric bounded
    Tendsto u atTop (𝓝 x) ↔ ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)) :=
  tendsto_pi_nhds
abbrev ProductLimitByCoordinates := @proposition_6_3_4_limit

theorem proposition_6_3_4_cauchy (u : ℕ → ∀ i, X i) :
    letI := productMetric bounded
    CauchySeq u ↔ ∀ i, CauchySeq (fun k => u k i) := by
  change Cauchy (map u atTop) ↔ ∀ i, Cauchy (map (fun k => u k i) atTop)
  rw [cauchy_pi_iff]
  simp only [map_map, Function.comp_def, Function.eval]
abbrev ProductCauchyByCoordinates := @proposition_6_3_4_cauchy

theorem p217_l50 (i : ℕ) :
    letI := productMetric bounded
    Continuous (p208_l27 (X := X) i) :=
  continuous_apply i
abbrev ContinuousSeriesProjection := @p217_l50

theorem p217_l58 (x : ∀ i, X i) (m : ℕ) (r : ℝ) :
    p216_l68 x m r = ⋂ i ∈ Iic m, p209_l40 i (ball (x i) r) := by
  ext y
  simp [p216_l68, Set.mem_pi, p209_l40, p208_l27]
abbrev PrefixAsIntersection := @p217_l58

theorem p218_l01 {x : ∀ i, X i} {u : ℕ → ∀ i, X i}
    (limits : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i))) (m : ℕ)
    {r : ℝ} (positive : 0 < r) : ∃ N, ∀ k ≥ N, u k ∈ p216_l68 x m r := by
  apply eventually_atTop.mp
  exact (tendsto_pi_nhds.mpr limits).eventually
    ((prefixOpen x m r).mem_nhds (prefixSelf x m positive))
abbrev EventualPrefixControl := @p218_l01

end Vasudeva.MetricSpaces.Chapter06
