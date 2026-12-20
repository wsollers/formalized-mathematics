import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter04.UniformContinuity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology Chapter04
variable {M : Type*} [PseudoMetricSpace M]

def SmallPairs (left right : ℕ → M) :=
  (∀ n, 0 < dist (left n) (right n)) ∧ Tendsto (fun n => dist (left n) (right n)) atTop (𝓝 0)

private theorem tail_gap {terms : ℕ → M} (escapes : ¬ ∃ x, NetCluster terms x) (x : M) :
    ∃ r > 0, ∀ᶠ n in atTop, r ≤ dist (terms n) x := by
  have misses : ¬ NetCluster terms x := fun cluster => escapes ⟨x, cluster⟩
  rw [lemma_7_1_1] at misses
  push Not at misses
  obtain ⟨U, near, outside⟩ := misses
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.1 near
  exact ⟨r, positive, outside.mono fun n absent => le_of_not_gt fun close => absent (inside close)⟩

private theorem closure_of_escaping {terms : ℕ → M} (escapes : ¬ ∃ x, NetCluster terms x)
    {indices : Set ℕ} {x : M} (adherent : x ∈ closure (terms '' indices)) :
    ∃ n ∈ indices, dist (terms n) x = 0 := by
  obtain ⟨r, positive, far⟩ := tail_gap escapes x
  obtain ⟨start, later⟩ := eventually_atTop.1 far
  let initial := indices ∩ Iio start
  have compact := (((finite_Iio start).inter_of_right indices).image terms).isCompact
  have member : x ∈ closure (terms '' initial) := by
    apply Metric.mem_closure_iff.2
    intro ε small
    obtain ⟨_, ⟨n, selected, rfl⟩, close⟩ :=
      Metric.mem_closure_iff.1 adherent _ (lt_min positive small)
    have early : n < start := by
      by_contra! late
      exact (later n late).not_gt (by rw [dist_comm]; exact (lt_min_iff.1 close).1)
    exact ⟨_, ⟨n, ⟨selected, early⟩, rfl⟩, (lt_min_iff.1 close).2⟩
  rw [compact.closure_eq_nhdsKer] at member
  obtain ⟨_, ⟨n, chosen, rfl⟩, relation⟩ := mem_nhdsKer_iff_specializes.1 member
  exact ⟨n, chosen.1, Metric.inseparable_iff.1 relation.inseparable.symm⟩

theorem problem_7_1_117 : USemimetric M ↔
    ∀ left right : ℕ → M, SmallPairs left right → ∃ x, NetCluster left x := by
  constructor
  · intro separated left right pairs
    by_contra escapes
    have other : ¬ ∃ x, NetCluster right x := by
      rintro ⟨point, cluster⟩
      obtain ⟨r, positive, far⟩ := tail_gap escapes point
      obtain ⟨n, close, lower, upper⟩ := (((lemma_7_1_1 right).1 cluster _
        (Metric.ball_mem_nhds point (half_pos positive))).and_eventually
        (far.and (pairs.2.eventually (gt_mem_nhds (half_pos positive))))).exists
      rw [Metric.mem_ball] at close
      linarith [dist_triangle (left n) (right n) point]
    let later := fun m n => m < n ∧ 0 < dist (left m) (right n) ∧ 0 < dist (left n) (right m)
    have chooseNext (used : Finset ℕ) (_ : ∀ n ∈ used, True) :
        ∃ n, True ∧ ∀ m ∈ used, later m n := by
      have eventual : ∀ᶠ n in atTop, ∀ m ∈ used, later m n := by
        apply (eventually_all_finset used).2
        intro m _
        obtain ⟨_, positive, far⟩ := tail_gap escapes (right m)
        obtain ⟨_, positive', far'⟩ := tail_gap other (left m)
        filter_upwards [eventually_gt_atTop m, far, far'] with n larger lower lower'
        exact ⟨larger, by rw [dist_comm]; exact positive'.trans_le lower', positive.trans_le lower⟩
      exact eventual.exists.imp fun _ property => ⟨trivial, property⟩
    obtain ⟨indices, _, ordered⟩ :=
      exists_seq_of_forall_finset_exists (fun _ => True) later chooseNext
    have increasing : StrictMono indices := fun i j earlier => (ordered i j earlier).1
    apply separated (closure (left '' range indices)) (closure (right '' range indices))
      isClosed_closure isClosed_closure
    · apply disjoint_left.2
      intro x first second
      obtain ⟨_, ⟨i, rfl⟩, zero⟩ := closure_of_escaping escapes first
      obtain ⟨_, ⟨j, rfl⟩, zero'⟩ := closure_of_escaping other second
      have positive : 0 < dist (left (indices i)) (right (indices j)) := by
        rcases lt_trichotomy i j with less | rfl | greater
        · exact (ordered i j less).2.1
        · exact pairs.1 _
        · exact (ordered j i greater).2.2
      linarith [dist_triangle_right (left (indices i)) (right (indices j)) x]
    · intro ε positive
      obtain ⟨n, close⟩ := ((pairs.2.comp increasing.tendsto_atTop).eventually
        (gt_mem_nhds positive)).exists
      exact ⟨_, subset_closure (mem_image_of_mem left (mem_range_self (f := indices) n)),
        _, subset_closure (mem_image_of_mem right (mem_range_self (f := indices) n)), close⟩
  intro clusters A B closedA closedB apart gap
  choose left memberA right memberB close using fun n : ℕ => gap (1 / (n+1 : ℝ)) (by positivity)
  have positive (n : ℕ) : 0 < dist (left n) (right n) := by
    by_contra! zero
    have adherent : left n ∈ closure B := Metric.mem_closure_iff.2 fun _ small =>
      ⟨_, memberB n, zero.trans_lt small⟩
    rw [closedB.closure_eq] at adherent
    exact disjoint_left.1 apart (memberA n) adherent
  have limit := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (positive n).le) (fun n => (close n).le)
  obtain ⟨point, cluster⟩ := clusters left right ⟨positive, limit⟩
  obtain ⟨indices, increasing, converges⟩ := MapClusterPt.tendsto_subseq cluster
  have other : Tendsto (right ∘ indices) atTop (𝓝 point) := by
    apply Metric.tendsto_nhds.2
    intro ε small
    filter_upwards [Metric.tendsto_nhds.1 converges _ (half_pos small),
      (limit.comp increasing.tendsto_atTop).eventually (gt_mem_nhds (half_pos small))] with n a b
    simp only [Function.comp_apply] at a b ⊢
    linarith [dist_triangle_left (right (indices n)) point (left (indices n)),
      dist_comm point (left (indices n)), dist_comm (right (indices n)) (left (indices n))]
  exact disjoint_left.1 apart (closedA.mem_of_tendsto converges (.of_forall fun n => memberA _))
    (closedB.mem_of_tendsto other (.of_forall fun n => memberB _))
abbrev SmallPairClusterCriterion := @problem_7_1_117

theorem p146_l64 (none : ∀ left right : ℕ → M, ¬ SmallPairs left right) : USemimetric M :=
  problem_7_1_117.2 fun left right pairs => (none left right pairs).elim
abbrev NoSmallPairsSuffices := @p146_l64

theorem p146_l65 (discrete : ∀ x y : M, x ≠ y → dist x y = 1) : USemimetric M := by
  apply p146_l64
  intro left right pairs
  obtain ⟨n, small⟩ := (pairs.2.eventually (gt_mem_nhds zero_lt_one)).exists
  have different : left n ≠ right n := by
    intro same
    simpa [same] using pairs.1 n
  exact small.ne (discrete _ _ different)
abbrev DiscreteDistanceIsUSemimetric := @p146_l65

end Wilansky.TopologyForAnalysis.Chapter07
