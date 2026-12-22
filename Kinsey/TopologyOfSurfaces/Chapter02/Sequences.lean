import Kinsey.TopologyOfSurfaces.Chapter02.PlaneSets
import Mathlib.Topology.Bases
import Mathlib.Tactic.Choose

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric Filter
open scoped Topology
noncomputable section

variable {X : Type*} [MetricSpace X]

abbrev p020_l20 (A : Set X) := ℕ → A
abbrev PointSequence := @p020_l20

theorem definition_2_10 (u : ℕ → X) (x : X) :
    MapClusterPt x atTop u ↔ ∀ r > 0, {n | u n ∈ ball x r}.Infinite := by
  simp only [Metric.nhds_basis_ball.mapClusterPt_iff_frequently,
    Nat.frequently_atTop_iff_infinite]
abbrev SequenceLimitPoint := @definition_2_10

private theorem clusterPair {u : ℕ → X} {a b : X}
    (ha : Tendsto (fun n => u (2*n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => u (2*n+1)) atTop (𝓝 b)) (x : X) :
    MapClusterPt x atTop u ↔ x = a ∨ x = b := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨U, V, hu, hv, hd⟩ := t2_separation_nhds hn.1
    obtain ⟨W, Z, hw, hz, hk⟩ := t2_separation_nhds hn.2
    obtain ⟨i, hi⟩ := eventually_atTop.1 (ha.eventually_mem hv)
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hb.eventually_mem hz)
    obtain ⟨m, hm, hm'⟩ := frequently_atTop.1
      (mapClusterPt_iff_frequently.mp h _ (inter_mem hu hw)) (2 * (i + j))
    have h₀ := disjoint_left.mp hd hm'.1
    have h₁ := disjoint_left.mp hk hm'.2
    by_cases he : m % 2 = 0
    · exact h₀ (by simpa only [show 2 * (m / 2) = m by omega] using hi (m/2) (by omega))
    · exact h₁ (by simpa only [show 2 * (m / 2) + 1 = m by omega] using hj (m/2) (by omega))
  · rintro (rfl | rfl)
    · exact MapClusterPt.of_comp (φ := fun n : ℕ => 2*n)
        (tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono fun n hn => by omega)
        ha.mapClusterPt
    · exact MapClusterPt.of_comp (φ := fun n : ℕ => 2*n+1)
        (tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono fun n hn => by omega)
        hb.mapClusterPt

def signs (n : ℕ) : ℝ := (-1) ^ (n+1)

theorem p020_l25 : range signs = {(-1 : ℝ), 1} ∧
    {x | MapClusterPt x atTop signs} = {(-1 : ℝ), 1} ∧
    closure (range signs) = {(-1 : ℝ), 1} := by
  have he (n : ℕ) : signs (2*n) = -1 := by simp [signs, pow_succ, pow_mul]
  have ho (n : ℕ) : signs (2*n+1) = 1 := by simp [signs, pow_succ, pow_mul]
  have hr : range signs = {(-1 : ℝ), 1} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      by_cases h : n % 2 = 0
      · exact Or.inl (by simpa only [show 2*(n/2) = n by omega] using he (n/2))
      · exact Or.inr (mem_singleton_iff.mpr (by
          simpa only [show 2*(n/2)+1 = n by omega] using ho (n/2)))
    · rintro (rfl | hx)
      · exact ⟨0, he 0⟩
      · exact ⟨1, (ho 0).trans (mem_singleton_iff.mp hx).symm⟩
  have hc : IsClosed ({(-1 : ℝ), 1} : Set ℝ) := (Set.Finite.insert _ (finite_singleton _)).isClosed
  refine ⟨hr, ?_, by rw [hr, hc.closure_eq]⟩
  ext x
  exact clusterPair (u := signs) (a := -1) (b := 1)
    (by simp only [he]; exact tendsto_const_nhds)
    (by simp only [ho]; exact tendsto_const_nhds) x
abbrev AlternatingSigns := p020_l25

def repeats (n : ℕ) : ℝ := if n % 2 = 0 then 1 else reciprocal (n / 2 + 1)

theorem p020_l29 : range repeats = range reciprocal ∧
    {x | MapClusterPt x atTop repeats} = {(1 : ℝ), 0} := by
  have he (n : ℕ) : repeats (2*n) = 1 := if_pos (by omega)
  have ho (n : ℕ) : repeats (2*n+1) = reciprocal (n+1) := by
    unfold repeats
    rw [if_neg (by omega), show (2*n+1)/2 = n by omega]
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨n,rfl⟩
      unfold repeats
      split
      · exact ⟨0, by simp [reciprocal]⟩
      · exact mem_range_self _
    · rintro _ ⟨n,rfl⟩
      cases n with
      | zero => exact ⟨0, by simp [repeats, reciprocal]⟩
      | succ n => exact ⟨_, ho n⟩
  · ext x
    exact clusterPair (u := repeats) (a := 1) (b := 0)
      (by simp only [he]; exact tendsto_const_nhds)
      (by simp only [ho]; exact reciprocalLimit.comp (tendsto_add_atTop_nat 1)) x
abbrev InterspersedOnes := p020_l29

theorem p021_l03 : closure (range reciprocal) = insert 0 (range reciprocal) :=
  closeTrace reciprocalLimit
abbrev ReciprocalClosure := p021_l03

def shrinks (u : ℕ → X) (x : X) := ∀ n, u n ∈ ball x (reciprocal n)

theorem p021_l16 (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ N, ball x (reciprocal N) ⊆ ball x r ∧
      ∀ n ≥ N, ball x (reciprocal n) ⊆ ball x (reciprocal N) := by
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N,ball_subset_ball hN.le,fun n hn => ball_subset_ball ?_⟩
  unfold reciprocal
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
abbrev NestedReciprocalDiscs := @p021_l16

private theorem converges {u : ℕ → X} {x : X} (h : shrinks u x) : Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (reciprocalLimit.eventually (gt_mem_nhds hε)).mono fun n hn =>
    lt_trans (mem_ball.mp (h n)) hn

theorem theorem_2_11 {A : Set X} {x : X} (h : definition_2_2_3 A x) :
    ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ shrinks u x ∧ MapClusterPt x atTop u := by
  have k (n : ℕ) := h (reciprocal n) (by unfold reciprocal; positivity)
  choose u hu using k
  have hs : shrinks u x := fun n => (hu n).1
  exact ⟨u, fun n => (hu n).2, hs, (converges hs).mapClusterPt⟩
abbrev SequenceWitness := @theorem_2_11

theorem exercise_2_17 {u : ℕ → X} {x : X} (h : shrinks u x) (y : X) :
    MapClusterPt y atTop u ↔ y = x := by
  constructor
  · intro hy
    obtain ⟨φ, hφ, ht⟩ := hy.tendsto_subseq
    exact tendsto_nhds_unique ht ((converges h).comp hφ.tendsto_atTop)
  · rintro rfl
    exact (converges h).mapClusterPt
abbrev UniqueShrinkingDiscCluster := @exercise_2_17

theorem theorem_2_12 {A : Set X} {u : ℕ → X} {x : X}
    (hu : ∀ n, u n ∈ A) (hx : MapClusterPt x atTop u) : definition_2_2_3 A x := by
  intro r hr
  obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.mp hx _ (ball_mem_nhds x hr)).exists
  exact ⟨u n, hn, hu n⟩
abbrev ClusterInAdherence := @theorem_2_12

theorem exercise_2_18 {A : Set X} {u : ℕ → X} {x : X}
    (hu : ∀ n, u n ∈ A) (hx : MapClusterPt x atTop u) : x ∈ closure A := by
  rw [exercise_2_2]
  exact theorem_2_12 hu hx
abbrev ClusterInClosure := @exercise_2_18

theorem p021_l29 : (1/4 : ℝ) ∈ closure (range repeats) ∧
    ¬ MapClusterPt (1/4) atTop repeats ∧
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ range repeats) ∧ MapClusterPt (1/4) atTop u := by
  have h : (1/4 : ℝ) ∈ range repeats := by
    rw [p020_l29.1]
    exact ⟨3, by norm_num [reciprocal]⟩
  refine ⟨subset_closure h, fun hc => ?_, fun _ => 1/4, fun _ => h, tendsto_const_nhds.mapClusterPt⟩
  have he : (1/4 : ℝ) ∈ ({1, 0} : Set ℝ) := by rw [← p020_l29.2]; exact hc
  norm_num at he
abbrev QuarterDistinguishesLimits := p021_l29

end
end Kinsey.TopologyOfSurfaces.Chapter02
