import Wilansky.TopologyForAnalysis.Chapter09.Transfers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology Chapter02 Chapter07
variable {X : Type*} [PseudoMetricSpace X]

-- Charge for a shortcut through a missing point. Its cost is positive at
-- every old point, but tends to zero along an escaping sequence.
private theorem escapeCost {u : ℕ → X} (escapes : ∀ x, ¬ MapClusterPt x atTop u) :
    ∃ cost : X → ℝ, (∀ x, 0 < cost x) ∧
      (∀ x y, cost x ≤ cost y + dist x y) ∧ Tendsto (cost ∘ u) atTop (𝓝 0) := by
  let toll (n : ℕ) := 1 / ((n:ℝ) + 1)
  let price (x : X) (n : ℕ) := dist x (u n) + toll n
  let cost (x : X) := ⨅ n, price x n
  have pos (n : ℕ) : 0 < toll n := by unfold toll; positivity
  have lower (x : X) : BddBelow (range (price x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact add_nonneg dist_nonneg (pos n).le
  have positive (x : X) : 0 < cost x := by
    have outside := mt mapClusterPt_atTop_iff_forall_mem_closure.mpr (escapes x)
    obtain ⟨k, missing⟩ := not_forall.mp outside
    rw [Metric.mem_closure_iff] at missing
    push Not at missing
    obtain ⟨r, above, far⟩ := missing
    apply lt_of_lt_of_le (lt_min above (pos k))
    apply le_ciInf
    intro n
    rcases le_total k n with after | before
    · exact (min_le_left _ _).trans ((far _ ⟨n, after, rfl⟩).trans
        (le_add_of_nonneg_right (pos n).le))
    · have decreases : toll k ≤ toll n := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right before 1)
      exact (min_le_right _ _).trans (decreases.trans (le_add_of_nonneg_left dist_nonneg))
  refine ⟨cost, positive, ?_, ?_⟩
  · intro x y
    apply sub_le_iff_le_add.mp
    unfold cost
    exact le_ciInf fun n => by
      have bound : cost x ≤ price x n := ciInf_le (lower x) n
      unfold price at bound ⊢
      linarith [dist_triangle x y (u n)]
  · have vanishes : Tendsto toll atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanishes
      (fun n => (positive (u n)).le)
    intro n
    simpa only [price, dist_self, zero_add] using (ciInf_le (lower (u n)) n)

theorem problem_9_1_202 (noncompact : ¬ CompactSpace X) :
    ∃ d : X → X → ℝ, ∃ valid : IsSemimetric d, EquivalentDistances dist d ∧
      (letI := asSpace valid; ¬ CompleteSpace X) := by
  have failure := mt (theorem_7_2_1 (M := X)).1.mpr noncompact
  rw [theorem_7_1_2_ii] at failure
  push Not at failure
  obtain ⟨u, escapes⟩ := failure
  obtain ⟨cost, positive, lipschitz, vanishes⟩ := escapeCost escapes
  let d (x y : X) := min (dist x y) (cost x + cost y)
  have law : IsSemimetric d := by
    refine ⟨fun x y => le_min dist_nonneg (add_pos (positive x) (positive y)).le,
      fun x y => by simp [d, dist_comm x y, add_comm (cost x) (cost y)],
      fun x => by simp [d, (add_pos (positive x) (positive x)).le], ?_⟩
    intro x y z
    unfold d
    have direct := min_le_left (dist x z) (cost x + cost z)
    have shortcut := min_le_right (dist x z) (cost x + cost z)
    have right := lipschitz z y
    rw [dist_comm z y] at right
    rcases le_total (dist x y) (cost x + cost y) with left | left
    · rw [min_eq_left left]
      rcases le_total (dist y z) (cost y + cost z) with last | last
      · rw [min_eq_left last]; exact direct.trans (dist_triangle x y z)
      · rw [min_eq_right last]; linarith [lipschitz x y]
    · rw [min_eq_right left]
      rcases le_total (dist y z) (cost y + cost z) with last | last
      · rw [min_eq_left last]; linarith
      · rw [min_eq_right last]; linarith [positive y]
  have same : EquivalentDistances dist d := by
    apply TopologicalSpace.ext_iff.mpr
    intro U
    constructor
    · intro opened x member
      obtain ⟨r, above, inside⟩ := opened x member
      refine ⟨min r (cost x), lt_min above (positive x), fun y close => inside y ?_⟩
      rcases min_lt_iff.mp close with direct | detour
      · exact direct.trans_le (min_le_left _ _)
      · exact ((not_lt_of_ge (le_add_of_nonneg_left (positive y).le))
          (detour.trans_le (min_le_right _ _))).elim
    · intro opened x member
      obtain ⟨r, above, inside⟩ := opened x member
      exact ⟨r, above, fun y near => inside y ((min_le_left _ _).trans_lt near)⟩
  have difference (x y : X) : cost x - cost y ≤ d x y :=
    le_min (by linarith [lipschitz x y]) (by linarith [positive y])
  have via (x y : X) : d x y ≤ cost x + cost y := min_le_right _ _
  refine ⟨d, law, same, ?_⟩
  letI := asSpace law
  intro complete
  have small : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε above
    obtain ⟨k, tail⟩ := eventually_atTop.mp (vanishes.eventually (gt_mem_nhds (half_pos above)))
    refine ⟨k, fun i hi j hj => lt_of_le_of_lt (via _ _) ?_⟩
    exact (add_lt_add (tail i hi) (tail j hj)).trans_eq (add_halves ε)
  obtain ⟨x, limit⟩ := cauchySeq_tendsto_of_complete small
  have bound := half_pos (positive x)
  obtain ⟨n, cheap, close⟩ := ((vanishes.eventually (gt_mem_nhds bound)).and
    (Metric.tendsto_nhds.mp limit _ bound)).exists
  change cost (u n) < cost x / 2 at cheap
  change d (u n) x < cost x / 2 at close
  linarith [difference x (u n), law.symmetric x (u n)]
abbrev NoncompactSemimetricAdmitsIncompleteDistance := @problem_9_1_202

end Wilansky.TopologyForAnalysis.Chapter09
