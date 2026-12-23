import Tao.Analysis2.Chapter01.Metrics
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Example 1.1.13 (PDF 19). Shortest paths in a connected network. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

variable {X : Type*} {G : SimpleGraph X}

def hopDistance (G : SimpleGraph X) (x y : X) : ℝ := G.dist x y

theorem example_1_1_13 (hG : G.Connected) : MetricLaws (hopDistance G) := by
  unfold hopDistance
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun x => by simp, fun x y h => ?_,
    fun x y => ?_, fun x y z => ?_⟩
  · exact_mod_cast hG.pos_dist_of_ne h
  · rw [G.dist_comm]
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist y z
    have h := SimpleGraph.dist_le (p.append q)
    rw [SimpleGraph.Walk.length_append, hp, hq] at h
    exact_mod_cast h

abbrev ShortestPathMetric := @example_1_1_13

theorem p019_l33 {x y z : X} (hne : x ≠ y) (hxy : ¬G.Adj x y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) : hopDistance G x y = 2 := by
  have h := hxz.reachable.dist_triangle_left y
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxz, SimpleGraph.dist_eq_one_iff_adj.mpr hyz.symm] at h
  have hlo := (hxz.reachable.trans hyz.symm.reachable).one_lt_dist_of_ne_of_not_adj hne hxy
  have heq : G.dist x y = 2 := by omega
  simp [hopDistance, heq]

abbrev TwoHopDistance := @p019_l33

theorem p019_l37 (hG : G.Connected) (x y : X) :
    hopDistance G x y ≤ 6 ↔ ∃ p : G.Walk x y, p.length ≤ 6 := by
  unfold hopDistance
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    refine ⟨p, ?_⟩
    rw [hp]
    exact_mod_cast h
  · rintro ⟨p, hp⟩
    exact_mod_cast (SimpleGraph.dist_le p).trans hp

abbrev SixDegreesCriterion := @p019_l37

theorem p019_l39 :
    ∃ t : Bool → Bool → ℝ, (∀ x y, 0 ≤ t x y) ∧ (∀ x, t x x = 0) ∧
      (∀ x y, x ≠ y → 0 < t x y) ∧ ¬ (∀ x y, t x y = t y x) ∧
      ∀ x y z, t x z ≤ t x y + t y z :=
  exercise_1_1_3_c

abbrev AsymmetricTravelTimes := p019_l39

end
end Tao.Analysis2.Chapter01
