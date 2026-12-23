import Tao.Analysis2.Chapter01.FormalLimits

/-! Exercise 1.4.8(c). Approximate the nth formal point by a point of X
within 1/(n+1), and take the formal limit of the approximating sequence. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology Set

variable {X : Type*} {d : X → X → ℝ}

theorem exercise_1_4_8_c (hd : MetricLaws d) : CompleteIn (formalDistance hd) := by
  intro u hu
  have hD := exercise_1_4_8_b hd
  have ha : ∀ n : ℕ, ∃ x : X, formalDistance hd (constantPoint hd x) (u n) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hcl : u n ∈ ClosureOf (formalDistance hd) (range (constantPoint hd)) := by
      rw [exercise_1_4_8_e hd]
      exact mem_univ _
    obtain ⟨y, hy, x, rfl⟩ := hcl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hy⟩
  choose a ha using ha
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, formalDistance hd (constantPoint hd (a n)) (u n) < ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    exact ⟨N, fun n hn => (ha n).trans (hN n hn)⟩
  have hca : CauchyIn d a := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
    obtain ⟨M, hM⟩ := hnear (ε / 3) (by positivity)
    refine ⟨max N M, fun j hj k hk => ?_⟩
    rw [(exercise_1_4_8_d hd _ _).2]
    have h := hD.triangle (u j) (u k) (constantPoint hd (a k))
    rw [hD.symm (u k) (constantPoint hd (a k))] at h
    linarith [hN j (by omega) k (by omega), hM j (by omega), hM k (by omega),
      hD.triangle (constantPoint hd (a j)) (u j) (constantPoint hd (a k))]
  let v : CauchyStream d := ⟨a, hca⟩
  refine ⟨formalLimit hd v, fun ε hε => ?_⟩
  obtain ⟨N, _, hN⟩ := exercise_1_4_8_f hd v _ (half_pos hε)
  obtain ⟨M, hM⟩ := hnear _ (half_pos hε)
  refine ⟨max N M, by omega, fun n hn => ?_⟩
  have hn' := hM n (by omega)
  rw [hD.symm] at hn'
  exact (hD.triangle _ (constantPoint hd (a n)) _).trans
    ((add_le_add hn'.le (hN n (by omega))).trans_eq (add_halves ε))

abbrev FormalSpaceComplete := @exercise_1_4_8_c

theorem p032_l03 (hd : MetricLaws d) (hi : ¬ CompleteIn d) :
    CompleteIn (formalDistance hd) ∧
    ClosureOf (formalDistance hd) (range (constantPoint hd)) = univ ∧
    ¬ ClosedIn (formalDistance hd) (range (constantPoint hd)) := by
  refine ⟨exercise_1_4_8_c hd, exercise_1_4_8_e hd, fun hc => hi ?_⟩
  intro u hu
  let v : CauchyStream d := ⟨u, hu⟩
  have hm : formalLimit hd v ∈ ClosureOf (formalDistance hd) (range (constantPoint hd)) := by
    rw [exercise_1_4_8_e hd]
    exact mem_univ _
  obtain ⟨x, hx⟩ := (proposition_1_2_15_b (exercise_1_4_8_b hd) _).1.mp hc hm
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN, hb⟩ := exercise_1_4_8_f hd v ε hε
  refine ⟨N, hN, fun n hn => ?_⟩
  rw [(exercise_1_4_8_d hd _ _).2, hx]
  exact hb n hn

abbrev IncompleteImageNotClosed := @p032_l03

theorem p032_l05 :
    CompleteIn RealDistance ∧
    (∀ p q : ℚ, RealDistance (p : ℝ) (q : ℝ) = dist p q) ∧
    ClosureOf RealDistance (range ((↑) : ℚ → ℝ)) = univ := by
  refine ⟨example_1_4_11.1, Rat.dist_cast, ?_⟩
  change ClosureOf dist (range ((↑) : ℚ → ℝ)) = univ
  rw [closureBridge]
  exact Rat.denseRange_cast.closure_range

abbrev RealCompletionOfRationals := p032_l05

end
end Tao.Analysis2.Chapter01
