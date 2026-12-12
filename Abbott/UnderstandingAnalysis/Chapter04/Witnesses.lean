import Abbott.UnderstandingAnalysis.Chapter04.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

variable {f g : ℝ → ℝ} {L M c : ℝ} {A : Set ℝ}

theorem theorem_P131L010 (hf : Tendsto f (𝓝[A] c) (𝓝 L)) (hg : Tendsto g (𝓝[A] c) (𝓝 M))
    {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ x ∈ A, |x-c| < δ → |f x*g x-L*M| < ε := by
  let B := |L|+|M|+1
  have hb : 0 < B := by unfold B; positivity
  let r := min 1 (ε/B)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨d,hd,u⟩ := (exercise_4_2_10_a _ _ _ _).mp hf r hr
  obtain ⟨e,he',v⟩ := (exercise_4_2_10_a _ _ _ _).mp hg r hr
  refine ⟨_,lt_min hd he',fun x hx h => ?_⟩
  have a := u hx (lt_min_iff.mp h).1
  have b := v hx (lt_min_iff.mp h).2
  have hb' : |g x| < |M|+1 := by
    linarith [show r ≤ 1 from min_le_left _ _,abs_sub_abs_le_abs_sub (g x) M]
  calc
    _ = |(f x-L)*g x + L*(g x-M)| := by ring_nf
    _ ≤ |(f x-L)*g x| + |L*(g x-M)| := abs_add_le _ _
    _ < r*(|M|+1) + |L| * r := by
      rw [abs_mul,abs_mul]
      exact add_lt_add_of_lt_of_le ((mul_le_mul_of_nonneg_left hb'.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right a (by positivity)))
        (mul_le_mul_of_nonneg_left b.le (abs_nonneg _))
    _ = r*B := by unfold B; ring
    _ ≤ ε := (le_div_iff₀ hb).mp (min_le_right _ _)
abbrev DirectProductEstimate := @theorem_P131L010

theorem separatedGrowth (h : ∀ x d : ℝ, 1 ≤ x → 0 < d → x*d ≤ f (x+d)-f x) :
    ∃ u v : ℕ → ℝ, (∀ n, 1 ≤ dist (f (u n)) (f (v n))) ∧
      Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) := by
  let u := fun n : ℕ => (n:ℝ)+1
  refine ⟨u,fun n => u n+1/u n,fun n => ?_,?_⟩
  · have h1 : 1 ≤ u n := by unfold u; simp
    have hp : 0 < u n := by linarith
    rw [dist_comm,Real.dist_eq]
    have ht := h _ _ h1 (one_div_pos.mpr hp)
    rw [mul_one_div_cancel hp.ne'] at ht
    exact ht.trans (le_abs_self _)
  · have eq (n : ℕ) : dist (u n) (u n+1/u n) = 1/u n := by
      rw [dist_comm,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by unfold u; positivity)]
    simp_rw [eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem theorem_P144L006 : ∃ u v : ℕ → ℝ, (∀ n, 1 ≤ dist (u n ^ 2) (v n ^ 2)) ∧
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) :=
  separatedGrowth (f := fun x => x^2) (by intro x d hx hd; nlinarith)
abbrev SquareWitnesses := @theorem_P144L006

theorem theorem_P145L010 : ¬ UniformContinuousOn (fun x : ℝ => x^3) univ := by
  obtain ⟨u,v,h,t⟩ := separatedGrowth (f := fun x => x^3) (by
    intro x d hx hd
    have : 0 ≤ x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) hd.le,
      show 0 ≤ x*d^2 by positivity,show 0 ≤ d^3 by positivity,show 0 ≤ x*d by positivity])
  exact theorem_4_4_5.mpr ⟨1,one_pos,u,v,fun n => ⟨trivial,trivial,h n⟩,t⟩
abbrev CubeSequentialProof := @theorem_P145L010

end Abbott.UnderstandingAnalysis.Chapter04
