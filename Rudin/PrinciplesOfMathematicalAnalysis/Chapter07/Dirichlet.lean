import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.SummationByParts

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

theorem exercise_7_11 {u : ℕ → X → ℂ} {v : ℕ → X → ℝ} {M : ℝ}
    (p : 0 ≤ M) (B : ∀ n x, x ∈ s → ‖∑ i ∈ Finset.range n, u i x‖ ≤ M)
    (T : TendstoUniformlyOn v (fun _ => 0) atTop s)
    (A : ∀ x ∈ s, Antitone (fun n => v n x)) :
    ∃ f, UniformSeries (fun n x => (v n x:ℂ)*u n x) f s := by
  apply theorem_7_8.mpr
  intro ε he
  obtain ⟨δ,d,h⟩ := Chapter06.helper_budget (2*M) he
  obtain ⟨N,R⟩ := definition_7_7.mp T δ d
  let S := fun n x => ∑ i ∈ Finset.range n, (v i x:ℂ)*u i x
  have K (x) (hx : x ∈ s) (m n : ℕ) (hm : N ≤ m) (l : m ≤ n) :
      dist (S n x) (S m x) ≤ ε := by
    rcases l.eq_or_lt with e|e
    · rw [e,dist_self]; exact he.le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le m |>.trans_lt e))
    have P (i) : 0 ≤ v i x := le_of_tendsto (T.tendsto_at hx)
      ((eventually_ge_atTop i).mono fun k hk => A x hx hk)
    have U := R m hm x hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (P _)] at U
    unfold S
    rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ e.le]
    exact (Chapter03.theorem_3_42_tail_bound (fun i => u i x) (fun i => v i x)
      M p (fun n => B n x hx) P (A x hx) m j (by omega)).trans
      ((mul_le_mul_of_nonneg_left U (by positivity)).trans (by linarith))
  refine ⟨N,fun n hn m hm x hx => ?_⟩
  rcases le_total m n with l|l
  · exact K x hx m n hm l
  rw [dist_comm]; exact K x hx n m hn l
noncomputable abbrev UniformDirichlet := @exercise_7_11

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
