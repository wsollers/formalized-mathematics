import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.MovingPeak

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

theorem exercise_7_1 [NormedAddCommGroup Y] {u : ℕ → X → Y} {f : X → Y}
    (H : ∀ n, ∃ M : ℝ, ∀ x, ‖u n x‖ < M) (T : TendstoUniformly u f atTop) :
    UniformlyBoundedSequence u := uniform_boundedness H T
noncomputable abbrev UniformBoundedness := @exercise_7_1

variable {𝕜 : Type*} [NormedRing 𝕜] {u v : ℕ → X → 𝕜} {f g : X → 𝕜}

theorem exercise_7_2 (U : TendstoUniformly u f atTop) (V : TendstoUniformly v g atTop) :
    TendstoUniformly (fun n x => u n x + v n x) (fun x => f x + g x) atTop :=
  U.add V
noncomputable abbrev UniformOperations := @exercise_7_2

theorem exercise_7_2_product (U : TendstoUniformly u f atTop) (V : TendstoUniformly v g atTop)
    (H : ∀ n, ∃ M : ℝ, ∀ x, ‖u n x‖ < M) (K : ∀ n, ∃ M : ℝ, ∀ x, ‖v n x‖ < M) :
    TendstoUniformly (fun n x => u n x * v n x) (fun x => f x * g x) atTop := by
  obtain ⟨M,B⟩ := exercise_7_1 H U
  obtain ⟨L,D⟩ := exercise_7_1 K V
  have R (x) : ‖f x‖ ≤ M := le_of_tendsto (U.tendsto_at x).norm
    (Eventually.of_forall fun n => (B n x).le)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  obtain ⟨δ,p,Q⟩ := Chapter06.helper_budget (M+L) he
  filter_upwards [Metric.tendstoUniformly_iff.mp U _ p,
    Metric.tendstoUniformly_iff.mp V _ p] with n A C x
  have i := A x
  have j := C x
  rw [dist_eq_norm] at i j ⊢
  rw [show f x*g x-u n x*v n x = f x*(g x-v n x)+(f x-u n x)*v n x by
    rw [mul_sub,sub_mul]; abel]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_lt
  have W := mul_le_mul (R x) j.le (norm_nonneg _) ((norm_nonneg _).trans (R x))
  have Z := mul_le_mul i.le (D n x).le (norm_nonneg _) p.le
  linarith
noncomputable abbrev UniformProductsOfBoundedSequences := @exercise_7_2_product

theorem exercise_7_3 :
    ∃ u v : ℕ → ℝ → ℝ, TendstoUniformly u id atTop ∧
      TendstoUniformly v (fun _ => 0) atTop ∧
      PointwiseLimit (fun n x => u n x*v n x) (fun _ => 0) univ ∧
      ¬TendstoUniformly (fun n x => u n x*v n x) (fun _ => 0) atTop := by
  let v := fun (n : ℕ) (_ : ℝ) => 1/((n:ℝ)+1)
  have T : TendstoUniformly v (fun _ => 0) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    obtain ⟨N,p⟩ := exists_nat_one_div_lt he
    filter_upwards [eventually_ge_atTop N] with n hn x
    unfold v
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 1/((n:ℝ)+1))]
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt p
  refine ⟨fun _ => id,v,Metric.tendstoUniformly_iff.mpr (by intro ε he; simp [he]),T,fun x _ => ?_,?_⟩
  · simpa using (T.tendsto_at x).const_mul x
  intro H
  obtain ⟨n,h⟩ := (Metric.tendstoUniformly_iff.mp H 1 zero_lt_one).exists
  have L := h (n+1)
  simp only [v,id_eq,mul_one_div_cancel (by positivity : (n:ℝ)+1 ≠ 0)] at L
  norm_num [Real.dist_eq] at L
noncomputable abbrev ProductCounterexample := @exercise_7_3

theorem helper_uniform_terms [NormedAddCommGroup Y] {u : ℕ → X → Y} {f : X → Y}
    (T : UniformSeries u f s) :
    TendstoUniformlyOn u (fun _ => 0) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨N,R⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp T _ (half_pos he))
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  have L := (dist_triangle_left _ _ (f x)).trans_lt
    ((add_lt_add (R n hn x hx) (R (n+1) (by omega) x hx)).trans_eq (add_halves ε))
  simpa [Finset.sum_range_succ,dist_eq_norm] using L
noncomputable abbrev UniformSeriesTermsVanish := @helper_uniform_terms

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
