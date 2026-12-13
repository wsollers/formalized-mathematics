import Abbott.UnderstandingAnalysis.Chapter06.Logarithm

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}


theorem exercise_6_5_2_a : ∃ u, ∀ x, Converges u x :=
  ⟨0,fun _ => convergesOfSum (by simp)⟩
abbrev EntireSeries := @exercise_6_5_2_a

theorem exercise_6_5_2_b (u : ℕ → ℝ) : Converges u 0 :=
  convergesOfSum (summable_of_ne_finset_zero (s := {0}) (by simp_all))
abbrev AlwaysAtCenter := @exercise_6_5_2_b

theorem exercise_6_5_2_c : ∃ u, (∀ x : ℝ, |x| ≤ 1 → Summable (fun n : ℕ => |u n*x^n|)) ∧
    ∀ x, Converges u x → |x| ≤ 1 := by
  let w (n : ℕ) : ℝ := 1/(n+1:ℝ)^2
  have hw : Summable w := by
    simpa [w] using (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
      hasSum_zeta_two.summable
  refine ⟨w,fun y hy => Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hw,fun y h => ?_⟩
  · have p : 0 ≤ w n := by unfold w; positivity
    rw [abs_mul,abs_pow,abs_of_nonneg p]
    exact mul_le_of_le_one_right p (pow_le_one₀ (abs_nonneg _) hy)
  by_contra! e
  obtain ⟨z,hz,zy⟩ := exists_between e
  have zp : 0 < z := by linarith
  have t := (theorem_6_5_1 h (by rwa [abs_of_pos zp] : |z| < |y|)).tendsto_atTop_zero
  have q := (tendsto_pow_const_div_const_pow_of_one_lt 2 hz).add
    (((tendsto_pow_const_div_const_pow_of_one_lt 1 hz).const_mul 2).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hz))
  have k : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    have s := t.mul q
    rw [zero_mul] at s
    apply s.congr
    intro n
    rw [abs_of_pos (by unfold w; positivity : 0 < w n*z^n)]
    unfold w
    field_simp; ring
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds k)
abbrev ClosedRadius := @exercise_6_5_2_c

theorem exercise_6_5_2_d : Summable (fun n => |u n*(-1:ℝ)^n|) ↔ Summable (fun n => |u n*(1:ℝ)^n|) := by
  simp [abs_mul,abs_pow]
abbrev EqualEndpointNorms := @exercise_6_5_2_d

noncomputable def evenTerms (u : ℕ → ℝ) (n : ℕ) := if n%2 = 0 then u (n/2) else 0
theorem evenPrefix (n : ℕ) : partialSum (powers (evenTerms u)) n x =
    ∑ i ∈ Finset.range ((n+1)/2), u i*(x^2)^i := by
  unfold partialSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,powers,evenTerms]
    split
    · rw [show (n+1+1)/2 = (n+1)/2+1 by omega,Finset.sum_range_succ,
        show (n+1)/2 = n/2 by omega,← pow_mul,show 2*(n/2) = n by omega]
    · rw [show (n+1+1)/2 = (n+1)/2 by omega,zero_mul,add_zero]

theorem exercise_6_5_2_e (h : |x| = 1) : Converges (evenTerms altH) x ∧
    ¬ Summable (fun n => |evenTerms altH n*x^n|) := by
  have p : x^2 = 1 := by rw [← sq_abs,h,one_pow]
  constructor
  · have t : Tendsto (fun n : ℕ => (n+1)/2) atTop atTop :=
      tendsto_atTop.2 fun b => (eventually_ge_atTop (2*b)).mono fun n hn => by omega
    simpa only [Converges,evenPrefix,p,one_pow,mul_one,Function.comp_def] using
      (exercise_6_6_4.comp t).cauchySeq
  intro s
  apply harmonicFailure
  have d := s.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro i j e; dsimp at e; omega)
  simpa [Function.comp_def,abs_mul,abs_pow,h,evenTerms,altAbs] using d
abbrev TwoConditionalEndpoints := @exercise_6_5_2_e

end Abbott.UnderstandingAnalysis.Chapter06
