import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Operations

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

def exercise_7_4_term (n : ℕ) (x : ℝ) := 1/(1+((n:ℝ)+1)^2*x)
noncomputable abbrev ReciprocalQuadraticTerm := @exercise_7_4_term

theorem helper_rational_tail {δ : ℝ} (h : 0 < δ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ᶠ n in atTop, ∀ x : ℝ, δ ≤ |x| →
      ‖ReciprocalQuadraticTerm n x‖ ≤ M n := by
  have S : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine ⟨_,S.mul_left (2/δ),?_⟩
  have T : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*δ) atTop atTop :=
    (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ (n+1:ℝ)^2 by nlinarith)
      tendsto_natCast_atTop_atTop).atTop_mul_const h
  filter_upwards [T.eventually (eventually_ge_atTop 2)] with n hn x hx
  let a := ((n:ℝ)+1)^2
  have P : 0 < a := by unfold a; positivity
  have R : a*δ ≤ |a*x| := by rw [abs_mul,abs_of_pos P]; gcongr
  have U : |a*x| ≤ |1+a*x|+1 := by simpa using abs_sub (1+a*x) 1
  change 2 ≤ a*δ at hn
  have V : 0 < |1+a*x| := by linarith
  change ‖1/(1+a*x)‖ ≤ 2/δ*(1/a)
  rw [Real.norm_eq_abs,abs_div,abs_one]
  field_simp
  linarith
noncomputable abbrev SummableMajorantAwayFromZero := @helper_rational_tail

theorem exercise_7_4 (D : ∀ n : ℕ, 1+((n:ℝ)+1)^2*x ≠ 0) :
    Summable (fun n => |ReciprocalQuadraticTerm n x|) ↔ x ≠ 0 := by
  constructor
  · rintro H rfl
    have T := H.tendsto_atTop_zero
    simp [ReciprocalQuadraticTerm,exercise_7_4_term] at T
  intro h
  obtain ⟨M,S,B⟩ := helper_rational_tail (abs_pos.mpr h)
  rw [← Nat.cofinite_eq_atTop] at B
  exact (Summable.of_norm_bounded_eventually S (B.mono fun n hn => hn x le_rfl)).abs
noncomputable abbrev RationalSeries := @exercise_7_4

theorem exercise_7_4_uniform {s : Set ℝ}
    (D : ∀ x ∈ s, ∀ n : ℕ, 1+((n:ℝ)+1)^2*x ≠ 0) :
    UniformSeries ReciprocalQuadraticTerm (fun x => ∑' n, ReciprocalQuadraticTerm n x) s ↔
      ∃ δ > 0, ∀ x ∈ s, δ ≤ |x| := by
  constructor
  · intro H
    obtain ⟨n,N⟩ := (Metric.tendstoUniformlyOn_iff.mp (helper_uniform_terms H)
      (1/2) (by norm_num)).exists
    refine ⟨1/((n:ℝ)+1)^2,by positivity,fun x hx => ?_⟩
    have T := N x hx
    rw [dist_zero_left,Real.norm_eq_abs] at T
    unfold ReciprocalQuadraticTerm exercise_7_4_term at T
    rw [abs_div,abs_one,div_lt_div_iff₀ (abs_pos.mpr (D x hx n)) (by norm_num)] at T
    have R := abs_add_le 1 (((n:ℝ)+1)^2*x)
    rw [abs_one,abs_mul,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)^2)] at R
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  rintro ⟨δ,h,B⟩
  obtain ⟨M,S,U⟩ := helper_rational_tail h
  exact tendstoUniformlyOn_tsum_nat_eventually S
    (U.mono fun n hn x hx => hn x (B x hx))
noncomputable abbrev UniformIntervalsAwayFromZero := @exercise_7_4_uniform

theorem exercise_7_4_continuous :
    ContinuousOn (fun x => ∑' n, ReciprocalQuadraticTerm n x)
      {x | x ≠ 0 ∧ ∀ n : ℕ, 1+((n:ℝ)+1)^2*x ≠ 0} := by
  intro x hx
  let s := {t : ℝ | t ≠ 0 ∧ ∀ n : ℕ, 1+((n:ℝ)+1)^2*t ≠ 0}
  let K := s ∩ {t | |x|/2 ≤ |t|}
  have p := abs_pos.mpr hx.1
  have T := (exercise_7_4_uniform (s := K) (fun _ h => h.1.2)).mpr
    ⟨_,half_pos p,fun _ h => h.2⟩
  have C (n : ℕ) : ContinuousOn (fun t => ∑ i ∈ Finset.range n,
      ReciprocalQuadraticTerm i t) K := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div (by fun_prop) (fun t ht => ht.1.2 i)
  have R := theorem_7_12 C T x ⟨hx,(half_lt_self p).le⟩
  exact R.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (continuous_abs.continuousAt.eventually
      (le_mem_nhds (half_lt_self p)))))
noncomputable abbrev ContinuityOnRationalSeriesDomain := @exercise_7_4_continuous

theorem exercise_7_4_unbounded :
    ¬BddAbove (Set.range (fun x : Ioi (0:ℝ) => ∑' n, ReciprocalQuadraticTerm n x)) := by
  rintro ⟨M,H⟩
  obtain ⟨n,h⟩ := exists_nat_gt (2*|M|+1)
  have p : 0 < (n:ℝ) := by linarith [abs_nonneg M]
  let x := 1/(n:ℝ)^2
  have q : 0 < x := by unfold x; positivity
  have S := (exercise_7_4 (x := x) (fun _ => by positivity)).mpr q.ne'
  have R : Summable (fun i => ReciprocalQuadraticTerm i x) := summable_abs_iff.mp S
  have A : (n:ℝ)*(1/2) ≤ ∑ i ∈ Finset.range n, ReciprocalQuadraticTerm i x := by
    rw [← nsmul_eq_mul,← Finset.card_range n,← Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro i hi
    have v : (i:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    unfold ReciprocalQuadraticTerm exercise_7_4_term x
    apply one_div_le_one_div_of_le (by positivity)
    field_simp
    nlinarith
  have Y := R.sum_le_tsum (Finset.range n) (fun i _ => by
    unfold ReciprocalQuadraticTerm exercise_7_4_term; positivity)
  have V : (∑' i, ReciprocalQuadraticTerm i x) ≤ M := H ⟨⟨x,q⟩,rfl⟩
  linarith [le_abs_self M]
noncomputable abbrev UnboundedNearZero := @exercise_7_4_unbounded

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
