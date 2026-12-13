import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Operations

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Real

def exercise_7_5_wave (n : ℕ) (x : ℝ) :=
  if 1/((n:ℝ)+1) ≤ x ∧ x ≤ 1/n then sin (π/x)^2 else 0
noncomputable abbrev LocalizedWave := @exercise_7_5_wave

theorem exercise_7_5 :
    PointwiseLimit LocalizedWave (fun _ => 0) univ ∧
    Continuous (fun _ : ℝ => (0:ℝ)) ∧ ¬TendstoUniformly LocalizedWave (fun _ => 0) atTop ∧
    (∀ x, Summable (fun n => |LocalizedWave n x|)) ∧
    ¬∃ f, UniformSeries LocalizedWave f univ := by
  have Z (x : ℝ) : ∀ᶠ n in atTop, LocalizedWave n x = 0 := by
    by_cases h : 0 < x
    · filter_upwards [(tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        (a := (1:ℝ))).eventually (gt_mem_nhds h)] with n hn
      exact if_neg fun e => hn.not_ge e.2
    exact Eventually.of_forall fun n => if_neg fun e => h (lt_of_lt_of_le (by positivity) e.1)
  have K : ¬TendstoUniformly LocalizedWave (fun _ => 0) atTop := by
    intro T
    obtain ⟨n,H,p⟩ := ((Metric.tendstoUniformly_iff.mp T 1 zero_lt_one).and
      (eventually_gt_atTop 0)).exists
    let t := 1/((n:ℝ)+1/2)
    have B : 1/((n:ℝ)+1) ≤ t ∧ t ≤ 1/n :=
      ⟨one_div_le_one_div_of_le (by positivity) (by linarith),
        one_div_le_one_div_of_le (by positivity) (by linarith)⟩
    have L := H t
    unfold LocalizedWave exercise_7_5_wave at L
    rw [if_pos B,show π/t = π/2+n*π by unfold t; field_simp; ring,
      sin_add_nat_mul_pi,sin_pi_div_two,mul_one,← pow_mul,mul_comm n 2,pow_mul] at L
    norm_num [Real.dist_eq] at L
  refine ⟨fun x _ => tendsto_const_nhds.congr' ((Z x).mono fun _ h => h.symm),continuous_const,K,fun x => ?_,?_⟩
  · obtain ⟨N,H⟩ := eventually_atTop.mp (Z x)
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    rw [H n (by simp at hn; exact hn),abs_zero]
  rintro ⟨f,H⟩
  exact K (tendstoUniformlyOn_univ.mp (helper_uniform_terms H))
noncomputable abbrev DisjointWaves := @exercise_7_5

def exercise_7_6_term (n : ℕ) (x : ℝ) :=
  (-1:ℝ)^(n+1)*(x^2+((n:ℝ)+1))/((n:ℝ)+1)^2
noncomputable abbrev AlternatingQuadraticTerm := @exercise_7_6_term

theorem exercise_7_6 {s : Set ℝ} {M : ℝ} (B : ∀ x ∈ s, |x| ≤ M) :
    (∃ f, UniformSeries AlternatingQuadraticTerm f s) ∧
    ∀ x, ¬Summable (fun n => |AlternatingQuadraticTerm n x|) := by
  let a := fun (n : ℕ) (x : ℝ) => (-1:ℝ)^(n+1)*x^2/((n:ℝ)+1)^2
  let b := fun n : ℕ => 1/((n:ℝ)+1)
  have E (n : ℕ) (x : ℝ) :
      AlternatingQuadraticTerm n x = a n x + -((-1:ℝ)^n*b n) := by
    unfold AlternatingQuadraticTerm exercise_7_6_term a b
    rw [pow_succ]; field_simp; ring
  have T : Tendsto b atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun n => (lt_add_one _).le) tendsto_natCast_atTop_atTop)
  have A : Antitone b := fun i j h => one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨l,L⟩ := A.tendsto_alternating_series_of_tendsto_zero T
  have S : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have U := theorem_7_10 (u := a) (s := s) (S.mul_left (M^2)) (by
    intro n x hx
    simp only [a,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1),← mul_div_assoc,mul_one]
    gcongr; exact B x hx)
  have V : TendstoUniformlyOn (fun n (_ : ℝ) => -(∑ i ∈ Finset.range n, (-1:ℝ)^i*b i))
      (fun _ => -l) atTop s :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      (Metric.tendsto_nhds.mp L.neg ε he).mono fun n hn _ _ => (dist_comm _ _).trans_lt hn
  constructor
  · refine ⟨fun x => (∑' n, a n x) + -l,?_⟩
    unfold UniformSeries definition_7_7_series at *
    simp only [E,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    exact U.add V
  intro x H
  have K : Summable b := Summable.of_nonneg_of_le (fun n => by unfold b; positivity) (by
    intro n
    unfold AlternatingQuadraticTerm exercise_7_6_term b
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_pos (by positivity : 0 < x^2+((n:ℝ)+1)),abs_of_pos (by positivity : 0 < ((n:ℝ)+1)^2)]
    field_simp; nlinarith [sq_nonneg x]) H
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_sum_range_one_div_nat_succ_atTop
    _ K.hasSum.tendsto_sum_nat
noncomputable abbrev AlternatingQuadraticSeries := @exercise_7_6

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
