import Zorich.MathematicalAnalysis1.AppendixD.Bracketing
import Zorich.MathematicalAnalysis1.Chapter03.HarmonicConstant
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Filter Finset Set Real MeasureTheory intervalIntegral
open scoped Topology

def reciprocal : Jet := fun i x => (-1 : ℝ)^i * i.factorial / x^(i+1)
def inverseSquare (z : ℝ) : Jet := fun i x => -reciprocal (i+1) (z+x)

lemma jet_from_derivatives (f : Jet) (m : ℕ) (a : ℝ)
    (d : ∀ i x, a ≤ x → HasDerivAt (f i) (f (i+1) x) x) : Ladder f m a (a+1) :=
  fun i _ => ⟨fun x hx => (d i x hx.1).continuousAt.continuousWithinAt,
    fun x hx => (d (i+1) x hx.1).continuousAt.continuousWithinAt,
    fun x hx => d i x hx.1.le⟩

lemma reciprocal_deriv (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (reciprocal i) (reciprocal (i+1) x) x := by
  convert! (hasDerivAt_const x ((-1 : ℝ)^i * i.factorial)).div (hasDerivAt_pow (i+1) x)
    (by positivity) using 1
  rw [reciprocal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
  simp only [pow_succ]; field_simp <;> ring

lemma reciprocal_vanish (i : ℕ) : Tendsto (reciprocal i) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.succ_ne_zero i))

lemma alt_even (i : ℕ) : (-1 : ℝ)^(2*i) = 1 := by rw [pow_mul]; norm_num

lemma reciprocal_positive (i : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < reciprocal (2*i+2) x := by
  rw [reciprocal, pow_add, alt_even]; norm_num <;> first | positivity | linarith

lemma square_zero (z : ℝ) : inverseSquare z 0 = fun x => 1 / (z+x)^2 := by
  ext x; norm_num [inverseSquare, reciprocal,div_eq_mul_inv]

lemma square_deriv {z x : ℝ} (h : 0 < z+x) (i : ℕ) :
    HasDerivAt (inverseSquare z i) (inverseSquare z (i+1) x) x :=
  (HasDerivAt.comp_const_add z x (reciprocal_deriv (i+1) h)).neg

lemma square_primitive {z x : ℝ} (h : 0 < z+x) :
    HasDerivAt (fun t => -(z+t)⁻¹) (1 / (z+x)^2) x := by
  convert! (((hasDerivAt_id' x).const_add z).inv h.ne').neg using 1
  ring

theorem p596_l44 {z : ℝ} (hz : 0 < z) :
    (∫ s in Set.Ioi (0 : ℝ), 1 / (z+s)^2) = 1/z := by
  have l : Tendsto (fun t : ℝ => -(z+t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_atTop_add_const_left atTop z
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).inv_tendsto_atTop.neg
  simpa [one_div] using integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (g' := fun t => 1/(z+t)^2)
    (fun t ht => square_primitive (add_pos_of_pos_of_nonneg hz ht))
    (fun t _ => by positivity) l
abbrev InverseSquareImproperIntegral := @p596_l44

lemma square_term (i : ℕ) (z : ℝ) :
    B (2*i+2) * inverseSquare z (2*i+1) 0 = -(bernoulli (2*i+2) : ℝ) / z^(2*i+3) := by
  simp only [inverseSquare, B, reciprocal, add_zero, pow_succ (-1 : ℝ), alt_even]
  field_simp
  <;> ring

theorem p596_l29 {z : ℝ} (hz : 0 < z) (m : ℕ) :
    Summable (fun k : ℕ => 1/(z+k)^2) ∧
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (∑' k : ℕ, 1/(z+k)^2) = 1/z + 1/(2*z^2) +
        (∑ i ∈ range m, (bernoulli (2*i+2) : ℝ) / z^(2*i+3)) +
        θ*((bernoulli (2*m+2) : ℝ) / z^(2*m+3)) := by
  let u := fun k : ℕ => 1/(z+k)^2
  have s : Summable u := by
    apply Summable.of_nonneg_of_le (fun i => by unfold u; positivity)
      (f := fun i : ℕ => 1 / (i : ℝ)^2 + if i = 0 then 1/z^2 else 0) _
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).add
        (hasSum_ite_eq (0 : ℕ) (1/z^2)).summable)
    intro i
    by_cases e : i = 0
    · simp [u, e]
    simp only [u, if_neg e, add_zero]
    have pi : 0 < (i : ℝ) := by positivity
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  let H := fun n : ℕ => (∑ k ∈ range n, u k) + (z+n)⁻¹ + u n/2
  have l : Tendsto H atTop (𝓝 (∑' k, u k)) := by
    have t := (tendsto_atTop_add_const_left atTop z tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [H] using (s.hasSum.tendsto_sum_nat.add t).add
      (s.tendsto_atTop_zero.div_const 2)
  have d (n : ℕ) (j : ℕ) : Ladder (inverseSquare z) j n (n+1) :=
    jet_from_derivatives _ _ _ fun i x hx => square_deriv
      (by linarith [show 0 ≤ (n : ℝ) by positivity]) i
  have inc (n : ℕ) (_ : 0 ≤ n) : H (n+1) - H n = increment (inverseSquare z) n := by
    have a (x : ℝ) (hx : x ∈ Set.uIcc (n : ℝ) (n+1)) : 0 < z+x := by
      rw [uIcc_of_le (by linarith : (n : ℝ) ≤ n+1)] at hx
      exact add_pos_of_pos_of_nonneg hz ((Nat.cast_nonneg n).trans hx.1)
    have c : ContinuousOn (fun t : ℝ => 1/(z+t)^2) (Set.uIcc (n : ℝ) (n+1)) :=
      continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _ (a x hx).ne')
    rw [increment, square_zero, integral_eq_sub_of_hasDerivAt
      (fun x hx => square_primitive (a x hx)) c.intervalIntegrable]
    simp only [H, u, sum_range_succ, Nat.cast_succ]; ring
  obtain ⟨θ,hθ,hθ',e⟩ := bracket (inverseSquare z) H _ 1 0 m
    (fun k _ => d k) (fun i x hx => by
      have p : 0 < z+x := by norm_num at hx; linarith
      rw [inverseSquare, reciprocal, pow_succ (-1 : ℝ) (2*i+2), pow_add (-1 : ℝ) (2*i) 2,
        alt_even]; norm_num [neg_div] <;> positivity)
    inc l (fun i => by
      simpa [inverseSquare, Function.comp_def] using
        ((reciprocal_vanish (2*i+2)).comp
          (tendsto_atTop_add_const_left atTop z tendsto_natCast_atTop_atTop)).neg)
  refine ⟨s, θ, hθ, hθ', ?_⟩
  simp only [Nat.cast_zero, edge, square_term, neg_div, sum_neg_distrib, H, u,
    Finset.range_zero, sum_empty, add_zero, zero_add] at e
  rw [show 1/z = z⁻¹ from one_div _, show 1/(2*z^2) = 1/z^2/2 by ring]
  linarith
abbrev ShiftedInverseSquareExpansion := @p596_l29

def harmonicTerm (i : ℕ) (x : ℝ) :=
  (bernoulli (2*i+2) : ℝ) / ((2*i+2 : ℝ)*x^(2*i+2))

lemma harmonic_term (i : ℕ) (x : ℝ) :
    B (2*i+2)*reciprocal (2*i+1) x = -harmonicTerm i x := by
  unfold B reciprocal harmonicTerm
  rw [pow_succ (-1 : ℝ) (2*i), alt_even, Nat.factorial_succ (2*i+1)]
  push_cast
  rw [show (2*(i : ℝ)+1+1) = 2*i+2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have p : ((2*i+1).factorial : ℝ) ≠ 0 := by positivity
  field_simp <;> ring

theorem problem_d_6_6_c_corrected {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (harmonic n : ℝ) = log n + eulerMascheroniConstant + 1/(2*n : ℝ) -
        (∑ i ∈ range m, harmonicTerm i n) - θ * harmonicTerm m n := by
  let H := fun k : ℕ => (harmonic k : ℝ) - log k - (k : ℝ)⁻¹/2
  have l : Tendsto H atTop (𝓝 eulerMascheroniConstant) := by
    simpa [H] using tendsto_harmonic_sub_log.sub
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.div_const 2)
  have s (k : ℕ) (hk : n ≤ k) : H (k+1) - H k = increment reciprocal k := by
    have pk : 0 < (k : ℝ) := by exact_mod_cast hn.trans_le hk
    rw [increment, show reciprocal 0 = fun x => x⁻¹ by ext; simp [reciprocal],
      integral_inv_of_pos pk (by positivity), Real.log_div (by positivity) pk.ne']
    unfold H; rw [harmonic_succ]; push_cast; ring
  obtain ⟨θ,u,v,e⟩ := bracket reciprocal H eulerMascheroniConstant 1 n m
    (fun k hk j => jet_from_derivatives _ _ _ fun i x hx =>
      reciprocal_deriv i ((show 0 < (k : ℝ) by exact_mod_cast hn.trans_le hk).trans_le hx))
    (fun i x hx => by
      rw [one_mul]
      exact reciprocal_positive i ((show 0 < (n : ℝ) by positivity).trans_le hx)) s l
    (fun i => (reciprocal_vanish _).comp tendsto_natCast_atTop_atTop)
  refine ⟨θ,u,v,?_⟩
  simp only [H, edge, harmonic_term, sum_neg_distrib] at e
  rw [show 1/(2*n : ℝ) = (n : ℝ)⁻¹/2 by ring]; linarith
abbrev HarmonicAlternatingRemainder := @problem_d_6_6_c_corrected

theorem problem_d_6_6_c_obstruction :
    ¬ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (harmonic 1 : ℝ) = log 1 + eulerMascheroniConstant + 1/2 +
        harmonicTerm 0 1 - θ*harmonicTerm 1 1 := by
  rintro ⟨θ,h,_,e⟩
  norm_num [harmonicTerm, harmonic, bernoulli] at e
  linarith [Chapter03.p167_l42.1]
abbrev HarmonicCorrectionSignConflict := @problem_d_6_6_c_obstruction

end
end Zorich.MathematicalAnalysis1.AppendixD
