import Zorich.MathematicalAnalysis1.AppendixD.Applications

namespace Zorich.MathematicalAnalysis1.AppendixD
noncomputable section
open Set Finset Filter intervalIntegral
open scoped Topology Real

-- Subtract the endpoint Fourier series term by term. Only a weak
-- comparison is needed here: strictness will come from the midpoint.
private lemma weight_gap (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (-1 : ℝ)^m * (B (2*m+2) - W (2*m+2) t) := by
  have c (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      HasSum (fun n : ℕ => 1 / (n : ℝ)^(2*m+2) * Real.cos (2*π*n*x))
        ((2*π)^(2*m+2)/2 * ((-1 : ℝ)^m * W (2*m+2) x)) := by
    have h := hasSum_one_div_nat_pow_mul_cos (Nat.succ_ne_zero m) hx
    rw [show 2*(m+1) = 2*m+2 by omega, pow_succ (-1 : ℝ) (m+1),
      pow_succ (-1 : ℝ) m] at h
    convert! h using 1
    unfold W bernoulliFun; ring
  have e := hasSum_le (f := fun n : ℕ => 1/(n : ℝ)^(2*m+2)*Real.cos (2*π*n*t))
    (fun n => mul_le_mul_of_nonneg_left
      (show Real.cos (2*π*n*t) ≤ Real.cos (2*π*n*0) by simpa using Real.cos_le_one (2*π*n*t))
      (by positivity)) (c t ht) (c 0 ⟨le_rfl,zero_le_one⟩)
  rw [w_zero] at e
  rw [mul_sub, sub_nonneg]
  exact le_of_mul_le_mul_left e (by positivity)

private lemma strict_gap (m : ℕ) :
    0 < (-1 : ℝ)^m * (B (2*m+2) - W (2*m+2) 2⁻¹) := by
  have p := problem_d_1_1_sign (Nat.succ_pos m)
  rw [show 2*(m+1) = 2*m+2 by omega, pow_succ (-1 : ℝ) (m+1),
    pow_succ (-1 : ℝ) m] at p
  have q : 0 < 2 - 2 / (2 : ℝ)^(2*m+2) := by
    have r : 1 < (2 : ℝ)^(2*m+2) := one_lt_pow₀ (by norm_num) (by omega)
    exact sub_pos.mpr (by rw [div_lt_iff₀ (by positivity)]; linarith)
  unfold B W
  rw [bernoulliFun_eval_half]
  convert! div_pos (mul_pos p q) (show (0 : ℝ) < (2*m+2).factorial by positivity) using 1
  ring

def increment (f : Jet) (x : ℝ) :=
  (f 0 x + f 0 (x+1))/2 - ∫ y in x..(x+1), f 0 y

private lemma edge_shift (f : Jet) (x t : ℝ) (m : ℕ) :
    edge (shift f x) m t = edge f m (x+t) := rfl

lemma signed_step (m : ℕ) (x q : ℝ) (f : Jet) (h : Ladder f (2*m+2) x (x+1))
    (p : ∀ t ∈ Set.Icc x (x+1), 0 < q * f (2*m+2) t) :
    0 < q * (-1 : ℝ)^m * (increment f x - (edge f m (x+1)-edge f m x)) := by
  let g := shift f x
  have u : Ladder g (2*m+2) 0 1 := shiftLadder h
  have c := last_cont (by omega : 0 < 2*m+2) u
  have e := problem_d_4_4 (show 0 < 2*m+1 by omega)
    (show Ladder g (2*m+1) 0 1 from fun i hi => u i (by omega))
  rw [corr_even, show (-1 : ℝ)^(2*m+1+1) = 1 by
    rw [show 2*m+1+1 = 2*(m+1) by omega, pow_mul]; norm_num, one_mul] at e
  have v := parts g (2*m+1) (u _ (by omega))
  rw [w_one _ (by omega), w_zero] at v
  have a : (∫ t in (0 : ℝ)..1, g (2*m+2) t) = g (2*m+1) 1 - g (2*m+1) 0 :=
    integral_eq_sub_of_hasDerivAt_of_le zero_le_one (u (2*m+1) (by omega)).1
      (u (2*m+1) (by omega)).2.2 (c.intervalIntegrable_of_Icc zero_le_one)
  have eq : increment f x - (edge f m (x+1) - edge f m x) =
      ∫ t in (0 : ℝ)..1, (B (2*m+2) - W (2*m+2) t) * g (2*m+2) t := by
    simp_rw [sub_mul]
    change _ = ∫ t in (0:ℝ)..1, (((fun _ : ℝ => B (2*m+2)) * g (2*m+2)) t - (W (2*m+2)*g (2*m+2)) t)
    rw [integral_sub ((continuousOn_const.mul c).intervalIntegrable_of_Icc zero_le_one)
      (((w_cont _).continuousOn.mul c).intervalIntegrable_of_Icc zero_le_one)]
    simp only [Pi.mul_apply]
    rw [integral_const_mul,a]
    have r : (∫ t in (0 : ℝ)..1, g 0 t) = ∫ y in x..x+1, f 0 y := by
      simpa [g, shift] using integral_comp_add_left (a := 0) (b := 1) (f 0) x
    rw [r, show edge g m 1 = edge f m (x+1) from rfl,
      show edge g m 0 = edge f m x by rw [show g = shift f x from rfl, edge_shift, add_zero],
      show g 0 1 = f 0 (x+1) from rfl, show g 0 0 = f 0 x by simp [g, shift]] at e
    unfold increment
    unfold panel at v e
    linarith
  rw [eq, ← integral_const_mul]
  have pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < q*g (2*m+2) t :=
    p (x+t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply integral_pos zero_lt_one
  · exact continuousOn_const.mul ((continuousOn_const.sub (w_cont _).continuousOn).mul c)
  · intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
    convert! mul_nonneg (weight_gap m ht') (pos t ht').le using 1; ring
  · refine ⟨2⁻¹, by norm_num, ?_⟩
    convert! mul_pos (strict_gap m) (pos 2⁻¹ (by norm_num)) using 1; ring

-- Apply the comparison at two consecutive orders. Strictness survives
-- passage to infinity because even the very first step is strict.
lemma bracket (f : Jet) (H : ℕ → ℝ) (L q : ℝ) (n m : ℕ)
    (smooth : ∀ k : ℕ, n ≤ k → ∀ j, Ladder f j k (k+1))
    (sgn : ∀ j : ℕ, ∀ x ≥ (n : ℝ), 0 < q*f (2*j+2) x)
    (step : ∀ k : ℕ, n ≤ k → H (k+1)-H k = increment f k)
    (lim : Tendsto H atTop (𝓝 L))
    (vanish : ∀ i : ℕ, Tendsto (fun k : ℕ => f (2*i+1) k) atTop (𝓝 0)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      H n = L + edge f m n + θ*(B (2*m+2)*f (2*m+1) n) := by
  have compare (i : ℕ) : 0 < q*(-1 : ℝ)^i * (L + edge f i n - H n) := by
    let u := fun k : ℕ => q*(-1 : ℝ)^i * (H k - edge f i k)
    have inc (k : ℕ) (hk : n ≤ k) : u k < u (k+1) := by
      have p := signed_step i k q f (smooth k hk _) (fun x hx =>
        sgn i x (le_trans (by exact_mod_cast hk) hx.1))
      rw [← step k hk] at p
      dsimp [u]; push_cast; linarith
    have t : Tendsto (fun k : ℕ => edge f i k) atTop (𝓝 0) := by
      simpa [edge] using tendsto_finsetSum (range i)
        (fun j _ => (vanish j).const_mul (B (2*j+2)))
    have b : u (n+1) ≤ q*(-1 : ℝ)^i * L := by
      have l : Tendsto u atTop (𝓝 (q*(-1 : ℝ)^i * L)) := by
        simpa [u] using (lim.sub t).const_mul (q*(-1 : ℝ)^i)
      apply ge_of_tendsto l
      filter_upwards [eventually_ge_atTop (n+1)] with k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (inc k (by omega)).le
    have e := (inc n le_rfl).trans_le b
    dsimp [u] at e
    linarith
  let z := L + edge f m n - H n
  let y := B (2*m+2)*f (2*m+1) n
  let c := q*(-1 : ℝ)^m
  have a : 0 < c*z := compare m
  have b : c*(z+y) < 0 := by
    have e := compare (m+1)
    rw [edge_step, pow_succ] at e
    dsimp [c,z,y]; linarith
  have p : 0 < -(c*y) := by linarith
  have hc : c ≠ 0 := by intro e; rw [e, zero_mul] at a; exact lt_irrefl _ a
  refine ⟨c*z / -(c*y), div_pos a p, (div_lt_one p).mpr (by linarith), ?_⟩
  apply mul_left_cancel₀ hc
  have eq := div_mul_cancel₀ (c*z) p.ne'
  dsimp only [z,y] at eq ⊢
  linarith

end
end Zorich.MathematicalAnalysis1.AppendixD
