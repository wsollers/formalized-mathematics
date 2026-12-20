import Zorich.MathematicalAnalysis1.Chapter05.Taylor
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Real Filter Topology
open scoped ContDiff

-- A separate construction for the assertion on printed page 223.
-- Keep the monomial near zero and cut it off outside a compact interval.
private lemma jetTerm (n : ℕ) (c : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ k : ℕ, iteratedDeriv k f 0 = if k = n then c else 0) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedDeriv k f x‖ ≤ C) ∧
      ∀ k < n, ∀ x, ‖iteratedDeriv k f x‖ ≤ (1/2:ℝ)^n := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g (x : ℝ) := β x * (c / n.factorial * x^n)
  have sm : ContDiff ℝ ∞ g :=
    β.contDiff.mul (by fun_prop)
  have compact (k : ℕ) : HasCompactSupport (iteratedDeriv k g) := by
    induction k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact β.hasCompactSupport.mul_right (f' := fun x => c / n.factorial * x^n)
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have bounds (k : ℕ) : ∃ C, ∀ x, ‖iteratedDeriv k g x‖ ≤ C :=
    (compact k).exists_bound_of_continuous
      (sm.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤)))
  choose C bound using bounds
  have small : ∀ᶠ r : ℝ in 𝓝 0,
      ∀ k ∈ Finset.range n, r^(n-k) * C k < (1/2:ℝ)^n := by
    apply (Finset.range n).eventually_all.mpr
    intro k hk
    have t : Tendsto (fun r : ℝ => r^(n-k) * C k) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow (by have := Finset.mem_range.mp hk; omega : n-k ≠ 0)] using
        ((tendsto_id (x := 𝓝 (0:ℝ))).pow (n-k)).mul_const (C k)
    exact t.eventually (gt_mem_nhds (by positivity))
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,H⟩ := (pos.and
    (small.filter_mono nhdsWithin_le_nhds)).exists
  let f (x : ℝ) := r^n * g (r⁻¹*x)
  have D (k : ℕ) (x : ℝ) :
      iteratedDeriv k f x = r^n * ((r⁻¹)^k * iteratedDeriv k g (r⁻¹*x)) := by
    unfold f
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul
      (sm.of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤)))]
  refine ⟨f,contDiff_const.mul (sm.comp (by fun_prop)),?_,?_,?_⟩
  · intro k
    have e : g =ᶠ[𝓝 0] fun x => c / n.factorial * x^n := by
      filter_upwards [β.eventuallyEq_one] with x hx
      simp [g,hx]
    rw [D,mul_zero,e.iteratedDeriv_eq,iteratedDeriv_const_mul_field,
      (example_5_2_25_monomial n k 0).2]
    split_ifs with eq
    · subst k
      rw [inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul,
        div_mul_cancel₀ _ (by positivity : (n.factorial:ℝ) ≠ 0)]
    simp
  · intro k
    refine ⟨‖r^n‖ * (‖(r⁻¹)^k‖ * C k),fun x => ?_⟩
    rw [D,norm_mul,norm_mul]
    gcongr
    exact bound _ _
  intro k hk x
  rw [D,← mul_assoc,inv_pow,← pow_sub₀ r hr.ne' hk.le,norm_mul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (bound _ _) (by positivity)).trans
    (H k (Finset.mem_range.mpr hk)).le

-- 244:4–7 Shrink each support until all orders below n are bounded
-- by 2^(-n). For any fixed order this leaves just a finite prefix.
theorem p244_l04 (c : ℕ → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ k, iteratedDeriv k f 0 = c k := by
  choose g sm jet bounds small using fun n => jetTerm n (c n)
  choose C bd using fun k n => bounds n k
  let v (k n : ℕ) := if k < n then (1/2:ℝ)^n else C k n
  have hs (k : ℕ) (_ : (k:ℕ∞) ≤ ⊤) : Summable (v k) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).congr_atTop
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (if_pos hn).symm
  have hb (k n : ℕ) (x : ℝ) (_ : (k:ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (g n) x‖ ≤ v k n := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    unfold v
    split_ifs with h
    · exact small n k h x
    exact bd k n x
  refine ⟨fun x => ∑' n, g n x,contDiff_tsum sm hs hb,?_⟩
  intro k
  rw [iteratedDeriv_eq_equiv_comp,Function.comp_apply,
    iteratedFDeriv_tsum_apply sm hs hb (le_top : (k:ℕ∞) ≤ ⊤)]
  let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm
  have ejet (i : ℕ) :
      e (iteratedFDeriv ℝ k (g i) 0) = if k = i then c i else 0 := by
    rw [← jet]
    exact (congrFun (iteratedDeriv_eq_equiv_comp (n := k) (f := g i)) 0).symm
  rw [tsum_eq_single k]
  · simpa using ejet k
  intro i hi
  apply e.injective
  rw [ejet,if_neg (Ne.symm hi),map_zero]

abbrev PrescribedSmoothDerivatives := @p244_l04

-- Choose derivatives (n!)². Then at every nonzero x the magnitudes
-- n! |x|^n eventually increase, so even the terms fail to tend to zero.
theorem smoothZeroTaylorRadius :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ x : ℝ, x ≠ 0 →
      ¬ ∃ y : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, definition_5_3_6 f 0 x i)
        atTop (𝓝 y) := by
  obtain ⟨f,sm,jet⟩ := p244_l04 (fun n => (n.factorial:ℝ)^2)
  refine ⟨f,sm,?_⟩
  rintro x hx ⟨y,hy⟩
  have t : Tendsto (definition_5_3_6 f 0 x) atTop (𝓝 0) := by
    simpa [Function.comp_def,Finset.sum_range_succ] using
      (hy.comp (tendsto_add_atTop_nat 1)).sub hy
  let u (n : ℕ) := (n.factorial:ℝ)*|x|^n
  have e (n) : |definition_5_3_6 f 0 x n| = u n := by
    unfold definition_5_3_6 u
    rw [jet,sub_zero,sq,mul_div_cancel_right₀ _ (by positivity : (n.factorial:ℝ) ≠ 0),
      abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ) < n.factorial)]
  obtain ⟨N,hN⟩ := exists_nat_gt (1/|x|)
  have grow (n : ℕ) (hn : N ≤ n) : u n ≤ u (n+1) := by
    have h : 1 ≤ ((n:ℝ)+1)*|x| := by
      rw [← div_le_iff₀ (abs_pos.mpr hx)]
      exact hN.le.trans ((Nat.cast_le.mpr hn).trans (by linarith))
    calc
      u n ≤ ((n:ℝ)+1)*|x| * u n := le_mul_of_one_le_left (by unfold u; positivity) h
      _ = u (n+1) := by
        unfold u
        rw [Nat.factorial_succ,pow_succ]
        push_cast
        ring
  have h : u N ≤ |(0:ℝ)| := by
    apply ge_of_tendsto t.abs
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [e]
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (grow n hn)
  rw [abs_zero] at h
  exact (not_lt_of_ge h) (by unfold u; positivity)

end
end Zorich.MathematicalAnalysis1.Chapter05
