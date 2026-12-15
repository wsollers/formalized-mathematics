import Zoerich.MathematicalAnalysis1.Chapter01.Dynamics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.ENNReal.BigOperators

/-! Domain checks for Example 8 and Exercise 10. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

open Set Filter

theorem example_1_3_8_obstruction :
    ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ 0 = (0,-1) ∧ γ 1 = (1,0) ∧
      ¬ BoundedVariationOn γ (Icc 0 1) := by
  let f := fun t : ℝ => (1-t)*Real.cos (Real.pi/(1-t))
  let γ := fun t : ℝ => (t,f t)
  have c : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases h : t = 1
    · subst t
      rw [Metric.continuousAt_iff]
      intro ε he
      refine ⟨ε,he,fun x hx => ?_⟩
      rw [Real.dist_eq, show f 1 = 0 by simp [f],sub_zero]
      change |(1-x)*Real.cos (Real.pi/(1-x))| < ε
      rw [abs_mul]
      have a : |1-x| < ε := by rwa [abs_sub_comm,← Real.dist_eq]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt a
    · have nz : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      unfold f
      fun_prop
  refine ⟨γ,continuous_id.prodMk c,by simp [γ,f],by simp [γ,f],?_⟩
  let w := fun n : ℕ => 1/((n : ℝ)+1)
  let u := fun n => 1 - w n
  have pos (n) : 0 < w n := by unfold w; positivity
  have mu : Monotone u := by
    intro m n e
    have h : (m:ℝ) + 1 ≤ (n:ℝ) + 1 := by linarith [show (m:ℝ) ≤ n from Nat.cast_le.mpr e]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) h) _
  have inside (n) : u n ∈ Icc (0:ℝ) 1 :=
    ⟨(show (0 : ℝ) = u 0 by simp [u,w]).trans_le (mu (Nat.zero_le n)),sub_le_self _ (pos n).le⟩
  have sample (n : ℕ) : f (u n) = w n * (-1)^(n+1) := by
    change (1-(1-w n))*Real.cos (Real.pi/(1-(1-w n))) = _
    rw [sub_sub_cancel,show Real.pi / w n = ((↑(n+1) : ℝ) * Real.pi) by
      simp [w,div_div_eq_mul_div,mul_comm],Real.cos_nat_mul_pi]
  have lower (n : ℕ) : w n ≤ dist (γ (u (n+1))) (γ (u n)) := by
    refine le_trans ?_ (le_max_right _ _ : dist (f (u (n+1))) (f (u n)) ≤
      dist (γ (u (n+1))) (γ (u n)))
    rw [Real.dist_eq,sample,sample,show w (n+1)*(-1:ℝ)^(n+1+1) - w n*(-1)^(n+1) =
      -(w (n+1)+w n)*(-1)^(n+1) by rw [pow_succ _ (n+1)]; ring,
      abs_mul,abs_neg_one_pow,mul_one,abs_neg,abs_of_pos (add_pos (pos _) (pos _))]
    exact le_add_of_nonneg_left (pos _).le
  intro h
  let L := eVariationOn γ (Icc 0 1)
  have bound (n : ℕ) : ∑ i ∈ Finset.range n, w i ≤ L.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal h).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (pos i).le)]
    refine le_trans ?_ (eVariationOn.sum_le (f := γ) (n := n) mu inside)
    exact Finset.sum_le_sum fun i _ => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (lower i)
  obtain ⟨n,hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop L.toReal)).exists
  exact (bound n).not_gt hn

open Cardinal
open scoped Cardinal

theorem exercise_1_3_8_a_10_free (n : ℕ) (hn : 1 ≤ n) :
    (∃ γ : example_1_3_10_particle, Function.Bijective γ) ∧
    (∃ γ : example_1_3_10 n, Function.Bijective γ) ∧
    Nonempty ((Set.univ : Set (Config n)) ≃ ℝ) := by
  have h (k : ℕ) (hk : 1 ≤ k) : #(Fin k → ℝ) = #ℝ := by
    rw [mk_arrow, lift_id, lift_id, mk_fin, power_natCast, power_nat_eq (aleph0_le_mk ℝ) hk]
  have e : #(Config n) = #ℝ := by
    unfold Config
    rw [mk_arrow, lift_id, lift_id, mk_fin, h 3 (by decide), power_natCast,
      power_nat_eq (aleph0_le_mk ℝ) hn]
  obtain ⟨p⟩ := Cardinal.eq.mp (h 3 (by decide)).symm
  obtain ⟨q⟩ := Cardinal.eq.mp e.symm
  exact ⟨⟨p,p.bijective⟩,⟨q,q.bijective⟩,⟨(Equiv.Set.univ _).trans q.symm⟩⟩

theorem exercise_1_3_10_obstruction :
    ∃ (v : ℝ → ℝ) (f : ℝ → ℝ → ℝ), (∀ x, f 0 x = x) ∧
      (∀ x t, HasDerivAt (fun s => f s x) (v (f t x)) t) ∧
      f 1 (f (-1) 1) ≠ 1 := by
  have onto (x : ℝ) : ∃ r : ℝ, r^3 = x := by
    rcases le_total 0 x with h|h
    · exact ⟨_,Real.rpow_inv_natCast_pow h (by decide : 3 ≠ (0:ℕ))⟩
    · have h' := Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) (by decide : 3 ≠ (0:ℕ))
      exact ⟨-((-x)^((↑(3:ℕ):ℝ)⁻¹)),by rw [neg_pow, h']; norm_num⟩
  choose r hr using onto
  have inv (x : ℝ) : r (x^3) = x := (show Odd 3 from ⟨1,rfl⟩).pow_injective (hr _)
  have r0 : r 0 = 0 := by simpa using inv 0
  have r1 : r 1 = 1 := by simpa using inv 1
  let f := fun t x : ℝ => if x = 0 then 0 else (r x + t)^3
  refine ⟨fun x => 3*(r x)^2,f,?_,?_,by norm_num [f,r1]⟩
  · intro x; by_cases e : x = 0 <;> simp [f,e,hr]
  · intro x t
    by_cases e : x = 0
    · simpa [e,f,r0] using (hasDerivAt_const t (0 : ℝ))
    · simpa [f,e,inv,Pi.pow_apply] using ((hasDerivAt_id' t).const_add (r x)).pow 3

abbrev InfiniteLengthPath := @example_1_3_8_obstruction
abbrev UnrestrictedTrajectory := @exercise_1_3_8_a_10_free
abbrev NonuniqueSteadyTrajectories := @exercise_1_3_10_obstruction

end Zoerich.MathematicalAnalysis1.Chapter01
