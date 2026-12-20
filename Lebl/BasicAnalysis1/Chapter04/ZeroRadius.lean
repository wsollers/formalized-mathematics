import Lebl.BasicAnalysis1.Chapter04.Series
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Filter Real Set
open scoped Topology

-- Geometric weights control each fixed derivative, but the frequency
-- squared makes the diagonal term grow faster than the Taylor factorial.
private def weight (k j : ℕ) := ((j:ℝ)^2)^k * (1/2:ℝ)^j
private def tone (k j : ℕ) (x : ℝ) :=
  weight k j * iteratedDeriv k cos ((j:ℝ)^2*x)
private def chord (k : ℕ) (x : ℝ) := ∑' j, tone k j x

private theorem weightSum (k : ℕ) : Summable (weight k) := by
  unfold weight
  simpa only [pow_mul] using! summable_pow_mul_geometric_of_norm_lt_one
    (2*k) (show ‖(1/2:ℝ)‖ < 1 by norm_num)

private theorem toneBound (k j : ℕ) (x : ℝ) : ‖tone k j x‖ ≤ weight k j := by
  unfold tone
  have h : 0 ≤ weight k j := by unfold weight; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h]
  exact mul_le_of_le_one_right h (abs_iteratedDeriv_cos_le_one _ _)

private theorem chordD (k : ℕ) (x : ℝ) : HasDerivAt (chord k) (chord (k+1) x) x := by
  refine hasDerivAt_tsum (g := tone k) (g' := tone (k+1)) (y₀ := 0)
    (weightSum (k+1)) ?_ (toneBound _) (.of_norm_bounded (weightSum k) (fun j => toneBound k j 0)) x
  intro j y
  have l := (hasDerivAt_id' y).const_mul ((j:ℝ)^2)
  have d := ((differentiable_iteratedDeriv_cos k _).hasDerivAt.comp y l).const_mul (weight k j)
  apply d.congr_deriv
  simp only [tone,weight,Function.comp_apply,iteratedDeriv_succ,pow_succ]
  ring

private theorem chordIterate (k : ℕ) : iteratedDeriv k (chord 0) = chord k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (chordD k x).deriv

private theorem chordLarge (m : ℕ) : weight (4*m) (4*m) ≤ chord (4*m) 0 := by
  have h (j : ℕ) : tone (4*m) j 0 = weight (4*m) j := by
    have e : iteratedDeriv (4*m) cos 0 = 1 := by
      rw [show 4*m = 2*(2*m) by omega,iteratedDeriv_even_cos]
      simp [pow_mul]
    simp [tone,e]
  unfold chord
  simp_rw [h]
  exact (weightSum _).le_tsum _ (fun j _ => by unfold weight; positivity)

private theorem diagonal (k : ℕ) (x : ℝ) (h : 2 ≤ (k:ℝ)*|x|) :
    (k.factorial:ℝ) ≤ weight k k * |x|^k := by
  have u : 1 ≤ (k:ℝ)*|x|/2 := by linarith
  calc
    (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (k:ℝ)^k * ((k:ℝ)*|x|/2)^k :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ u)
    _ = weight k k * |x|^k := by
      unfold weight
      rw [← mul_pow,← mul_pow,← mul_pow]
      congr 1; ring

theorem p173_l41 : ∃ f, InfinitelyDifferentiable f univ ∧
    ∀ x ≠ (0:ℝ), ¬ Chapter02.seriesConv (TaylorSeriesTerm f univ 0 x) := by
  refine ⟨chord 0,fun n k _ => ?_,fun x hx s => ?_⟩
  · rw [iteratedDerivWithin_univ,chordIterate]
    exact fun y _ => (chordD k y).differentiableAt.differentiableWithinAt
  have h := (Chapter02.proposition_2_5_9 s).abs
  rw [abs_zero] at h
  obtain ⟨N,t⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨j,r⟩ := exists_nat_gt (2/|x|)
  let m := j+N
  have p : j ≤ 4*m := by unfold m; omega
  have q := t (4*m) (by unfold m; omega)
  have l : 2 ≤ ((4*m:ℕ):ℝ)*|x| :=
    (div_le_iff₀ (abs_pos.mpr hx)).mp (r.le.trans (by exact_mod_cast p))
  simp only [TaylorSeriesTerm,p173_l34,iteratedDerivWithin_univ,chordIterate,
    sub_zero,abs_mul,abs_div,abs_pow] at q
  rw [abs_of_pos (show 0 < ((4*m).factorial:ℝ) by positivity),
    div_mul_eq_mul_div,div_lt_one (by positivity)] at q
  exact q.not_ge ((diagonal _ _ l).trans
    (mul_le_mul_of_nonneg_right ((chordLarge m).trans (le_abs_self _)) (by positivity)))
abbrev SmoothTaylorSeriesOfZeroRadius := p173_l41

end Lebl.BasicAnalysis1.Chapter04
