import Bartle.RealAnalysis.AppendixE.Sawtooth
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Bartle.RealAnalysis.AppendixE
noncomputable section
open Set Filter Topology

variable {x h : ℝ} {m n : ℕ}

def GoodStep (x : ℝ) (n : ℕ) (h : ℝ) : Prop :=
  (h = 1/4^(n+1) ∨ h = -(1/4^(n+1))) ∧
  ∃ k : ℤ, x ∈ toothCell n k ∧ x+h ∈ toothCell n k

theorem p366_l50 (x : ℝ) (n : ℕ) : ∃ h, GoodStep x n h := by
  let k := ⌊2 * (4^n * x)⌋
  have l : (k : ℝ) ≤ 2 * (4^n * x) := Int.floor_le _
  have r : 2 * (4^n * x) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have X : x ∈ toothCell n k := by
    change (k : ℝ)/2 ≤ 4^n*x ∧ 4^n*x ≤ (k+1 : ℝ)/2
    constructor <;> linarith
  have e : (4 : ℝ)^n * (1 / 4^(n+1)) = 1/4 := by
    rw [pow_succ]; field_simp <;> ring
  rcases le_total (4^n * x) ((k : ℝ)/2 + 1/4) with a | a
  · refine ⟨1/4^(n+1), Or.inl rfl, k, X, ?_⟩
    change 4^n * (x + 1/4^(n+1)) ∈ halfCell k
    rw [mul_add, e, halfCell, mem_Icc]
    constructor <;> linarith
  · refine ⟨-(1/4^(n+1)), Or.inr rfl, k, X, ?_⟩
    change 4^n * (x + -(1/4^(n+1))) ∈ halfCell k
    rw [mul_add, mul_neg, e, halfCell, mem_Icc]
    constructor <;> linarith

theorem GoodStep.ne (H : GoodStep x n h) : h ≠ 0 := by
  rcases H.1 with e | e
  · rw [e]; positivity
  · rw [e]; exact neg_ne_zero.mpr (by positivity)

-- The parent cell of a negative index also uses Euclidean division.
theorem parentCell (m : ℕ) (k : ℤ) : toothCell (m+1) k ⊆ toothCell m (k/4) := by
  have A : 4 * ((k/4 : ℤ) : ℝ) ≤ k := by
    exact_mod_cast (show 4 * (k/4) ≤ k by omega)
  have B : (k : ℝ) + 1 ≤ 4 * (((k/4 : ℤ) : ℝ) + 1) := by
    exact_mod_cast (show k+1 ≤ 4 * (k/4+1) by omega)
  intro t i
  change 4^(m+1) * t ∈ halfCell k at i
  rw [pow_succ, halfCell, mem_Icc] at i
  change 4^m * t ∈ halfCell (k/4)
  rw [halfCell, mem_Icc]
  constructor <;> linarith [i.1, i.2]

theorem GoodStep.coarser (H : GoodStep x n h) (l : m ≤ n) :
    ∃ k : ℤ, x ∈ toothCell m k ∧ x+h ∈ toothCell m k := by
  suffices ∀ r : ℕ, m ≤ r → (∃ k, x ∈ toothCell r k ∧ x+h ∈ toothCell r k) →
      ∃ k, x ∈ toothCell m k ∧ x+h ∈ toothCell m k from this n l H.2
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact id
  | succ r _ ih =>
    rintro ⟨k, a, b⟩
    exact ih ⟨k/4, parentCell r k a, parentCell r k b⟩

abbrev sec (f : ℝ → ℝ) (x h : ℝ) := (f (x+h) - f x) / h

theorem p366_l61 (H : GoodStep x n h) (l : m ≤ n) :
    ∃ k : ℤ, uIcc x (x+h) ⊆ toothCell m k ∧
      (sec (p366_l22 m) x h = 1 ∨ sec (p366_l22 m) x h = -1) ∧
      ∀ t ∈ uIcc x (x+h), p366_l22 m t - p366_l22 m x = sec (p366_l22 m) x h * (t-x) := by
  obtain ⟨k, a, b⟩ := H.coarser l
  have M : Monotone (fun t : ℝ => 4^m * t) :=
    fun _ _ e => mul_le_mul_of_nonneg_left e (by positivity)
  have I : uIcc (4^m*x) (4^m*(x+h)) ⊆ halfCell k :=
    uIcc_subset_Icc (show 4^m*x ∈ halfCell k from a) (show 4^m*(x+h) ∈ halfCell k from b)
  have C : uIcc x (x+h) ⊆ toothCell m k := fun _ i => I (M.mapsTo_uIcc i)
  obtain ⟨s, hs, E⟩ := (p366_l23 m).2.1 k
  have q : sec (p366_l22 m) x h = s := by
    rw [sec, E _ a _ b, add_sub_cancel_left, mul_div_cancel_right₀ _ H.ne]
  refine ⟨k, C, q.symm ▸ hs, fun t i => ?_⟩
  rw [q, E _ a _ (C i)]

theorem p366_l54 (H : GoodStep x n h) :
    sec (p366_l22 n) x h = sec p366_l20 (4^n*x) (4^n*h) ∧
    (sec (p366_l22 n) x h = 1 ∨ sec (p366_l22 n) x h = -1) := by
  obtain ⟨_, _, s, _⟩ := p366_l61 H le_rfl
  refine ⟨?_, s⟩
  simp only [sec, p366_l22, mul_add, ← sub_div, div_div]

theorem p367_l03 (H : GoodStep x n h) (l : n < m) :
    let d := (4 : ℤ)^(m-n-1)
    4^m*(x+h) - 4^m*x = (d : ℝ) ∨ 4^m*(x+h) - 4^m*x = ((-d : ℤ) : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m from l)
  dsimp only
  rw [show n+1+r-n-1 = r by omega]
  push_cast
  rcases H.1 with a | a
  · left; rw [a, pow_add]; field_simp <;> ring
  · right; rw [a, pow_add]; field_simp <;> ring

theorem p367_l04 : Function.Periodic p366_l20 1 := by
  intro t
  rw [(p366_l20_inf (t+1)).2, (p366_l20_inf t).2, round_add_one, Int.cast_add, Int.cast_one]
  congr 1
  ring

theorem p367_l05 (H : GoodStep x n h) (l : n < m) :
    p366_l22 m (x+h) - p366_l22 m x = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, 4^m*(x+h) - 4^m*x = (z : ℝ) := by
    rcases p367_l03 H l with e | e <;> exact ⟨_, e⟩
  have e : 4^m*(x+h) = 4^m*x + (z : ℝ)*1 := by linarith
  unfold p366_l22
  rw [e, p367_l04.int_mul z (4^m*x), sub_self]

theorem p367_l06 (H : GoodStep x n h) :
    sec p366_l46 x h = ∑ m ∈ Finset.range (n+1), sec (p366_l22 m) x h := by
  have t : (∑' m, (p366_l22 m (x+h) - p366_l22 m x)) =
      ∑ m ∈ Finset.range (n+1), (p366_l22 m (x+h) - p366_l22 m x) := by
    apply tsum_eq_sum
    intro m hm
    rw [Finset.mem_range] at hm
    exact p367_l05 H (by omega)
  unfold sec p366_l46
  rw [← (p366_l47.1 (x+h)).tsum_sub (p366_l47.1 x), t, Finset.sum_div]

theorem signedSum (u : ℕ → ℝ) (k : ℕ) (H : ∀ i < k, u i = 1 ∨ u i = -1) :
    ∃ z : ℤ, (∑ i ∈ Finset.range k, u i) = (z : ℝ) ∧ z % 2 = (k : ℤ) % 2 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, e, p⟩ := ih (fun i hi => H i (by omega))
    rw [Finset.sum_range_succ, e]
    rcases H k (by omega) with a | a
    · exact ⟨z+1, by simp [a], by omega⟩
    · exact ⟨z-1, by simp [a, sub_eq_add_neg], by omega⟩

theorem p367_l10 (H : GoodStep x n h) : ∃ z : ℤ, sec p366_l46 x h = (z : ℝ) ∧
    (Even n → Odd z) ∧ (Odd n → Even z) := by
  rw [p367_l06 H]
  obtain ⟨z, e, p⟩ := signedSum (fun i => sec (p366_l22 i) x h) (n+1) (fun i hi => by
    obtain ⟨_, _, s, _⟩ := p366_l61 (m := i) H (by omega)
    exact s)
  refine ⟨z, e, ?_⟩
  simp only [Nat.even_iff, Nat.odd_iff, Int.even_iff, Int.odd_iff]
  omega

theorem p367_l11 (x L : ℝ) : ¬ Tendsto (sec p366_l46 x) (𝓝[≠] 0) (𝓝 L) := by
  intro lim
  choose h H using p366_l50 x
  have t : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, .of_forall fun n => (H n).ne⟩
    intro ε hε
    have T := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [T.eventually (Iio_mem_nhds hε)] with n hn
    change (4 : ℝ)⁻¹ ^ (n+1) < ε at hn
    rw [inv_pow] at hn
    rcases (H n).1 with e | e <;>
      simpa [Real.dist_eq, e, one_div, abs_of_pos (by positivity : 0 < ((4 : ℝ)^(n+1))⁻¹)] using hn
  obtain ⟨N, b⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (lim.comp t) (1/2) (by norm_num))
  obtain ⟨i, hi, oi, _⟩ := p367_l10 (H (2*N))
  obtain ⟨j, hj, _, ej⟩ := p367_l10 (H (2*N+1))
  have a := b (2*N) (by omega)
  have c := b (2*N+1) (by omega)
  rw [Function.comp_apply, hi, Real.dist_eq, abs_lt] at a
  rw [Function.comp_apply, hj, Real.dist_eq, abs_lt] at c
  have u : i < j+1 := by exact_mod_cast (show (i : ℝ) < j+1 by linarith [a.2, c.1])
  have v : j < i+1 := by exact_mod_cast (show (j : ℝ) < i+1 by linarith [a.1, c.2])
  have p := Int.odd_iff.mp (oi (Nat.even_iff.mpr (by omega)))
  have q := Int.even_iff.mp (ej (Nat.odd_iff.mpr (by omega)))
  omega

theorem p367_l14 : Continuous p366_l46 ∧ ∀ x, ¬ DifferentiableAt ℝ p366_l46 x := by
  refine ⟨p366_l47.2.2, fun x d => p367_l11 x (deriv p366_l46 x) ?_⟩
  change Tendsto (fun t => (p366_l46 (x+t) - p366_l46 x) / t) (𝓝[≠] 0) (𝓝 (deriv p366_l46 x))
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    hasDerivAt_iff_tendsto_slope_zero.mp d.hasDerivAt

abbrev SignedQuarterStep := @p366_l50
abbrev RescaledLevelSecant := @p366_l54
abbrev LowerFrequencySecants := @p366_l61
abbrev IntegralHighFrequencyShift := @p367_l03
abbrev SawtoothUnitPeriod := @p367_l04
abbrev HigherTeethCancel := @p367_l05
abbrev FiniteSawtoothSecant := @p367_l06
abbrev AlternatingSecantParity := @p367_l10
abbrev NoSawtoothSecantLimit := @p367_l11
abbrev ContinuousNowhereDifferentiableSawtoothSum := @p367_l14

end
end Bartle.RealAnalysis.AppendixE
