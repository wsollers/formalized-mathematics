import Zorich.MathematicalAnalysis1.AppendixB.Cycles
import Zorich.MathematicalAnalysis1.AppendixB.Rates
import Zorich.MathematicalAnalysis1.AppendixB.Roots
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Normed

namespace Zorich.MathematicalAnalysis1.AppendixF
noncomputable section
open Function Filter Topology Set AppendixB

-- F.2. The sign choice for the weight includes variable, inverse-slope steps.
theorem p607_l29 (f w : ℝ → ℝ) (x : ℝ) (hw : w x ≠ 0) :
    (f x = 0 ↔ w x * f x = 0) ∧
    (w x * f x = 0 ↔ x = x + w x * f x) := by
  exact ⟨p587_l05 _ _ _ hw, fun h => by rw [h, add_zero], fun h => add_eq_left.mp h.symm⟩
abbrev AdditiveResidualTest := @p607_l29

theorem p607_l16 {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    let u := fun n : ℕ => (NewtonStep (fun t : ℝ => t^2 - a))^[n] x
    (∀ n, 0 < u n ∧ u (n+1) = (u n + a/u n)/2) ∧
      Tendsto u atTop (𝓝 (Real.sqrt a)) := by
  intro u
  obtain ⟨h, t⟩ := p589_l05 2 (by decide) ha hx
  refine ⟨fun n => ⟨(h n).1, ?_⟩, ?_⟩
  · refine (h n).2.trans ?_
    norm_num [u]
    <;> ring
  · rw [Real.sqrt_eq_rpow]
    simpa [one_div] using t
abbrev PositiveSquareRootByTangents := @p607_l16

def rootTwo (n : ℕ) := (NewtonStep (fun t : ℝ => t^2 - 2))^[n] (3/2)

-- A priori error places, and an exact test for shared *truncated* decimal digits.
theorem p607_l18 (n : ℕ) :
    Real.sqrt 2 ≤ rootTwo n ∧ rootTwo n - Real.sqrt 2 < (1/10 : ℝ)^(2^n : ℕ) ∧
      (∀ k : ℕ, k ≤ 2^n → |rootTwo n - Real.sqrt 2| < (1/10 : ℝ)^k) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr := Real.sqrt_nonneg 2
  have b : Real.sqrt 2 ≤ rootTwo n ∧ rootTwo n - Real.sqrt 2 < (1/10 : ℝ)^(2^n : ℕ) := by
    induction n with
    | zero =>
      change Real.sqrt 2 ≤ (3/2:ℝ) ∧ (3/2:ℝ) - Real.sqrt 2 < (1/10:ℝ)^(2^0 : ℕ)
      constructor <;> norm_num <;> nlinarith
    | succ n ih =>
      have e : rootTwo (n+1) - Real.sqrt 2 = (rootTwo n - Real.sqrt 2)^2 / (2*rootTwo n) :=
        ((p589_l16_corrected (by norm_num : (0:ℝ) < 3/2)).1 n).2.2
      have d : 1 ≤ 2*rootTwo n := by nlinarith [ih.1]
      rw [← sub_nonneg, e, pow_succ (2:ℕ), pow_mul]
      exact ⟨div_nonneg (sq_nonneg _) (by linarith),
        (div_le_self (sq_nonneg _) d).trans_lt
          (pow_lt_pow_left₀ ih.2 (sub_nonneg.mpr ih.1) (by decide))⟩
  refine ⟨b.1, b.2, fun k hk => ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr b.1)]
  exact b.2.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
abbrev SquareRootTwoGuaranteedPlaces := @p607_l18

theorem p607_l20 (n k : ℕ) :
    let m := ⌊10^k * rootTwo n⌋
    m = ⌊(10:ℝ)^k * Real.sqrt 2⌋ ↔ (m:ℝ)^2 ≤ 2 * (10:ℝ)^(2*k) := by
  intro m
  have hu : (10:ℝ)^k * Real.sqrt 2 < (m:ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left (p607_l18 n).1 (by positivity)).trans_lt (Int.lt_floor_add_one _)
  have hp : (0:ℝ) ≤ (m:ℝ) := by
    have := (Real.sqrt_nonneg 2).trans (p607_l18 n).1
    have hm : (0:ℤ) ≤ m := Int.floor_nonneg.mpr (mul_nonneg (by positivity) this)
    exact_mod_cast hm
  rw [eq_comm, Int.floor_eq_iff, and_iff_left hu, Nat.mul_comm 2 k, pow_mul]
  have hs : ((10:ℝ)^k * Real.sqrt 2)^2 = 2 * ((10:ℝ)^k)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  rw [← hs]
  exact (sq_le_sq₀ hp (by positivity)).symm
abbrev ExactDecimalPrefixBySquaring := @p607_l20

theorem p607_l21 :
    rootTwo 0 = 3/2 ∧ rootTwo 1 = 17/12 ∧ rootTwo 2 = 577/408 ∧
      rootTwo 3 = 665857/470832 := by
  have step (n : ℕ) : rootTwo (n+1) = (rootTwo n + 2/rootTwo n)/2 :=
    ((p589_l16_corrected (by norm_num : (0:ℝ) < 3/2)).1 n).2.1
  have a : rootTwo 0 = 3/2 := rfl
  have b : rootTwo 1 = 17/12 := by rw [step 0, a]; norm_num
  have c : rootTwo 2 = 577/408 := by rw [step 1, b]; norm_num
  exact ⟨a, b, c, by rw [step 2, c]; norm_num⟩
abbrev FirstSquareRootTwoFractions := @p607_l21

def matchesThrough (n k : ℕ) :=
  ⌊(10:ℝ)^k * rootTwo n⌋ = ⌊(10:ℝ)^k * Real.sqrt 2⌋ ∧
    ⌊(10:ℝ)^(k+1) * rootTwo n⌋ ≠ ⌊(10:ℝ)^(k+1) * Real.sqrt 2⌋

private lemma checkPrefix (n k : ℕ) (a b : ℤ)
    (u : (a:ℝ) ≤ 10^k * rootTwo n ∧ 10^k * rootTwo n < (a:ℝ)+1)
    (v : (b:ℝ) ≤ 10^(k+1) * rootTwo n ∧ 10^(k+1) * rootTwo n < (b:ℝ)+1)
    (lo : (a:ℝ)^2 ≤ 2 * (10:ℝ)^(2*k))
    (hi : 2 * (10:ℝ)^(2*(k+1)) < (b:ℝ)^2) : matchesThrough n k := by
  refine ⟨(p607_l20 n k).mpr ?_, fun h => ?_⟩
  · simpa only [Int.floor_eq_iff.mpr u] using lo
  · exact hi.not_ge (by simpa only [Int.floor_eq_iff.mpr v] using (p607_l20 n (k+1)).mp h)

theorem p607_l21_digits :
    matchesThrough 0 0 ∧ matchesThrough 1 2 ∧ matchesThrough 2 5 ∧ matchesThrough 3 11 := by
  obtain ⟨a,b,c,d⟩ := p607_l21
  refine ⟨checkPrefix 0 0 1 15 ?_ ?_ ?_ ?_, checkPrefix 1 2 141 1416 ?_ ?_ ?_ ?_,
    checkPrefix 2 5 141421 1414215 ?_ ?_ ?_ ?_,
    checkPrefix 3 11 141421356237 1414213562374 ?_ ?_ ?_ ?_⟩ <;> norm_num [a,b,c,d]
abbrev FirstTruncationGains := @p607_l21_digits

theorem p607_l44_obstruction :
    let g := fun _ : ℝ => (0:ℝ)
    (∀ t, HasDerivAt g 0 t) ∧ g (g^[0] 1) ≠ g^[0] 1 :=
  ⟨fun _ => hasDerivAt_const _ _, zero_ne_one⟩
abbrev FirstIterationIsNotZeroth := @p607_l44_obstruction

theorem p607_l44_corrected {X : Type*} (g : X → X) (x : X) (n : ℕ) :
    g (g^[n] x) = g^[n+1] x := (iterate_succ_apply' g n x).symm
abbrev SuccessorIterationIndex := @p607_l44_corrected

-- The orbit need not exhaust the interval, or even induce a self-map of it.
theorem equation_f_4 {s : Set ℝ} (hs : Convex ℝ s) {g : ℝ → ℝ} {q : ℝ}
    (hd : ∀ t ∈ s, DifferentiableAt ℝ g t) (b : ∀ t ∈ s, |deriv g t| ≤ q)
    (hq : q < 1) (x : ℝ) (inside : ∀ n : ℕ, g^[n] x ∈ s) :
    let u := fun n : ℕ => g^[n] x
    (∀ n, dist (u (n+1)) (u (n+2)) ≤ q * dist (u n) (u (n+1))) ∧
      (∀ n, dist (u n) (u (n+1)) ≤ dist x (g x) * q^n) ∧ CauchySeq u := by
  intro u
  have step (n : ℕ) : dist (u (n+1)) (u (n+2)) ≤ q * dist (u n) (u (n+1)) := by
    have h := hs.norm_image_sub_le_of_norm_deriv_le hd
      (fun t ht => by simpa using b t ht) (inside (n+1)) (inside n)
    rw [show u (n+2) = g (u (n+1)) from iterate_succ_apply' _ _ _,
      show u (n+1) = g (u n) from iterate_succ_apply' _ _ _, dist_eq_norm, dist_eq_norm]
    simpa only [u, iterate_succ_apply'] using h
  have bound (n : ℕ) : dist (u n) (u (n+1)) ≤ dist x (g x) * q^n := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hq₀ := (abs_nonneg _).trans (b _ (inside 0))
      exact (step n).trans ((mul_le_mul_of_nonneg_left ih hq₀).trans_eq (by rw [pow_succ]; ring))
  exact ⟨step, bound, cauchySeq_of_le_geometric _ _ hq bound⟩
abbrev MeanValueOrbitEstimate := @equation_f_4

theorem equation_f_5 {X : Type*} [MetricSpace X] (u : ℕ → X) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq : q < 1)
    (h : ∀ i, dist (u i) (u (i+1)) ≤ dist (u 0) (u 1) * q^i) (n m : ℕ) :
    let I := Finset.Ico n (n+m)
    dist (u (n+m)) (u n) ≤ ∑ i ∈ I, dist (u i) (u (i+1)) ∧
    (∑ i ∈ I, dist (u i) (u (i+1))) ≤ (∑ i ∈ I, q^i) * dist (u 0) (u 1) ∧
    (∑ i ∈ I, q^i) * dist (u 0) (u 1) ≤ q^n / (1-q) * dist (u 0) (u 1) := by
  intro I
  refine ⟨by rw [dist_comm]; exact dist_le_Ico_sum_dist u (Nat.le_add_right _ _), ?_,
    mul_le_mul_of_nonneg_right (geom_sum_Ico_le_of_lt_one hq₀ hq) dist_nonneg⟩
  rw [mul_comm _ (dist _ _), Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
abbrev OrbitTailPolygon := @equation_f_5

theorem equation_f_6 {X : Type*} [MetricSpace X] (u : ℕ → X) {q : ℝ}
    (hq : q < 1) (h : ∀ i, dist (u i) (u (i+1)) ≤ dist (u 0) (u 1) * q^i)
    {x : X} (t : Tendsto u atTop (𝓝 x)) (n : ℕ) :
    dist x (u n) ≤ q^n / (1-q) * dist (u 1) (u 0) := by
  rw [dist_comm, dist_comm (u 1)]
  exact (dist_le_of_le_geometric_of_tendsto _ _ hq h t n).trans_eq (by ring)
abbrev OrbitLimitError := @equation_f_6

-- The three consecutive vertices describe a vertical and then horizontal segment.
theorem problem_f_1 {r : ℝ} (hr : |r| < 1) (c x : ℝ) :
    let g := fun t => c + r * (t-c)
    let u := fun n : ℕ => g^[n] x
    (∀ t, g t = t ↔ t = c) ∧ Tendsto u atTop (𝓝 c) ∧
    ∀ n, u n = c + r^n * (x-c) ∧
      ((u n, u (n+1)) : ℝ × ℝ) = (u n, g (u n)) ∧
      ((u (n+1), u (n+1)) : ℝ × ℝ) = (g (u n), g (u n)) := by
  intro g u
  have eq (n : ℕ) : u n = c + r^n * (x-c) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [show u (n+1) = g (u n) from iterate_succ_apply' _ _ _, ih, pow_succ]
      unfold g; ring
  refine ⟨fun t => ?_, ?_, fun n => ⟨eq n, ?_⟩⟩
  · have ne : r-1 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hr).2.ne
    unfold g
    constructor
    · intro h
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (r-1)*(t-c) = 0 by linarith)).resolve_left ne)
    · rintro rfl; ring
  · rw [show u = _ from funext eq]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (x-c)).const_add c
  · rw [show u (n+1) = g (u n) from iterate_succ_apply' _ _ _]
    exact ⟨rfl, rfl⟩
abbrev CobwebFromEitherSide := @problem_f_1

end
end Zorich.MathematicalAnalysis1.AppendixF
