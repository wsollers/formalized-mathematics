import Tao.Analysis2.Chapter01.Convergence
import Tao.Analysis2.Chapter01.FiniteMetrics
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! §1.1. Concrete distances, specializations of ℓᵖ, and finite-dimensional limits. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology Finset
open scoped ENNReal

variable {n : ℕ}

theorem p018_l03 : euclideanDistance ![1, 6] ![4, 2] = 5 := by
  norm_num [euclideanDistance, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq]

abbrev EuclideanExample := p018_l03

theorem p018_l25 : taxicabDistance ![1, 6] ![4, 2] = 7 := by
  norm_num [taxicabDistance, Fin.sum_univ_two]

abbrev TaxicabExample := p018_l25

def binaryVector (b : Fin n → Bool) : Coordinates n := fun i => if b i then 1 else 0

theorem remark_1_1_8 (a b : Fin n → Bool) :
    taxicabDistance (binaryVector a) (binaryVector b) =
      ((univ.filter (fun i => a i ≠ b i)).card : ℝ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  unfold binaryVector
  cases a i <;> cases b i <;> norm_num

abbrev HammingDistance := @remark_1_1_8

theorem p018_l39 :
    taxicabDistance (binaryVector ![true, false, false, true, false])
      (binaryVector ![true, false, true, false, true]) = 3 := by
  rw [remark_1_1_8]
  norm_cast

abbrev HammingExample := p018_l39

theorem p019_l08 : supDistance ![1, 6] ![4, 2] = 4 := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i <;> norm_num
  · have h := coordinate_le_sup ![1, 6] ![4, 2] 1
    norm_num at h
    exact h

abbrev SupExample := p019_l08

def asLp (p : ℝ≥0∞) (x : Coordinates n) : PiLp p (fun _ : Fin n => ℝ) :=
  WithLp.toLp p x

theorem remark_1_1_10 (x y : Coordinates n) :
    dist (asLp 1 x) (asLp 1 y) = taxicabDistance x y ∧
    dist (asLp 2 x) (asLp 2 y) = euclideanDistance x y ∧
    dist (asLp ∞ x) (asLp ∞ y) = supDistance x y := by
  rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L2, PiLp.dist_eq_iSup]
  simp only [Real.dist_eq, sq_abs]
  exact ⟨rfl, rfl, rfl⟩

abbrev LpSpecializations := @remark_1_1_10

theorem supDistance_eq_dist [NeZero n] (x y : Coordinates n) :
    supDistance x y = dist x y := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff dist_nonneg).mp le_rfl i
  · apply dist_pi_le_iff'.mpr
    intro i
    rw [Real.dist_eq]
    exact coordinate_le_sup _ _ _

theorem proposition_1_1_18 [NeZero n] (m : ℤ) (u : ℕ → Coordinates n) (x : Coordinates n) :
    (ConvergesIn euclideanDistance m u x ↔ ConvergesIn taxicabDistance m u x) ∧
    (ConvergesIn taxicabDistance m u x ↔ ConvergesIn supDistance m u x) ∧
    (ConvergesIn supDistance m u x ↔ ∀ i, RealConvergence m (fun k => u k i) (x i)) := by
  have hs : ConvergesIn supDistance m u x ↔ ∀ i, RealConvergence m (fun k => u k i) (x i) := by
    rw [show (supDistance (n := n)) = dist from funext fun a => funext (supDistance_eq_dist a),
      convergenceBridge, tendsto_pi_nhds]
    simp_rw [realConvergence_iff]
  have he : ConvergesIn euclideanDistance m u x → ConvergesIn supDistance m u x := by
    intro h ε hε
    obtain ⟨N, hm, hN⟩ := h ε hε
    exact ⟨N, hm, fun k hk => (equation_1_2 _ _).2.trans (hN k hk)⟩
  have ht : ConvergesIn taxicabDistance m u x → ConvergesIn euclideanDistance m u x := by
    intro h ε hε
    obtain ⟨N, hm, hN⟩ := h ε hε
    exact ⟨N, hm, fun k hk => (equation_1_1 _ _).1.trans (hN k hk)⟩
  have hu : ConvergesIn supDistance m u x → ConvergesIn taxicabDistance m u x := by
    intro h ε hε
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    obtain ⟨N, hm, hN⟩ := h (ε / n) (div_pos hε hn)
    refine ⟨N, hm, fun k hk => ?_⟩
    calc
      _ ≤ ∑ _ : Fin n, ε / (n : ℝ) :=
          sum_le_sum fun i _ => (coordinate_le_sup (u k) x i).trans (hN k hk)
      _ = ε := by simp [mul_div_cancel₀ _ hn.ne']
  exact ⟨⟨hu ∘ he, ht⟩, ⟨he ∘ ht, hu⟩, hs⟩

abbrev CoordinateConvergence := @proposition_1_1_18
abbrev exercise_1_1_12 := @proposition_1_1_18
abbrev VerifyCoordinateConvergence := @exercise_1_1_12

def reciprocalPair (k : ℕ) : Coordinates 2 := fun _ => 1 / (k : ℝ)

theorem p020_l35 (k : ℕ) (hk : 1 ≤ k) :
    euclideanDistance (reciprocalPair k) 0 = √2 / k ∧
    taxicabDistance (reciprocalPair k) 0 = 2 / k ∧
    supDistance (reciprocalPair k) 0 = 1 / k ∧
    discreteDistance (reciprocalPair k) 0 = 1 := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hne : reciprocalPair k ≠ 0 := by
    intro h
    have hz : 1 / (k : ℝ) = 0 := congrFun h 0
    exact (div_pos zero_lt_one hp).ne' hz
  simp only [euclideanDistance, taxicabDistance, supDistance, discreteDistance, if_neg hne,
    reciprocalPair, Pi.zero_apply, sub_zero, Fin.sum_univ_two, abs_of_pos (div_pos zero_lt_one hp),
    ciSup_const, and_true]
  constructor
  · rw [← two_mul, div_pow, one_pow, ← mul_div_assoc, mul_one, Real.sqrt_div (by norm_num),
      Real.sqrt_sq hp.le]
  · rw [← add_div]
    norm_num

abbrev ReciprocalDistances := p020_l35

theorem example_1_1_17 :
    ConvergesIn euclideanDistance 1 reciprocalPair 0 ∧
    ConvergesIn taxicabDistance 1 reciprocalPair 0 ∧
    ConvergesIn supDistance 1 reciprocalPair 0 ∧
    ¬ ConvergesIn discreteDistance 1 reciprocalPair 0 := by
  have h (c : ℝ) (d : Coordinates 2 → Coordinates 2 → ℝ) (hd : MetricLaws d)
      (heq : ∀ k ≥ 1, d (reciprocalPair k) 0 = c / k) : ConvergesIn d 1 reciprocalPair 0 := by
    rw [p020_l06 hd]
    have hlim : Tendsto (fun k : ℕ => c * (1 / (k : ℝ))) atTop (𝓝 (c * 0)) :=
      tendsto_one_div_atTop_nhds_zero_nat.const_mul c
    rw [mul_zero] at hlim
    exact hlim.congr' (eventually_atTop.2 ⟨1, fun k hk => by simp only [heq k hk, mul_one_div]⟩)
  refine ⟨h (√2) _ (example_1_1_6 _) (fun k hk => (p020_l35 k hk).1),
    h 2 _ (example_1_1_7 _) (fun k hk => (p020_l35 k hk).2.1),
    h 1 _ (example_1_1_9 _) (fun k hk => (p020_l35 k hk).2.2.1), ?_⟩
  intro hc
  obtain ⟨N, hm, hN⟩ := hc (1 / 2) (by norm_num)
  have := hN N le_rfl
  rw [(p020_l35 N (by omega)).2.2.2] at this
  norm_num at this

abbrev ReciprocalPairLimits := example_1_1_17

theorem p021_l55 : ¬ ∃ x, ConvergesIn discreteDistance 1 reciprocalPair x := by
  rintro ⟨x, hx⟩
  obtain ⟨N, hm, hN⟩ := proposition_1_1_19.mp hx
  have he : ConvergesIn euclideanDistance 1 reciprocalPair x := by
    intro ε hε
    exact ⟨N, hm, fun k hk => by rw [hN k hk, (example_1_1_6 2).self]; exact hε.le⟩
  have heq := proposition_1_1_20 (example_1_1_6 2) he example_1_1_17.1
  exact example_1_1_17.2.2.2 (heq ▸ hx)

abbrev ReciprocalPairNoDiscreteLimit := p021_l55

end
end Tao.Analysis2.Chapter01
