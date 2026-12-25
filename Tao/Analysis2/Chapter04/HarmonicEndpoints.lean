import Tao.Analysis2.Chapter04.GeometricEndpoints

/-! Exercise 4.1.2(b,c) (PDF 81). Give degree n > 0 the coefficient 1/n.
Compare harmonic blocks at 1 and bound alternating tails at −1. Reflect
the series to obtain the reverse endpoint behavior. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Filter Topology
open scoped ENNReal

def harmonicTerm (i : ℕ) := ((i+1:ℕ):ℝ)⁻¹

lemma harmonicTermPositive (i : ℕ) : 0 < harmonicTerm i := by
  unfold harmonicTerm
  positivity

lemma harmonicTermDecreases : Antitone harmonicTerm := by
  intro i j before
  unfold harmonicTerm
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ before)

/-- A block of n terms after the nth partial sum has sum at least 1/2. -/
lemma harmonicDivergence : ¬ NumericalSeriesConverges harmonicTerm := by
  rintro ⟨L, limit⟩
  let partialSum (n : ℕ) := ∑ i ∈ Finset.range n, harmonicTerm i
  have tends : ConvergesIn RealDistance 0 partialSum L := convergenceBridge.mpr limit
  obtain ⟨N, close⟩ := lemma_1_4_7 example_1_1_4 tends (1/2) (by norm_num)
  let n := N+1
  have positive : 0 < (n:ℝ) := by exact_mod_cast Nat.succ_pos N
  have block : 1/2 ≤ ∑ i ∈ Finset.range n, harmonicTerm (n+i) := by
    calc
      (1:ℝ)/2 = ∑ _i ∈ Finset.range n, (2*(n:ℝ))⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have before := Finset.mem_range.mp hi
        unfold harmonicTerm
        apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
        exact_mod_cast (show n+i+1 ≤ 2*n by omega)
  have small : |partialSum (n+n) - partialSum n| < 1/2 := close (n+n) (by omega) n (by omega)
  unfold partialSum at small
  rw [Finset.sum_range_add, add_sub_cancel_left] at small
  exact small.not_ge (block.trans (le_abs_self _))

/-- Multiplying a finite alternating tail by the first sign puts it
between zero and its first magnitude. -/
lemma alternatingConvergence {u : ℕ → ℝ} (positive : ∀ i, 0 ≤ u i) (decreasing : Antitone u)
    (zero : Tendsto u atTop (𝓝 0)) :
    NumericalSeriesConverges (fun i => u i * (-1)^(i+1)) := by
  let term (i : ℕ) := u i * (-1)^(i+1)
  let partialSum (n : ℕ) := ∑ i ∈ Finset.range n, term i
  have signedTail (k n : ℕ) :
      (-1:ℝ)^(k+1) * (partialSum (k+n) - partialSum k) ∈ Set.Icc 0 (u k) := by
    induction n generalizing k with
    | zero => simp [positive]
    | succ n previous =>
      have step : partialSum (k+1) = partialSum k + term k := Finset.sum_range_succ term k
      have estimate := previous (k+1)
      have split : (-1:ℝ)^(k+1) * (partialSum (k+(n+1)) - partialSum k) =
          u k - (-1:ℝ)^(k+1+1) * (partialSum (k+1+n) - partialSum (k+1)) := by
        have sign : (-1:ℝ)^(k+1) * (-1)^(k+1) = 1 := by rw [← mul_pow]; simp
        rw [show k+(n+1) = k+1+n by omega, step, pow_succ _ (k+1)]
        unfold term
        linear_combination u k * sign
      rw [split]
      exact ⟨sub_nonneg.mpr (estimate.2.trans (decreasing (Nat.le_succ k))),
        sub_le_self _ estimate.1⟩
  have tail (p q : ℕ) (before : p ≤ q) : |partialSum q - partialSum p| ≤ u p := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le before
    have bound := signedTail p n
    have magnitude := (abs_of_nonneg bound.1).trans_le bound.2
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using magnitude
  have cauchy : CauchyIn RealDistance partialSum := by
    intro ε positive
    obtain ⟨N, small⟩ := eventually_atTop.1 (zero.eventually (gt_mem_nhds positive))
    refine ⟨N, fun p hp q hq => ?_⟩
    rcases le_total q p with before | after
    · exact (tail q p before).trans_lt (small q hq)
    · rw [example_1_1_4.symm]
      exact (tail p q after).trans_lt (small p hp)
  obtain ⟨L, limit⟩ := example_1_4_11.1 _ cauchy
  exact ⟨L, convergenceBridge.mp limit⟩

lemma harmonicRootLimit :
    Tendsto (coefficientRoots (fun n => (n:ℝ)⁻¹)) atTop (𝓝 1) := by
  have limit := indexRootLimit.inv₀ one_ne_zero
  rw [inv_one] at limit
  apply limit.congr
  intro i
  rw [coefficientRootAt, abs_of_pos (by positivity), Real.inv_rpow (by positivity)]

theorem exercise_4_1_2_b :
    ∃ c, Radius c = 1 ∧ ¬ atUnitRadius c 1 ∧ atUnitRadius c (-1) := by
  let c (n : ℕ) := (n:ℝ)⁻¹
  have tail (x : ℝ) : atUnitRadius c x ↔
      NumericalSeriesConverges (fun i => harmonicTerm i * x^(i+1)) := by
    rw [atUnitRadius, ← convergenceAfterConstant]
    simp only [terms, PowerTerm, definition_4_1_1, c, harmonicTerm, sub_zero, Nat.add_comm 1]
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [Radius, definition_4_1_3, show c = (fun n : ℕ => (n:ℝ)⁻¹) from rfl,
      rootUpperLimitOfTendsto harmonicRootLimit, EReal.real_coe_toENNReal, ENNReal.ofReal_one, inv_one]
  · rw [tail]
    simpa using harmonicDivergence
  · apply (tail (-1)).mpr
    apply alternatingConvergence (fun i => (harmonicTermPositive i).le) harmonicTermDecreases
    unfold harmonicTerm
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

abbrev OnlyLeftEndpointConverges := exercise_4_1_2_b

/-- Reflection preserves the coefficient magnitudes and exchanges the
two endpoints. In fact the reflected terms at x equal the old terms at −x. -/
theorem reflectCoefficients (c : ℕ → ℝ) :
    Radius (fun n => c n * (-1)^n) = Radius c ∧
    ∀ x, atUnitRadius (fun n => c n * (-1)^n) x ↔ atUnitRadius c (-x) := by
  constructor
  · have sameRoots : coefficientRoots (fun n => c n * (-1)^n) = coefficientRoots c := by
      funext i
      rw [coefficientRootAt, coefficientRootAt, abs_mul, abs_pow]
      simp
    exact congrArg (fun u => (rootUpperLimit u).toENNReal⁻¹) sameRoots
  · intro x
    have reflected : terms 0 (fun n => c n * (-1)^n) x = terms 0 c (-x) := by
      funext i
      simp [terms, PowerTerm, definition_4_1_1, mul_assoc, ← mul_pow]
    unfold atUnitRadius
    rw [reflected]

theorem exercise_4_1_2_c :
    ∃ c, Radius c = 1 ∧ atUnitRadius c 1 ∧ ¬ atUnitRadius c (-1) := by
  obtain ⟨c, radius, divergesRight, convergesLeft⟩ := exercise_4_1_2_b
  obtain ⟨unchanged, reflected⟩ := reflectCoefficients c
  refine ⟨fun n => c n * (-1)^n, unchanged.trans radius, (reflected 1).mpr convergesLeft, ?_⟩
  intro converges
  exact divergesRight (by simpa using (reflected (-1)).mp converges)

abbrev OnlyRightEndpointConverges := exercise_4_1_2_c

end

end Tao.Analysis2.Chapter04
