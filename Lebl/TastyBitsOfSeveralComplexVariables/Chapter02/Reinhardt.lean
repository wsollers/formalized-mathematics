import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.HolomorphicHull
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.PowerSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter Chapter01
open scoped Topology
variable {n : ℕ}

abbrev p102_l16 := @p025_l06
abbrev ReinhardtCompleteness := @p102_l16

def p102_l19 (U : Set (Space n)) :=
  p025_l06 U ∧ ∃ C : Set (Fin n → ℝ), Convex ℝ C ∧
    ∀ z : Space n, (∀ i, z i ≠ 0) → (z ∈ U ↔ (fun i => Real.log ‖z i‖) ∈ C)
abbrev LogarithmicallyConvex := @p102_l19

def p102_l25 (a : Fin n → ℝ) (β : ℝ) :=
  {z : Space n | (∏ i, ‖z i‖ ^ a i) < Real.exp β}
abbrev WeightedReinhardtRegion := @p102_l25

def p102_l38 (a : Fin n → ℝ) (β : ℝ) (z : Space n) (k : ℕ) : ℂ :=
  (↑(Real.exp (-((k:ℝ)*β))) : ℂ) * ∏ i, (z i) ^ ⌈(k:ℝ)*a i⌉₊
abbrev RoundedMonomialTerm := @p102_l38

private def lowerFactor (a x : ℝ) := if a = 0 then 1 else min 1 x

private lemma rounded_factor {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (k : ℕ) :
    (x ^ a)^k * lowerFactor a x ≤ x ^ ⌈(k:ℝ) * a⌉₊ ∧
    x ^ ⌈(k:ℝ) * a⌉₊ ≤ (x ^ a)^k * max 1 x := by
  by_cases e : a = 0
  · simp [e,lowerFactor]
  rw [lowerFactor,if_neg e,← Real.rpow_mul_natCast hx,mul_comm a,
    ← Real.rpow_natCast x ⌈(k:ℝ)*a⌉₊]
  have z : 0 ≤ (k:ℝ) * a := mul_nonneg (by positivity) ha
  have l := Nat.le_ceil ((k:ℝ) * a)
  have u := (Nat.ceil_lt_add_one z).le
  rcases le_total x 1 with b|b
  · rw [min_eq_right b,max_eq_left b,mul_one,← Real.rpow_add_one' hx (by linarith : (k:ℝ)*a+1 ≠ 0)]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge' hx b (z.trans l) u,
      Real.rpow_le_rpow_of_exponent_ge' hx b z l⟩
  · rw [min_eq_left b,max_eq_right b,mul_one,← Real.rpow_add_one' hx (by linarith : (k:ℝ)*a+1 ≠ 0)]
    exact ⟨Real.rpow_le_rpow_of_exponent_le b l,Real.rpow_le_rpow_of_exponent_le b u⟩

private theorem rounded_summable (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (β : ℝ) (z : Space n) :
    Summable (fun k => ‖p102_l38 a β z k‖) ↔ z ∈ p102_l25 a β := by
  let P := ∏ i, ‖z i‖ ^ a i
  let q := P / Real.exp β
  let L := ∏ i, lowerFactor (a i) ‖z i‖
  let H := ∏ i, max 1 ‖z i‖
  have g (i) : 0 ≤ ‖z i‖ ^ a i := Real.rpow_nonneg (norm_nonneg _) _
  have l (i) : 0 ≤ lowerFactor (a i) ‖z i‖ := by unfold lowerFactor; split <;> positivity
  have q0 : 0 ≤ q := div_nonneg (Finset.prod_nonneg fun i _ => g i) (Real.exp_pos _).le
  have bounds (k : ℕ) : q^k * L ≤ ‖p102_l38 a β z k‖ ∧ ‖p102_l38 a β z k‖ ≤ q^k * H := by
    have factor (i) := rounded_factor (ha i) (norm_nonneg (z i)) k
    have e : ‖p102_l38 a β z k‖ =
        (Real.exp β ^ k)⁻¹ * ∏ i, ‖z i‖ ^ ⌈(k:ℝ)*a i⌉₊ := by
      simp [p102_l38,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),Real.exp_neg,Real.exp_nat_mul,norm_prod,norm_pow]
    have eq : q^k = (Real.exp β ^ k)⁻¹ * ∏ i, (‖z i‖ ^ a i)^k := by
      rw [Finset.prod_pow,← div_eq_inv_mul,← div_pow]
    rw [e,eq,mul_assoc,mul_assoc]
    unfold L H
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact ⟨mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ =>
      mul_nonneg (pow_nonneg (g i) _) (l i)) (fun i _ => (factor i).1)) (by positivity),
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => by positivity)
        (fun i _ => (factor i).2)) (by positivity)⟩
  change _ ↔ P < Real.exp β
  rw [← div_lt_one (Real.exp_pos β)]
  change _ ↔ q < 1
  constructor
  · intro s
    by_contra! h
    have pp : 0 < P := (Real.exp_pos β).trans_le ((one_le_div (Real.exp_pos β)).mp h)
    have aL : 0 < L := by
      apply Finset.prod_pos
      intro i hi
      unfold lowerFactor
      split
      · exact one_pos
      next hn =>
        apply lt_min one_pos
        apply norm_pos_iff.mpr
        intro e
        exact pp.ne' (Finset.prod_eq_zero hi (by simp [e,Real.zero_rpow hn]))
    obtain ⟨k,hk⟩ := (s.tendsto_atTop_zero.eventually (gt_mem_nhds aL)).exists
    exact hk.not_ge ((le_mul_of_one_le_left aL.le (one_le_pow₀ h)).trans (bounds k).1)
  · intro h
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (bounds k).2)
      ((summable_geometric_of_lt_one q0 h).mul_right H)

theorem exercise_2_6_19 (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (β : ℝ) :
    (∀ z, Summable (p102_l38 a β z) ↔ z ∈ p102_l25 a β) ∧
    interior {z | Summable (fun k => ‖p102_l38 a β z k‖)} = p102_l25 a β := by
  have c : Continuous (fun z : Space n => ∏ i, ‖z i‖ ^ a i) :=
    continuous_finset_prod _ fun i _ => (continuous_apply i).norm.rpow_const
      (fun _ => Or.inr (ha i))
  have o : IsOpen (p102_l25 a β) := isOpen_lt c continuous_const
  refine ⟨fun z => summable_norm_iff.symm.trans (rounded_summable a ha β z),?_⟩
  rw [show {z | Summable (fun k => ‖p102_l38 a β z k‖)} = p102_l25 a β from
    Set.ext (rounded_summable a ha β),o.interior_eq]
abbrev RoundedSeriesRegion := @exercise_2_6_19

theorem p102_l52 {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 0 < k) :
    0 ≤ ((⌈(k:ℝ)*a⌉₊:ℕ):ℝ) / k - a ∧
    ((⌈(k:ℝ)*a⌉₊:ℕ):ℝ) / k - a < 1 / (k:ℝ) := by
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [sub_nonneg,le_div_iff₀ p,sub_lt_iff_lt_add,div_lt_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  exact ⟨by simpa [mul_comm] using Nat.le_ceil ((k:ℝ)*a),
    by simpa [add_comm,mul_comm] using Nat.ceil_lt_add_one (mul_nonneg p.le ha)⟩
abbrev RoundingError := @p102_l52

theorem p102_l56_counterexample : (0 : ℝ) < Real.exp 0 ∧
    ¬ ∃ ε : ℝ, 0 < ε ∧ (1+ε)*0 = Real.exp 0 := by simp
abbrev ZeroProductHintFailure := p102_l56_counterexample

-- Only coordinates carrying positive weight obstruct the scaling in
-- Lebl's hint. At a zero of such a coordinate the series stops at k = 0.
theorem p102_l56_corrected {a : Fin n → ℝ} (weights : ∀ i, 0 ≤ a i)
    {β : ℝ} {z : Space n} (inside : z ∈ p102_l25 a β) :
    ((∃ ε : ℝ, 0 < ε ∧ (1 + ε) * (∏ i, ‖z i‖ ^ a i) = Real.exp β) ↔
      ∀ i, 0 < a i → z i ≠ 0) ∧
    ((∃ i, 0 < a i ∧ z i = 0) → ∀ k : ℕ, 0 < k → p102_l38 a β z k = 0) := by
  constructor
  · constructor
    · rintro ⟨ε, _, scale⟩ i positive zero
      have vanishes : (∏ j, ‖z j‖ ^ a j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [zero, norm_zero, Real.zero_rpow positive.ne'])
      rw [vanishes, mul_zero] at scale
      exact (Real.exp_pos β).ne scale
    intro nonzero
    let P := ∏ i, ‖z i‖ ^ a i
    have positive : 0 < P := by
      apply Finset.prod_pos
      intro i _
      rcases (weights i).eq_or_lt with inactive | active
      · rw [← inactive, Real.rpow_zero]
        exact one_pos
      exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (nonzero i active)) _
    refine ⟨Real.exp β / P - 1, sub_pos.mpr ((one_lt_div positive).mpr inside), ?_⟩
    rw [add_sub_cancel, div_mul_cancel₀ _ positive.ne']
  rintro ⟨i, positive, zero⟩ k hk
  have exponent : 0 < ⌈(k : ℝ) * a i⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hk) positive)
  have vanishes : (∏ j, z j ^ ⌈(k : ℝ) * a j⌉₊) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [zero, zero_pow exponent.ne'])
  rw [p102_l38, vanishes, mul_zero]
abbrev RoundedSeriesScalingCriterion := @p102_l56_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
