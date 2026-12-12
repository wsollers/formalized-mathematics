import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Fields
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum

/-!
# The real field and positive roots, 1.19–1.21

SRC-000281, PDF 17–20. The existence witness is Mathlib's real field.
This does not implement the separate Dedekind-cut construction in the appendix.
-/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

theorem theorem_1_19 :
    ∃ (K : Type) (f : Field K) (o : LinearOrder K),
      letI := f
      letI := o
      IsStrictOrderedRing K ∧ LeastUpperBoundProperty K ∧
        ∃ ι : ℚ →+* K, Function.Injective ι ∧ StrictMono ι := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, ?_, Rat.castHom ℝ,
    Rat.cast_injective, Rat.cast_strictMono⟩
  intro E hne hb
  exact ⟨sSup E, isLUB_csSup hne hb⟩
abbrev CompleteOrderedFieldContainingRationalsExists := @theorem_1_19

def definition_P017L048 : Type := ℝ
abbrev RealNumbers := @definition_P017L048

theorem claim_P017L043 (p q : ℚ) :
    ((p + q : ℚ) : ℝ) = (p : ℝ) + (q : ℝ) ∧
    ((p * q : ℚ) : ℝ) = (p : ℝ) * (q : ℝ) ∧
    (0 < p → (0 : ℝ) < p) := by
  exact ⟨Rat.cast_add _ _, Rat.cast_mul _ _, Rat.cast_pos.mpr⟩
abbrev RationalEmbeddingPreservesOperationsAndPositivity := @claim_P017L043

theorem theorem_1_20a {x y : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, 0 < n ∧ y < n * x := by
  let A : Set ℝ := {z | ∃ n : ℕ, 0 < n ∧ z = n * x}
  by_contra hn
  have hb : BddAbove A := by
    refine ⟨y, ?_⟩
    rintro z ⟨n, hp, rfl⟩
    exact le_of_not_gt (fun h => hn ⟨n, hp, h⟩)
  have hne : A.Nonempty := ⟨x, 1, by decide, by simp⟩
  have hs := isLUB_csSup hne hb
  obtain ⟨z, ⟨m, hm, hzm⟩, hz⟩ := (lt_isLUB_iff hs).mp (sub_lt_self _ hx)
  have hnext : ((m + 1 : ℕ) : ℝ) * x ∈ A := ⟨m + 1, by omega, rfl⟩
  have hle := hs.1 hnext
  rw [Nat.cast_add, Nat.cast_one] at hle
  nlinarith
abbrev RealArchimedeanProperty := @theorem_1_20a

theorem theorem_1_20b {x y : ℝ} (h : x < y) : ∃ p : ℚ, x < p ∧ (p : ℝ) < y :=
  exists_rat_btwn h
abbrev RationalsAreDenseInReals := @theorem_1_20b

noncomputable def definition_P019L011 (x : ℝ) (n : ℕ) : ℝ := x ^ ((n : ℝ)⁻¹)
noncomputable abbrev PositiveNthRoot := @definition_P019L011

theorem theorem_1_21 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ∃! y : ℝ, 0 < y ∧ y ^ n = x := by
  have hp : 0 < PositiveNthRoot x n := Real.rpow_pos_of_pos hx _
  have he : (PositiveNthRoot x n) ^ n = x := Real.rpow_inv_natCast_pow hx.le hn.ne'
  refine ⟨PositiveNthRoot x n, ⟨hp, he⟩, ?_⟩
  intro y hy
  exact (pow_left_inj₀ hy.1.le hp.le hn.ne').mp (hy.2.trans he.symm)
abbrev UniquePositiveNthRootExists := @theorem_1_21

theorem claim_P019L013 {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := pow_lt_pow_left₀ hab ha.le hn.ne'
abbrev PositivePowersAreStrictlyIncreasing := @claim_P019L013

def definition_P019L016 (x : ℝ) (n : ℕ) : Set ℝ := {t | 0 < t ∧ t ^ n < x}
abbrev PositivePowerSublevelSet := @definition_P019L016

theorem claim_P019L019 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    x / (1 + x) ∈ PositivePowerSublevelSet x n := by
  have hd : 0 < 1 + x := by linarith
  have ht : 0 < x / (1 + x) := div_pos hx hd
  have ht1 : x / (1 + x) < 1 := (div_lt_one hd).mpr (by linarith)
  have htx : x / (1 + x) < x := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith [sq_pos_of_pos hx]
  refine ⟨ht, lt_of_le_of_lt ?_ htx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1.le)
abbrev PositivePowerSublevelSetExplicitMember := @claim_P019L019

theorem claim_P019L022 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    1 + x ∈ upperBounds (PositivePowerSublevelSet x n) := by
  rintro t ⟨ht, htp⟩
  by_contra h
  have ht1 : 1 ≤ t := by linarith [lt_of_not_ge h]
  have hpow := le_self_pow₀ ht1 hn.ne'
  linarith
abbrev PositivePowerSublevelSetExplicitUpperBound := @claim_P019L022

theorem identity_P019L030 (a b : ℝ) (n : ℕ) :
    b ^ n - a ^ n = (b - a) * ∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) :=
  ((Commute.all b a).mul_geom_sum₂ n).symm
abbrev DifferenceOfPowersFactorization := @identity_P019L030

theorem helper_powerDifferenceBound {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    b ^ (k + 1) - a ^ (k + 1) ≤ (b - a) * (k + 1 : ℕ) * b ^ k := by
  have hb : 0 < b := lt_trans ha hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := mul_le_mul_of_nonneg_left ih hb.le
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le hab.le (k + 1)) (sub_nonneg.mpr hab.le)
    simp only [pow_succ, Nat.cast_add, Nat.cast_one] at *
    nlinarith
abbrev PowerDifferenceNonstrictBound := @helper_powerDifferenceBound

theorem helper_powerDifferenceStrict {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hn : 1 < n) : b ^ n - a ^ n < (b - a) * n * b ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hb : 0 < b := lt_trans ha hab
  have hi := mul_le_mul_of_nonneg_left (helper_powerDifferenceBound ha hab k) hb.le
  have hp := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hab ha.le (show k + 1 ≠ 0 by omega)) (sub_pos.mpr hab)
  simp only [show k + 2 - 1 = k + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat] at *
  nlinarith
abbrev PowerDifferenceStrictBoundAboveExponentOne := @helper_powerDifferenceStrict

theorem helper_powerDifferenceCounterexample :
    ¬ ((2 : ℝ) ^ (1 : ℕ) - 1 ^ (1 : ℕ) < (2 - 1) * 1 * 2 ^ (1 - 1 : ℕ)) := by
  norm_num
abbrev PowerDifferenceStrictBoundFailsAtExponentOne := @helper_powerDifferenceCounterexample

theorem claim_P019L025 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    IsLUB (PositivePowerSublevelSet x n) (PositiveNthRoot x n) := by
  have hp : 0 < PositiveNthRoot x n := Real.rpow_pos_of_pos hx _
  have he : (PositiveNthRoot x n) ^ n = x := Real.rpow_inv_natCast_pow hx.le hn.ne'
  constructor
  · rintro t ⟨ht, htlt⟩
    by_contra h
    have hpow := claim_P019L013 hp (lt_of_not_ge h) hn
    rw [he] at hpow
    linarith
  · intro b hb
    by_contra h
    have hbr : b < PositiveNthRoot x n := lt_of_not_ge h
    let t := (max 0 b + PositiveNthRoot x n) / 2
    have hm : max 0 b < PositiveNthRoot x n := max_lt hp hbr
    have ht : 0 < t := by dsimp [t]; have := le_max_left (0 : ℝ) b; linarith
    have htr : t < PositiveNthRoot x n := by dsimp [t]; linarith
    have hbt : b < t := by dsimp [t]; have := le_max_right (0 : ℝ) b; linarith
    have htpow := claim_P019L013 ht htr hn
    rw [he] at htpow
    exact (not_le_of_gt hbt) (hb ⟨ht, htpow⟩)
abbrev PositiveNthRootIsSupremumOfPowerSublevelSet := @claim_P019L025

theorem corollary_P020L008 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (hn : 0 < n) :
    PositiveNthRoot (a * b) n = PositiveNthRoot a n * PositiveNthRoot b n := by
  have hpa : 0 < PositiveNthRoot a n := Real.rpow_pos_of_pos ha _
  have hpb : 0 < PositiveNthRoot b n := Real.rpow_pos_of_pos hb _
  have hpab : 0 < PositiveNthRoot (a * b) n := Real.rpow_pos_of_pos (mul_pos ha hb) _
  apply (pow_left_inj₀ hpab.le (mul_pos hpa hpb).le hn.ne').mp
  rw [mul_pow]
  change ((a * b) ^ ((n : ℝ)⁻¹)) ^ n = (a ^ ((n : ℝ)⁻¹)) ^ n * (b ^ ((n : ℝ)⁻¹)) ^ n
  rw [Real.rpow_inv_natCast_pow (mul_pos ha hb).le hn.ne',
    Real.rpow_inv_natCast_pow ha.le hn.ne', Real.rpow_inv_natCast_pow hb.le hn.ne']
abbrev PositiveNthRootPreservesProducts := @corollary_P020L008

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
