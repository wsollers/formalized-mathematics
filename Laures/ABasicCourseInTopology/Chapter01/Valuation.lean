import Laures.ABasicCourseInTopology.Chapter01.Metrics
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01

variable (p : ℕ) [Fact p.Prime]

theorem exercise_1_1_7_value {a : ℤ} (ha : a ≠ 0) :
    IsGreatest {k : ℕ | (p : ℤ)^k ∣ a} (padicValInt p a) :=
  ⟨padicValInt_dvd a, fun k hk => ((padicValInt_dvd_iff k a).mp hk).resolve_left ha⟩
abbrev PrimeOrder := @exercise_1_1_7_value

def primeDistance (x y : ℤ) : ℝ :=
  if x = y then 0 else (p : ℝ) ^ (-(padicValInt p (x-y) : ℤ))

theorem exercise_1_1_7 (x y : ℤ) :
    primeDistance p x y = dist (x : ℤ_[p]) (y : ℤ_[p]) ∧
    definition_1_1_1 (primeDistance p) := by
  have he : primeDistance p = fun a b : ℤ => dist (a : ℤ_[p]) (b : ℤ_[p]) := by
    funext a b
    by_cases hab : a = b
    · simp [primeDistance, hab]
    have hne : ((a-b : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
    rw [primeDistance, if_neg hab, dist_eq_norm, ← Int.cast_sub,
      PadicInt.norm_intCast_eq_padic_norm, Padic.norm_eq_zpow_neg_valuation hne,
      Padic.valuation_intCast]
  rw [he]
  exact ⟨rfl, pulledMetric (f := fun a : ℤ => (a : ℤ_[p])) (fun _ _ => PadicInt.intCast_eq _ _ |>.mp)⟩
abbrev PrimeDistanceLaws := @exercise_1_1_7

theorem p017_l27 :
    CompleteSpace ℤ_[p] ∧ DenseRange (Int.castRingHom ℤ_[p]) ∧
      ∀ x y : ℤ, dist (x : ℤ_[p]) (y : ℤ_[p]) = primeDistance p x y :=
  ⟨inferInstance, PadicInt.denseRange_intCast, fun x y => (exercise_1_1_7 p x y).1.symm⟩
abbrev CompletePrimeIntegerRing := @p017_l27

end Laures.ABasicCourseInTopology.Chapter01
