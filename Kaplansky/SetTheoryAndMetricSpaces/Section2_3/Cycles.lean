import Kaplansky.SetTheoryAndMetricSpaces.Section2_3.Comparison
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_3
open Set Function Equiv
universe u

theorem permutationOrbitEquivalence {α : Type u} (f : Perm α) :
    Equivalence (fun x y => ∃ n : ℤ, (f ^ n) x = y) :=
  Perm.SameCycle.equivalence f
abbrev PermutationOrbitEquivalence := @permutationOrbitEquivalence

theorem finitePermutationCycles {α : Type u} [Finite α] (f : Perm α) :
    Setoid.IsPartition (Perm.SameCycle.setoid f).classes ∧
    (∀ S ∈ (Perm.SameCycle.setoid f).classes, S.Finite) ∧
    (∀ x : α, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) :=
  ⟨(Perm.SameCycle.setoid f).isPartition_classes,
    fun S _ => S.toFinite, fun x => f.injective.mem_periodicPts x⟩
abbrev FinitePermutationCycles := @finitePermutationCycles

theorem permutationCycleDecomposition {α : Type u} (f : Perm α) :
    Setoid.IsPartition (Perm.SameCycle.setoid f).classes ∧
    ∀ x : α,
      (∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧
        {y | f.SameCycle x y} = range (fun i : Fin n => (f ^ (i : ℕ)) x)) ∨
      (∃ a : ℤ ↪ α, a 0 = x ∧ bilateralCycle f a ∧
        {y | f.SameCycle x y} = range a) := by
  classical
  refine ⟨(Perm.SameCycle.setoid f).isPartition_classes, fun x => ?_⟩
  let n := minimalPeriod f x
  by_cases hn : n = 0
  · right
    have hi : Injective (fun k : ℤ => (f ^ k) x) := by
      intro i j hij
      change (f ^ i) x = (f ^ j) x at hij
      have he : (f ^ (i - j)) x = x := by
        rw [sub_eq_add_neg, add_comm, zpow_add, Perm.mul_apply, hij]
        simp [← Perm.mul_apply]
      have hd : (minimalPeriod f x : ℤ) ∣ i - j :=
        (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := f) (b := x)).mp he
      rw [show minimalPeriod f x = 0 from hn] at hd
      simpa [sub_eq_zero] using hd
    refine ⟨⟨_, hi⟩, by simp, ?_, rfl⟩
    intro i
    change f ((f ^ i) x) = (f ^ (i + 1)) x
    rw [add_comm i 1, zpow_add, zpow_one, Perm.mul_apply]
  · left
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    refine ⟨n, hnpos, isPeriodicPt_minimalPeriod f x, ?_⟩
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      have hp : 0 < (n : ℤ) := Int.natCast_pos.mpr hnpos
      have hnonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ hp.ne'
      refine ⟨⟨(k % (n : ℤ)).toNat, ?_⟩, ?_⟩
      · exact_mod_cast (show ((k % (n : ℤ)).toNat : ℤ) < n by
          rw [Int.toNat_of_nonneg hnonneg]
          exact Int.emod_lt_of_pos _ hp)
      · change (f ^ (k % (n : ℤ)).toNat) x = (f ^ k) x
        rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
        exact MulAction.zpow_mod_period_smul (g := f) (a := x) k
    · rintro ⟨i, rfl⟩
      exact ⟨(i : ℕ), by simp⟩
abbrev PermutationCycleDecomposition := @permutationCycleDecomposition

end Kaplansky.SetTheoryAndMetricSpaces.Section2_3
