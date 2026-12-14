import Bartle.RealAnalysis.Chapter01.Sets
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs

/-! §1.2. The carrier `Ici 1` avoids introducing a zeroth case. -/

namespace Bartle.RealAnalysis.Chapter01

open Set

theorem p024_l28 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    0 < m+n ∧ 0 < m*n ∧ (m < n ∨ m = n ∨ n < m) :=
  ⟨by omega, Nat.mul_pos hm hn, lt_trichotomy _ _⟩

theorem property_1_2_1 (S : Set ℕ) (_hs : S ⊆ Ici 1) (h : S.Nonempty) :
    ∃ m, IsLeast S m := by
  classical
  have he : ∃ n, n ∈ S := h
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hx => Nat.find_min' he hx⟩

theorem principle_1_2_2 (S : Set ℕ) (hs : S ⊆ Ici 1) (h1 : 1 ∈ S)
    (step : ∀ k, 1 ≤ k → k ∈ S → k+1 ∈ S) : S = Ici 1 := by
  refine Subset.antisymm hs ?_
  intro n hn
  by_contra hout
  obtain ⟨m,⟨hm,hnot⟩,hmin⟩ := property_1_2_1 (Ici 1 \ S)
    (fun _ h => h.1) ⟨n,hn,hout⟩
  change 1 ≤ m at hm
  have hne : m ≠ 1 := by rintro rfl; exact hnot h1
  have hprev : m-1 ∈ S := by
    by_contra he
    have : m ≤ m-1 := hmin (show m-1 ∈ Ici 1 \ S from ⟨show 1 ≤ m-1 by omega,he⟩)
    omega
  exact hnot (by simpa [Nat.sub_add_cancel hm] using step (m-1) (by omega) hprev)

theorem p025_l03 (n : ℕ) (hn : 1 ≤ n) : (n^2 = n ↔ n = 1) ∧ (n^2 > 1 ↔ n > 1) := by
  rcases hn.eq_or_lt with h|h
  · subst n; norm_num
  · have hsq : n^2 > n := by nlinarith
    omega

theorem p025_l19 (P : ℕ → Prop) :
    let S := {n : ℕ | 1 ≤ n ∧ P n}
    (1 ∈ S ↔ P 1) ∧
    ((∀ k, 1 ≤ k → k ∈ S → k+1 ∈ S) ↔ (∀ k, 1 ≤ k → P k → P (k+1))) ∧
    (S = Ici 1 ↔ ∀ n, 1 ≤ n → P n) := by
  intro S
  refine ⟨⟨fun h => h.2,fun h => ⟨le_rfl,h⟩⟩,
    ⟨fun h k hk hp => (h k hk ⟨hk,hp⟩).2,fun h k hk hp => ⟨by omega,h k hk hp.2⟩⟩, ?_⟩
  exact ⟨fun h n hn => (show n ∈ S by rw [h]; exact hn).2,
    fun h => Subset.antisymm (fun _ hx => hx.1) (fun n hn => ⟨hn,h n hn⟩)⟩

theorem p025_l10 (P : ℕ → Prop) (base : P 1)
    (step : ∀ k, 1 ≤ k → P k → P (k+1)) : ∀ n, 1 ≤ n → P n := by
  obtain ⟨h1,hs,hall⟩ := p025_l19 P
  exact hall.mp (principle_1_2_2 _ (fun _ h => h.1) (h1.mpr base) (hs.mpr step))

theorem p025_l24 :
    (∀ k : ℕ, 1 ≤ k → k = k+5 → k+1 = k+1+5) ∧
    (1 : ℕ) ≠ 6 ∧ ∀ n : ℕ, 1 ≤ n → n ≠ n+5 := by
  refine ⟨fun k _ h => ?_, by decide, fun n _ => by omega⟩
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg (· + 1) h

theorem principle_1_2_3 (m : ℕ) (hm : 1 ≤ m) (P : ℕ → Prop)
    (base : P m) (step : ∀ k, m ≤ k → P k → P (k+1)) : ∀ n, m ≤ n → P n := by
  have h := p025_l10 (fun i => P (m-1+i))
    (by rwa [Nat.sub_add_cancel hm])
    (fun i hi ih => by simpa only [Nat.add_assoc] using step (m-1+i) (by omega) ih)
  intro n hn
  simpa only [show m-1+(n-m+1) = n by omega] using h (n-m+1) (by omega)

def OrdinaryPrinciple := ∀ S : Set ℕ, S ⊆ Ici 1 → 1 ∈ S →
  (∀ k, 1 ≤ k → k ∈ S → k+1 ∈ S) → S = Ici 1

def StrongPrinciple := ∀ S : Set ℕ, S ⊆ Ici 1 → 1 ∈ S →
  (∀ k, 1 ≤ k → Icc 1 k ⊆ S → k+1 ∈ S) → S = Ici 1

theorem p027_l37 : OrdinaryPrinciple ↔ StrongPrinciple := by
  constructor
  · intro ordinary S hs h1 step
    let T := {n : ℕ | 1 ≤ n ∧ Icc 1 n ⊆ S}
    have hT : T = Ici 1 := by
      apply ordinary T (fun _ h => h.1)
      · refine ⟨le_rfl,fun x hx => ?_⟩
        rwa [le_antisymm hx.2 hx.1]
      · intro k hk ih
        refine ⟨by omega,fun i hi => ?_⟩
        rcases hi.2.eq_or_lt with h|h
        · exact h.symm ▸ step k hk ih.2
        · exact ih.2 ⟨hi.1,Nat.le_of_lt_succ h⟩
    refine Subset.antisymm hs fun n hn => ?_
    exact (show n ∈ T by rw [hT]; exact hn).2 ⟨hn,le_rfl⟩
  · intro strong S hs h1 step
    exact strong S hs h1 fun k hk hall => step k hk (hall ⟨hk,le_rfl⟩)

theorem principle_1_2_5 (S : Set ℕ) (hs : S ⊆ Ici 1) (h1 : 1 ∈ S)
    (step : ∀ k, 1 ≤ k → Icc 1 k ⊆ S → k+1 ∈ S) : S = Ici 1 :=
  p027_l37.mp principle_1_2_2 S hs h1 step

theorem exercise_1_2_12 (m : ℕ) (hm : 1 ≤ m) (P : ℕ → Prop)
    (base : P m) (step : ∀ k, m ≤ k → P k → P (k+1)) :
    ∀ n, m ≤ n → P n := principle_1_2_3 m hm P base step

abbrev PositiveArithmetic := @p024_l28
abbrev WellOrdering := @property_1_2_1
abbrev SetInduction := @principle_1_2_2
abbrev SquarePredicates := @p025_l03
abbrev TruthSetTranslation := @p025_l19
abbrev PositiveInduction := @p025_l10
abbrev MissingBase := @p025_l24
abbrev ShiftedInduction := @principle_1_2_3
abbrev EquivalentInductions := @p027_l37
abbrev StrongInduction := @principle_1_2_5
abbrev InductionFromAnyBase := @exercise_1_2_12

end Bartle.RealAnalysis.Chapter01
