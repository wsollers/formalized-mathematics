import Mathlib.Data.Nat.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs

/-! §2.1. Zero and successor; independence examples and recursion. -/

namespace Tao.Analysis1.Chapter02

theorem p032_l18 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5

abbrev FiveByCardinality := p032_l18

abbrev definition_2_1_1 := ℕ

abbrev NaturalNumbers := definition_2_1_1

abbrev remark_2_1_2 := ℕ+

abbrev PositiveIntegers := remark_2_1_2

abbrev p033_l27 := Nat.succ

abbrev Increment := p033_l27

theorem p033_l28 : Increment 3 = 4 ∧ Increment (Increment 3) = 5 := ⟨rfl, rfl⟩

abbrev IncrementExamples := p033_l28

def p033_l35 {α : Type*} (z : α) (s : α → α) : ℕ → α
  | 0 => z
  | n + 1 => s (p033_l35 z s n)

abbrev Numeral := @p033_l35

-- Membership is witnessed by a finite chain, not just by the ambient type.
def definition_2_1_1_generated (n : ℕ) : Prop := ∃ k, p033_l35 0 Nat.succ k = n

abbrev Generated := definition_2_1_1_generated

theorem axiom_2_1 : Generated 0 := ⟨0, rfl⟩

abbrev ZeroIsNatural := axiom_2_1

theorem axiom_2_2 (n : ℕ) (h : Generated n) : Generated (Nat.succ n) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.succ, rfl⟩

abbrev SuccessorIsNatural := axiom_2_2

theorem p034_l06 : Generated (Nat.succ (Nat.succ 0)) :=
  axiom_2_2 _ (axiom_2_2 _ axiom_2_1)

abbrev TwoIsNatural := p034_l06

theorem definition_2_1_3 :
    1 = Nat.succ 0 ∧ 2 = Nat.succ 1 ∧ 3 = Nat.succ 2 ∧
      ∀ n, p033_l35 0 Nat.succ n = n := by
  refine ⟨rfl, rfl, rfl, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

abbrev NumeralConvention := definition_2_1_3

theorem proposition_2_1_4 : Generated 3 := axiom_2_2 2 p034_l06

abbrev ThreeIsNatural := proposition_2_1_4

def example_2_1_5_step (x : Fin 4) : Fin 4 := x + 1

abbrev FourCycleStep := example_2_1_5_step

theorem example_2_1_5 :
    FourCycleStep 0 = 1 ∧ FourCycleStep 1 = 2 ∧ FourCycleStep 2 = 3 ∧
    FourCycleStep 3 = 0 ∧ p033_l35 0 FourCycleStep 4 = 0 := by decide

abbrev FourCycleWraps := example_2_1_5

-- Unsigned arithmetic with a fixed modulus; count steps without unfolding 65536 calls.
theorem p034_l25 :
    ∃ c : ℕ → Fin 65536, c 0 = 0 ∧ (∀ n : ℕ, c n.succ = c n + 1) ∧
      c 65536 = 0 ∧ ∀ n, 0 < n → n < 65536 → c n ≠ 0 := by
  let c : ℕ → Fin 65536 := fun n => ⟨n % 65536, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, rfl, ?_, rfl, ?_⟩
  · intro n
    apply Fin.ext
    change (n + 1) % 65536 = (n % 65536 + 1) % 65536
    exact (Nat.mod_add_mod _ _ _).symm
  · intro n hn hlt he
    have : n % 65536 = 0 := congrArg Fin.val he
    rw [Nat.mod_eq_of_lt hlt] at this
    exact (Nat.ne_of_gt hn) this

abbrev FirstUnsignedTwoByteWrap := p034_l25

theorem axiom_2_3 (n : ℕ) : Nat.succ n ≠ 0 := Nat.succ_ne_zero n

abbrev ZeroHasNoPredecessor := axiom_2_3

theorem proposition_2_1_6 : (4 : ℕ) ≠ 0 := axiom_2_3 3

abbrev FourIsNotZero := proposition_2_1_6

def example_2_1_7_step (last : Fin 5) (x : Fin 5) : Fin 5 :=
  if x = 4 then last else x + 1

abbrev FiveStateStep := example_2_1_7_step

theorem example_2_1_7_ceiling :
    let s := FiveStateStep 4
    s 0 = 1 ∧ s 1 = 2 ∧ s 2 = 3 ∧ s 3 = 4 ∧ s 4 = 4 ∧
      (∀ x, s x ≠ 0) ∧ ¬ Function.Injective s ∧ ∀ n, p033_l35 0 s (4 + n) = 4 := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · exact fun h => (show (3 : Fin 5) ≠ 4 by decide) (@h 3 4 rfl)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change FiveStateStep 4 (p033_l35 0 (FiveStateStep 4) (4 + n)) = 4
      exact congrArg (FiveStateStep 4) ih

abbrev SaturatingCounter := example_2_1_7_ceiling

theorem example_2_1_7_loop :
    let s := FiveStateStep 1
    s 0 = 1 ∧ s 1 = 2 ∧ s 2 = 3 ∧ s 3 = 4 ∧ s 4 = 1 ∧
      (∀ x, s x ≠ 0) ∧ ¬ Function.Injective s ∧
      p033_l35 0 s 5 = 1 ∧ p033_l35 0 s 6 = 2 := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, rfl, rfl⟩
  exact fun h => (show (0 : Fin 5) ≠ 4 by decide) (@h 0 4 rfl)

abbrev NonzeroLoop := example_2_1_7_loop

theorem axiom_2_4 : Function.Injective Nat.succ := Nat.succ_injective

abbrev SuccessorInjective := axiom_2_4

theorem p035_l34 (n m : ℕ) :
    (n ≠ m → n.succ ≠ m.succ) ∧ (n.succ = m.succ ↔ n = m) :=
  ⟨fun hn he => hn (axiom_2_4 he), (fun h => axiom_2_4 h), congrArg Nat.succ⟩

abbrev SuccessorReflectsAndPreservesEquality := p035_l34

theorem proposition_2_1_8 : (6 : ℕ) ≠ 2 := by
  intro h
  change Nat.succ (Nat.succ 4) = Nat.succ (Nat.succ 0) at h
  exact proposition_2_1_6 (axiom_2_4 (axiom_2_4 h))

abbrev SixIsNotTwo := proposition_2_1_8

theorem p036_l09 {α : Type*} (z : α) (s : α → α)
    (hz : ∀ x, s x ≠ z) (hs : Function.Injective s) :
    Function.Injective (p033_l35 z s) := by
  intro m n
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact fun _ => rfl
    | succ n => exact fun h => (hz _ h.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact fun h => (hz _ h).elim
    | succ n => exact fun h => congrArg Nat.succ (@ih n (hs h))

abbrev DistinctNumerals := @p036_l09

def p036_l27 {α : Type*} (z : α) (s : α → α) : Prop :=
  ∀ P : α → Prop, P z → (∀ x, P x → P (s x)) → ∀ x, P x

abbrev InductionPrinciple := @p036_l27

-- The second coordinate indicates an extra half; increment leaves it alone.
def example_2_1_9_step (x : ℕ × Bool) : ℕ × Bool := (x.1.succ, x.2)

abbrev HalfGridStep := example_2_1_9_step

theorem example_2_1_9 :
    (∀ x, HalfGridStep x ≠ (0, false)) ∧ Function.Injective HalfGridStep ∧
      ¬ p036_l27 (0, false) HalfGridStep := by
  refine ⟨fun x e => axiom_2_3 x.1 (congrArg Prod.fst e), ?_, ?_⟩
  · intro x y h
    have hs := congrArg Prod.snd h
    exact Prod.ext (axiom_2_4 (congrArg Prod.fst h)) hs
  · intro h
    have ht : true = false := h (fun x => x.2 = false) rfl (fun _ ih => ih) (0, true)
    cases ht

abbrev HalfGridViolatesInduction := example_2_1_9

theorem axiom_2_5 : p036_l27 0 Nat.succ :=
  fun P h0 hs => Nat.rec (motive := P) h0 hs

abbrev NaturalInduction := axiom_2_5

theorem p036_l21 (n : ℕ) : Generated n := axiom_2_5 Generated axiom_2_1 axiom_2_2 n

abbrev AllNaturalsGenerated := p036_l21

theorem p037_l09 (P : ℕ → Prop) (h : P 0) (s : ∀ n, P n → P n.succ) :
    P 0 ∧ P 1 ∧ P 2 ∧ P 3 := ⟨h, s 0 h, s 1 (s 0 h), s 2 (s 1 (s 0 h))⟩

abbrev FirstInductionSteps := p037_l09

theorem p037_l15 (n k : ℕ) : p033_l35 (0, false) HalfGridStep n ≠ (k, true) := by
  have h : (p033_l35 (0, false) HalfGridStep n).2 = false := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  intro he
  rw [he] at h
  cases h

abbrev CountingMissesHalfIntegers := p037_l15

theorem proposition_2_1_11 (P : ℕ → Prop) (base : P 0)
    (step : ∀ n, P n → P n.succ) : ∀ n, P n :=
  axiom_2_5 P base step

abbrev InductionTemplate := proposition_2_1_11

def p038_l04 {α : Type*} (z : α) (s : α → α) : Prop :=
  (∀ x, s x ≠ z) ∧ Function.Injective s ∧ p036_l27 z s

abbrev PeanoLaws := @p038_l04

theorem assumption_2_6 : ∃ (α : Type) (z : α) (s : α → α), p038_l04 z s :=
  ⟨ℕ, 0, Nat.succ, axiom_2_3, axiom_2_4, axiom_2_5⟩

abbrev PeanoModelExists := assumption_2_6

theorem p038_l17 {α : Type*} (z : α) (s : α → α) (h : p038_l04 z s) :
    ∃ e : ℕ ≃ α, e 0 = z ∧ ∀ n : ℕ, e n.succ = s (e n) := by
  have onto : Function.Surjective (p033_l35 z s) := by
    intro x
    refine h.2.2 (fun y => ∃ n, p033_l35 z s n = y) ⟨0, rfl⟩ ?_ x
    rintro y ⟨n, rfl⟩
    exact ⟨n.succ, rfl⟩
  exact ⟨Equiv.ofBijective _ ⟨p036_l09 z s h.1 h.2.1, onto⟩, rfl, fun _ => rfl⟩

abbrev StandardNumeralEquivalence := @p038_l17

theorem p038_l18 {α : Type*} (z : α) (s : α → α) (h : p038_l04 z s) :
    ∃ e : ℕ ≃ α, e 0 = z ∧ e 1 = s z ∧ e 2 = s (s z) ∧ e 3 = s (e 2) := by
  obtain ⟨e, he, hs⟩ := p038_l17 z s h
  have h1 : e 1 = s z := (hs 0).trans (congrArg s he)
  exact ⟨e, he, h1, (hs 1).trans (congrArg s h1), hs 2⟩

abbrev RomanNumeralCorrespondence := @p038_l18

theorem remark_2_1_12 {α β : Type*} (z : α) (s : α → α) (w : β) (t : β → β)
    (ha : p038_l04 z s) (hb : p038_l04 w t) :
    ∃ e : α ≃ β, e z = w ∧ ∀ x, e (s x) = t (e x) := by
  obtain ⟨f, f0, fs⟩ := p038_l17 z s ha
  obtain ⟨g, g0, gs⟩ := p038_l17 w t hb
  refine ⟨f.symm.trans g, ?_, ?_⟩
  · change g (f.symm z) = w
    rw [← f0, f.symm_apply_apply, g0]
  · intro x
    obtain ⟨n, rfl⟩ := f.surjective x
    change g (f.symm (s (f n))) = t (g (f.symm (f n)))
    rw [← fs, f.symm_apply_apply, f.symm_apply_apply, gs]

abbrev PeanoSystemsAreIsomorphic := @remark_2_1_12

theorem remark_2_1_14 {α : Type*} (e : ℕ ≃ α) :
    p038_l04 (e 0) (fun x => e (Nat.succ (e.symm x))) := by
  refine ⟨fun _ he => axiom_2_3 _ (e.injective he),
    e.injective.comp (axiom_2_4.comp e.symm.injective), ?_⟩
  intro P hz hs x
  obtain ⟨n, rfl⟩ := e.surjective x
  induction n with
  | zero => exact hz
  | succ n ih => simpa only [e.symm_apply_apply] using hs (e n) ih

abbrev TransportPeanoLaws := @remark_2_1_14

def p040_l10 (c : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => c
  | n + 1 => f n (p040_l10 c f n)

abbrev RecursiveSequence := p040_l10

theorem p040_l13 (c : ℕ) (f : ℕ → ℕ → ℕ) :
    p040_l10 c f 0 = c ∧ p040_l10 c f 1 = f 0 c ∧ p040_l10 c f 2 = f 1 (f 0 c) :=
  ⟨rfl, rfl, rfl⟩

abbrev RecursiveFirstTerms := p040_l13

theorem proposition_2_1_16 (c : ℕ) (f : ℕ → ℕ → ℕ) :
    ∃! a : ℕ → ℕ, a 0 = c ∧ ∀ n : ℕ, a n.succ = f n (a n) := by
  refine ⟨p040_l10 c f, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro a ha
  funext n
  induction n with
  | zero => exact ha.1
  | succ n ih => exact (ha.2 n).trans (congrArg (f n) ih)

abbrev UniqueRecursion := proposition_2_1_16

theorem p040_l33 :
    ¬ ∃ a : Fin 4 → Fin 4, a 0 = 0 ∧ ∀ n, a (FourCycleStep n) = 1 := by
  rintro ⟨a, hz, hs⟩
  exact (show (0 : Fin 4) ≠ 1 by decide) (hz.symm.trans (hs 3))

abbrev WrapConflictsWithInitialValue := p040_l33

theorem p041_l07 :
    ∃ a b : ℕ × Bool → ℕ × Bool, a (0, false) = (0, false) ∧ b (0, false) = (0, false) ∧
      (∀ x, a (HalfGridStep x) = a x) ∧ (∀ x, b (HalfGridStep x) = b x) ∧
      a (0, true) ≠ b (0, true) :=
  ⟨fun _ => (0, false), fun x => (0, x.2), rfl, rfl, fun _ => rfl, fun _ => rfl, by decide⟩

abbrev UnspecifiedHalfIndex := p041_l07

end Tao.Analysis1.Chapter02
