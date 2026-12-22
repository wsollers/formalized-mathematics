import Mathlib.Data.PNat.Equiv
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Group.Nat

noncomputable section

namespace Lang.UndergraduateAlgebra.Appendix

theorem nn_1 : ∃ n : ℕ, ∀ k, Nat.succ k ≠ n := ⟨0, Nat.succ_ne_zero⟩
abbrev NaturalZero := @nn_1

theorem nn_2 : Nat.succ 0 ≠ 0 ∧ Function.Bijective Nat.succPNat :=
  ⟨Nat.succ_ne_zero 0, Equiv.pnatEquivNat.symm.bijective⟩
abbrev PositiveSuccessors := @nn_2

theorem nn_3 (S : Set ℕ) (h : 0 ∈ S) (step : ∀ n ∈ S, Nat.succ n ∈ S) : S = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact step n ih
abbrev SuccessorClosedSubset := @nn_3

theorem p384_l17 : Nat.succ 0 = 1 := rfl
abbrev SuccessorOfZero := @p384_l17

theorem lemma_1_1 {f g : ℕ → ℕ} (h : f 0 = g 0)
    (hf : ∀ n, f (Nat.succ n) = Nat.succ (f n)) (hg : ∀ n, g (Nat.succ n) = Nat.succ (g n)) :
    f = g := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih => exact (hf n).trans ((congrArg Nat.succ ih).trans (hg n).symm)
abbrev SuccessorRecursionUnique := @lemma_1_1

theorem p385_l08 (m : ℕ) : ∃! f : ℕ → ℕ, f 0 = m ∧ ∀ n, f (Nat.succ n) = Nat.succ (f n) := by
  refine ⟨fun n => m + n, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro g hg
  exact lemma_1_1 (g := fun n => m + n) hg.1 hg.2 (fun _ => rfl)
abbrev AdditionByRecursion := @p385_l08

theorem p385_l16 (n : ℕ) : 0 + n = n := Nat.zero_add n
abbrev ZeroAddedOnLeft := @p385_l16

theorem p385_l19 (m n : ℕ) : Nat.succ m + n = Nat.succ (m + n) := Nat.succ_add m n
abbrev SuccessorOnLeft := @p385_l19

theorem p385_l29 (m n : ℕ) : m + n = n + m := Nat.add_comm m n
abbrev NaturalAdditionCommutes := @p385_l29

theorem p385_l37 (m n k : ℕ) : (m + n) + k = m + (n + k) := Nat.add_assoc m n k
abbrev NaturalAdditionAssociates := @p385_l37

theorem p385_l47 {m k n : ℕ} (h : m + k = m + n) : k = n := Nat.add_left_cancel h
abbrev CancelNaturalAddition := @p385_l47

theorem lemma_1_2 {S : Type*} (φ : S → S) {f g : ℕ → S} (h : f 0 = g 0)
    (hf : ∀ n, f (Nat.succ n) = φ (f n)) (hg : ∀ n, g (Nat.succ n) = φ (g n)) : f = g := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih => exact (hf n).trans ((congrArg φ ih).trans (hg n).symm)
abbrev IterationUnique := @lemma_1_2

theorem p386_l19 (m : ℕ) : ∃! f : ℕ → ℕ, f 0 = 0 ∧ ∀ n, f (Nat.succ n) = f n + m := by
  refine ⟨fun n => m * n, ⟨Nat.mul_zero m, Nat.mul_succ m⟩, ?_⟩
  intro g hg
  exact lemma_1_2 (g := fun n => m * n) (· + m) (hg.1.trans (Nat.mul_zero m).symm) hg.2 (Nat.mul_succ m)
abbrev MultiplicationByRecursion := @p386_l19

theorem p386_l27_comm (m n : ℕ) : m * n = n * m := Nat.mul_comm m n
abbrev NaturalProductCommutes := @p386_l27_comm

theorem p386_l27_assoc (m n k : ℕ) : (m * n) * k = m * (n * k) := Nat.mul_assoc m n k
abbrev NaturalProductAssociates := @p386_l27_assoc

theorem p386_l27_distrib (m n k : ℕ) : m * (n + k) = m * n + m * k := Nat.mul_add m n k
abbrev NaturalProductDistributes := @p386_l27_distrib

theorem p386_l30 : ¬∃ n : ℕ, 1 + n = 0 := by
  rintro ⟨n, h⟩
  omega
abbrev MissingAdditiveInverse := @p386_l30

theorem p386_l31 (m : ℕ) : 1 * m = m := Nat.one_mul m
abbrev NaturalMultiplicativeUnit := @p386_l31

theorem p386_l33 {m k n : ℕ} (h : m * k = m * n) (hm : m ≠ 0) : k = n :=
  Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) h
abbrev CancelNaturalProduct := @p386_l33

theorem p386_l34 {m n : ℕ} (h : m * n ≠ 0) : m ≠ 0 ∧ n ≠ 0 := by
  constructor
  · rintro rfl
    exact h (Nat.zero_mul _)
  · rintro rfl
    exact h (Nat.mul_zero _)
abbrev NonzeroFactors := @p386_l34

abbrev p386_l36 (A : Type*) := PartialOrder A
abbrev PartialOrdering := @p386_l36

abbrev p387_l04 (A : Type*) := LinearOrder A
abbrev TotalOrdering := @p387_l04

theorem p387_l06 {A : Type*} [PartialOrder A] (x y : A) : x < y ↔ x ≤ y ∧ x ≠ y := lt_iff_le_and_ne
abbrev StrictComparison := @p387_l06

theorem p387_l07 (n m : ℕ) : n ≤ m ↔ ∃ k : ℕ, m = n + k := by
  refine ⟨Nat.exists_eq_add_of_le, ?_⟩
  rintro ⟨k, rfl⟩
  exact Nat.le_add_right _ _
abbrev OrderByAddition := @p387_l07

theorem p387_l09 (n m : ℕ) : n ≤ m ∨ m ≤ n := Nat.le_total n m
abbrev NaturalTotalOrder := @p387_l09

theorem p387_l22 (m n : ℕ) : m < n ↔ ∃ k : ℕ, m + k < n + k := by
  constructor
  · exact fun h => ⟨0, h⟩
  · rintro ⟨k, h⟩
    omega
abbrev SomeTranslation := @p387_l22

theorem p387_l28 (m n : ℕ) : m < n ↔ ∃ k : ℕ, k ≠ 0 ∧ m * k < n * k := by
  constructor
  · exact fun h => ⟨1, one_ne_zero, by simpa using h⟩
  · rintro ⟨k, hk, h⟩
    exact (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hk)).mp h
abbrev SomePositiveMultiple := @p387_l28

theorem p387_l31_add (m n : ℕ) : m < n ↔ ∀ k : ℕ, m + k < n + k := by
  exact ⟨fun h k => by omega, fun h => h 0⟩
abbrev EveryTranslation := @p387_l31_add

theorem p387_l31_mul (m n : ℕ) : m < n ↔ ∀ k : ℕ, k ≠ 0 → m * k < n * k := by
  refine ⟨fun h k hk => (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hk)).mpr h, ?_⟩
  intro h
  simpa using h 1 one_ne_zero
abbrev EveryPositiveMultiple := @p387_l31_mul

theorem p387_l32 {m n : ℕ} (h : m ≤ n) (k : n ≤ m + 1) : m = n ∨ n = m + 1 := by omega
abbrev NoInterveningNatural := @p387_l32

theorem p387_l35 {S : Set ℕ} (h : S.Nonempty) : ∃ n, IsLeast S n := by
  classical
  have h' : ∃ n, n ∈ S := h
  exact ⟨Nat.find h', Nat.find_spec h', fun _ hx => Nat.find_min' h' hx⟩
abbrev LeastNatural := @p387_l35

theorem p387_l46 (n : ℕ) : Nonempty (Fin n ≃ {x : ℕ // 1 ≤ x ∧ x ≤ n}) := by
  refine ⟨⟨fun i => ⟨i.val + 1, by omega⟩, fun j => ⟨j.val - 1, by have hj := j.property; omega⟩, ?_, ?_⟩⟩
  · intro i
    apply Fin.ext
    change i.val + 1 - 1 = i.val
    omega
  · intro j
    apply Subtype.ext
    have hj := j.property
    change j.val - 1 + 1 = j.val
    omega
abbrev OneBasedInitialSegment := @p387_l46

theorem p387_l49 (f : Fin 1 → Fin 1) : f = id ∧ Function.Bijective f := by
  have h : f = id := funext fun _ => Subsingleton.elim _ _
  exact ⟨h, by rw [h]; exact Function.bijective_id⟩
abbrev SingletonMap := @p387_l49

theorem p387_l50 {A B C : Type*} (f : A ≃ B) (g : B ≃ C) : Nonempty (A ≃ C) := ⟨f.trans g⟩
abbrev EquinumerosityTransitive := @p387_l50

theorem p388_l04 {m : ℕ} (k : Fin (m + 1)) : Nonempty ({i : Fin (m + 1) // i ≠ k} ≃ Fin m) :=
  ⟨(finSuccAboveEquiv k).symm⟩
abbrev RemoveOneIndex := @p388_l04

theorem p388_l26 {A : Type*} [Finite A] {f : A → A} (h : Function.Injective f) : Function.Bijective f :=
  Finite.injective_iff_bijective.mp h
abbrev FiniteInjectionBijective := @p388_l26

theorem p388_l34 {m n : ℕ} (h : m < n) (f : Fin n → Fin m) : ¬Function.Injective f := by
  intro hf
  apply h.not_ge
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
abbrev NoInjectionToShorterSegment := @p388_l34

theorem p389_l04 (A : Type*) [Fintype A] (n : ℕ) : Fintype.card A = n ↔ Nonempty (A ≃ Fin n) := by
  refine ⟨fun h => ⟨Fintype.equivFinOfCardEq h⟩, ?_⟩
  rintro ⟨e⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin n)
abbrev CardinalityByBijection := @p389_l04

theorem p389_l06 {A : Type*} {m n : ℕ} (f : A ≃ Fin m) (g : A ≃ Fin n) : m = n := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (f.symm.trans g)
abbrev CardinalityUnique := @p389_l06

theorem p389_l07 (A : Type*) [Fintype A] : Fintype.card A = 0 ↔ IsEmpty A := Fintype.card_eq_zero_iff
abbrev ZeroCardinality := @p389_l07

theorem p389_l08 (A : Type*) : Finite A ↔ ∃ n, Nonempty (A ≃ Fin n) := finite_iff_exists_equiv_fin
abbrev FinitenessByBijection := @p389_l08

theorem p389_l11 {A : Type*} [DecidableEq A] {s t : Finset A} (h : Disjoint s t) :
    s.card + t.card = (s ∪ t).card := (Finset.card_union_of_disjoint h).symm
abbrev DisjointUnionCount := @p389_l11

theorem p389_l14 {A B : Type*} (s : Finset A) (t : Finset B) :
    s.card * t.card = (s ×ˢ t).card := (Finset.card_product s t).symm
abbrev ProductCount := @p389_l14

end Lang.UndergraduateAlgebra.Appendix
