import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Tactic.Ring

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter04

open ZFSet
universe u

def p078_l06 (x : ZFSet) : ZFSet := insert x x
abbrev SetSuccessor := @p078_l06

def p078_l08 (X : ZFSet) := ∅ ∈ X ∧ ∀ x ∈ X, p078_l06 x ∈ X
abbrev InductiveSet := @p078_l08

theorem infinity : ∃ X : ZFSet.{u}, p078_l08 X := ⟨omega, omega_zero, fun _ h => omega_succ h⟩
abbrev InductiveWitness := @infinity

def p078_l26 (x : ZFSet) := ∀ X, p078_l08 X → x ∈ X
abbrev NaturalSet := @p078_l26

theorem theorem_4A : ∃ W : ZFSet.{u}, ∀ x, x ∈ W ↔ p078_l26 x := by
  obtain ⟨A, h⟩ := infinity.{u}
  exact ⟨A.sep p078_l26, fun x => mem_sep.trans ⟨And.right, fun t => ⟨t A h, t⟩⟩⟩
abbrev NaturalSetExists := @theorem_4A

theorem theorem_4B {W : ZFSet} (h : ∀ x, x ∈ W ↔ p078_l26 x) :
    p078_l08 W ∧ ∀ X, p078_l08 X → W ⊆ X := by
  refine ⟨⟨(h _).mpr (fun _ e => e.1), ?_⟩, fun X hx x t => (h x).mp t X hx⟩
  exact fun x t => (h _).mpr fun X e => e.2 x ((h x).mp t X e)
abbrev LeastInductiveSet := @theorem_4B

theorem p079_l30 {W S : ZFSet} (h : ∀ x, x ∈ W ↔ p078_l26 x) (sub : S ⊆ W)
    (hs : p078_l08 S) : S = W := ZFSet.ext fun _ => ⟨fun h' => sub h', fun h' => (theorem_4B h).2 S hs h'⟩
abbrev InductionPrinciple := @p079_l30

def numeral : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => p078_l06 (numeral n)

theorem numeral_nat (n : ℕ) : p078_l26 (numeral.{u} n) := by
  intro X h
  induction n with
  | zero => exact h.1
  | succ n ih => exact h.2 _ ih

theorem exists_numeral {x : ZFSet.{u}} (hx : p078_l26 x) : ∃ n, numeral n = x := by
  obtain ⟨W, h⟩ := theorem_4A.{u}
  let B := W.sep (fun a => ∃ n, numeral n = a)
  have hb : p078_l08 B := by
    refine ⟨mem_sep.mpr ⟨(theorem_4B h).1.1, 0, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨_, n, rfl⟩ := mem_sep.mp hy
    exact mem_sep.mpr ⟨(h _).mpr (numeral_nat (n+1)), n+1, rfl⟩
  exact (mem_sep.mp (hx B hb)).2

theorem theorem_4C {x : ZFSet} (hx : p078_l26 x) (hne : x ≠ ∅) : ∃ y, p078_l26 y ∧ p078_l06 y = x := by
  obtain ⟨n, rfl⟩ := exists_numeral hx
  cases n with
  | zero => exact (hne rfl).elim
  | succ n => exact ⟨_, numeral_nat n, rfl⟩
abbrev NonzeroPredecessor := @theorem_4C

abbrev p081_l20 := ZFSet.IsTransitive
abbrev TransitiveSet := @p081_l20

theorem theorem_4E {x : ZFSet} (hx : x.IsTransitive) : ⋃₀ (p078_l06 x) = x := by
  apply ZFSet.ext
  intro y
  rw [mem_sUnion]
  constructor
  · rintro ⟨z, hz, hy⟩
    rcases mem_insert_iff.mp hz with rfl | h
    · exact hy
    · exact hx.mem_trans hy h
  · exact fun h => ⟨x, mem_insert x x, h⟩
abbrev UnionRecoversPredecessor := @theorem_4E

theorem exercise_4_2 {x : ZFSet} (hx : x.IsTransitive) : (p078_l06 x).IsTransitive := by
  intro y hy z hz
  apply mem_insert_of_mem
  rcases mem_insert_iff.mp hy with rfl | h
  · exact hz
  · exact hx.mem_trans hz h
abbrev TransitiveSuccessor := @exercise_4_2

theorem theorem_4F {x : ZFSet} (hx : p078_l26 x) : x.IsTransitive := by
  obtain ⟨n, rfl⟩ := exists_numeral hx
  clear hx
  induction n with
  | zero => exact isTransitive_empty
  | succ n ih => exact exercise_4_2 ih
abbrev NaturalTransitivity := @theorem_4F

theorem theorem_4G {W : ZFSet} (h : ∀ x, x ∈ W ↔ p078_l26 x) : W.IsTransitive := by
  intro x hx
  obtain ⟨n, rfl⟩ := exists_numeral ((h x).mp hx)
  clear hx
  induction n with
  | zero => exact fun y hy => (notMem_empty y hy).elim
  | succ n ih =>
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | t
    · exact (h _).mpr (numeral_nat n)
    · exact ih t
abbrev NaturalsTransitive := @theorem_4G

theorem exercise_4_3_a {x : ZFSet} (hx : x.IsTransitive) : x.powerset.IsTransitive := hx.powerset
abbrev PowerTransitive := @exercise_4_3_a

theorem exercise_4_3_b {x : ZFSet} (hx : x.powerset.IsTransitive) : x.IsTransitive :=
  isTransitive_iff_subset_powerset.mpr (hx x (mem_powerset.mpr fun _ h => h))
abbrev PowerReflectsTransitivity := @exercise_4_3_b

theorem exercise_4_4 {x : ZFSet} (hx : x.IsTransitive) : (⋃₀ x : ZFSet).IsTransitive := hx.sUnion
abbrev UnionPreservesTransitivity := @exercise_4_4

theorem exercise_4_5_a {x : ZFSet} (h : ∀ y ∈ x, IsTransitive y) : (⋃₀ x : ZFSet).IsTransitive := IsTransitive.sUnion' h
abbrev UnionOfTransitives := @exercise_4_5_a

theorem exercise_4_5_b {x : ZFSet} (hne : x.Nonempty) (h : ∀ y ∈ x, IsTransitive y) : (⋂₀ x : ZFSet).IsTransitive :=
  fun _ hy _ hz => (mem_sInter hne).mpr fun t ht => (h t ht).mem_trans hz ((mem_sInter hne).mp hy t ht)
abbrev IntersectionOfTransitives := @exercise_4_5_b

theorem exercise_4_6 {x : ZFSet} (h : ⋃₀ (p078_l06 x) = x) : x.IsTransitive := by
  intro y hy z hz
  have hz' : z ∈ ⋃₀ (p078_l06 x) := mem_sUnion_of_mem hz (mem_insert_of_mem _ hy)
  rwa [h] at hz'
abbrev UnionSuccessorConverse := @exercise_4_6

theorem p083_l40 {A : Type*} (a : A) (f : A → A) : ∃! h : ℕ → A, h 0 = a ∧ ∀ n, h (n+1) = f (h n) := by
  refine ⟨Nat.rec a (fun _ x => f x), ⟨rfl, fun _ => rfl⟩, ?_⟩
  rintro g ⟨h, h'⟩
  funext n
  induction n with
  | zero => exact h
  | succ n ih => rw [h', ih]
abbrev RecursionOnNaturals := @p083_l40

theorem theorem_4H {A : Type*} (e : A) (s : A → A) (nz : ∀ x, s x ≠ e) (inj : Function.Injective s)
    (ind : ∀ X : A → Prop, X e → (∀ x, X x → X (s x)) → ∀ x, X x) :
    ∃ f : ℕ ≃ A, f 0 = e ∧ ∀ n, f (n+1) = s (f n) := by
  obtain ⟨h, ⟨zero, succ⟩, _⟩ := p083_l40 e s
  have onto : Function.Surjective h :=
    ind (fun x => ∃ n, h n = x) ⟨0, zero⟩ fun _ ⟨n, hn⟩ => ⟨n+1, by rw [succ, hn]⟩
  have one : Function.Injective h := by
    intro m
    induction m with
    | zero =>
      intro n eq
      cases n with
      | zero => rfl
      | succ n => exact (nz (h n) (by rw [← succ, ← eq, zero])).elim
    | succ m ih =>
      intro n eq
      cases n with
      | zero => exact (nz (h m) (by rw [← succ, eq, zero])).elim
      | succ n => exact congrArg _ (ih (inj (by rw [← succ, ← succ, eq])))
  exact ⟨Equiv.ofBijective h ⟨one, onto⟩, zero, succ⟩
abbrev PeanoCategoricity := @theorem_4H

theorem theorem_4I (m n : ℕ) : m + 0 = m ∧ m + (n+1) = m+n+1 := ⟨rfl, rfl⟩
abbrev AdditionRecurrence := @theorem_4I

theorem theorem_4J (m n : ℕ) : m * 0 = 0 ∧ m * (n+1) = m*n+m := ⟨rfl, rfl⟩
abbrev MultiplicationRecurrence := @theorem_4J

theorem p090_l21 (m n : ℕ) : m ^ 0 = 1 ∧ m ^ (n+1) = m^n*m := ⟨pow_zero _, pow_succ _ _⟩
abbrev PowerRecurrence := @p090_l21

theorem theorem_4K (m n p : ℕ) : m+(n+p) = m+n+p ∧ m+n = n+m ∧ m*(n+p) = m*n+m*p ∧
    m*(n*p) = m*n*p ∧ m*n = n*m :=
  ⟨(add_assoc ..).symm, add_comm .., mul_add .., (mul_assoc ..).symm, mul_comm ..⟩
abbrev NaturalArithmetic := @theorem_4K

theorem exercise_4_13 {m n : ℕ} (h : m*n = 0) : m = 0 ∨ n = 0 := mul_eq_zero.mp h
abbrev ZeroProduct := @exercise_4_13

theorem exercise_4_17 (m n p : ℕ) : m^(n+p) = m^n * m^p := pow_add ..
abbrev ExponentSum := @exercise_4_17

theorem theorem_4N (m n p : ℕ) : (m < n ↔ m+p < n+p) ∧ (p ≠ 0 → (m < n ↔ m*p < n*p)) :=
  ⟨by omega, fun hp => (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hp)).symm⟩
abbrev StrictOrderArithmetic := @theorem_4N

theorem corollary_4P (m n p : ℕ) : (m+p = n+p → m = n) ∧ (m*p = n*p → p ≠ 0 → m = n) :=
  ⟨Nat.add_right_cancel, fun e h => Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h) e⟩
abbrev NaturalCancellation := @corollary_4P

theorem corollary_4Q : ¬ ∃ f : ℕ → ℕ, ∀ n, f (n+1) < f n := by
  rintro ⟨f, hf⟩
  have bound (n : ℕ) : f n + n ≤ f 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => have := hf n; omega
  have := bound (f 0 + 1)
  omega
abbrev NoDescendingSequence := @corollary_4Q

theorem exercise_4_19 (m d : ℕ) (h : d ≠ 0) : ∃ q r, m = d*q+r ∧ r < d :=
  ⟨m/d, m%d, (Nat.div_add_mod m d).symm, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
abbrev DivisionAlgorithm := @exercise_4_19

theorem exercise_4_22 (m p : ℕ) : m < m+(p+1) := by omega
abbrev AddingSuccessorIncreases := @exercise_4_22

theorem exercise_4_23 {m n : ℕ} (h : m < n) : ∃ p : ℕ, m+(p+1) = n := ⟨n-m-1, by omega⟩
abbrev StrictDifference := @exercise_4_23

theorem exercise_4_24 {m n p q : ℕ} (h : m+n = p+q) : m < p ↔ q < n := by omega
abbrev BalancedSums := @exercise_4_24

theorem exercise_4_36 (h : ℕ → ℕ) (z : h 0 = 3) (s : ∀ n, h (n+1) = 2 * h n) : h 4 = 48 := by
  rw [s 3, s 2, s 1, s 0, z]
abbrev FourthDouble := @exercise_4_36

theorem exercise_4_38 (h : ℕ → ℕ) (z : h 0 = 1) (s : ∀ n, h (n+1) = h n+3) (n : ℕ) : h n = 3*n+1 := by
  induction n with
  | zero => exact z
  | succ n ih => rw [s, ih]; omega
abbrev StepThreeFormula := @exercise_4_38

theorem exercise_4_39 (h : ℕ → ℕ) (z : h 0 = 1) (s : ∀ n, h (n+1) = h n+2*n+1) (n : ℕ) : h n = n^2+1 := by
  induction n with
  | zero => exact z
  | succ n ih => rw [s, ih]; ring
abbrev OddIncrements := @exercise_4_39

theorem exercise_4_40 (h : ℕ → ℕ) (e : ∀ n, h n = 5*n+2) (n : ℕ) : h (n+1) = h n+5 := by rw [e, e]; omega
abbrev AffineSuccessor := @exercise_4_40

end Enderton.ElementsOfSetTheory.Chapter04
