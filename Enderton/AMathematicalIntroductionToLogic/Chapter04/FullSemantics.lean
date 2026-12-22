import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card

noncomputable section
namespace Enderton.AMathematicalIntroductionToLogic.Chapter04

abbrev p296_l18 (A : Type*) (n : ℕ) := (Fin (n + 1) → A) → Prop
abbrev RelationValue := @p296_l18

abbrev p296_l24 (A : Type*) (n : ℕ) := (Fin (n + 1) → A) → A
abbrev OperationValue := @p296_l24

theorem example_4_1_1 {A : Type*} [LinearOrder A] :
    (∀ X : A → Prop, (∃ x, X x) → ∃ x, X x ∧ ∀ y, X y → x ≤ y) ↔
    (∀ X : Set A, X.Nonempty → ∃ x, IsLeast X x) := by
  constructor
  · intro h X hx
    obtain ⟨x, mem, least⟩ := h X hx
    exact ⟨x, mem, fun y hy => least y hy⟩
  · intro h X hx
    obtain ⟨x, mem, least⟩ := h {x | X x} hx
    exact ⟨x, mem, fun _ hy => least hy⟩
abbrev SecondOrderLeastElements := @example_4_1_1

theorem example_4_1_2 (X : ℕ → Prop) (zero : X 0) (step : ∀ n, X n → X (n+1)) : ∀ n, X n :=
  Nat.rec zero step
abbrev InductionInStandardModel := @example_4_1_2

theorem example_4_1_3_relation {A : Type*} {n : ℕ} (matrix : (Fin (n+1) → A) → Prop) :
    ∃ R : p296_l18 A n, ∀ xs, R xs ↔ matrix xs := ⟨matrix, fun _ => Iff.rfl⟩
abbrev FullRelationComprehension := @example_4_1_3_relation

theorem example_4_1_3_function {A : Type*} {n : ℕ} (R : (Fin (n+1) → A) → A → Prop)
    (h : ∀ xs, ∃! y, R xs y) : ∃ f : p296_l24 A n, ∀ xs y, f xs = y ↔ R xs y := by
  refine ⟨fun xs => Classical.choose (h xs), ?_⟩
  intro xs y
  obtain ⟨mem, uniq⟩ := Classical.choose_spec (h xs)
  exact ⟨fun e => e ▸ mem, fun hy => (uniq y hy).symm⟩
abbrev FullFunctionComprehension := @example_4_1_3_function

theorem example_4_1_4 (X : Set ℝ) (hb : BddAbove X) (hne : X.Nonempty) :
    ∃ y : ℝ, ∀ t, (∀ z ∈ X, z ≤ t) ↔ y ≤ t := by
  exact ⟨sSup X, fun _ => ⟨fun h => csSup_le hne h, fun h _ hz => (le_csSup hb hz).trans h⟩⟩
abbrev RealSupremumSentence := @example_4_1_4

theorem theorem_41A_size_argument : (∀ F : Finset ℕ, ∃ k : ℕ, 0 < k ∧ ∀ n ∈ F, n ≤ k) ∧
    ¬ ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, n ≤ k := by
  constructor
  · intro F
    exact ⟨F.sup id + 1, Nat.succ_pos _, fun n hn =>
      (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)⟩
  · rintro ⟨k, _, h⟩
    exact (Nat.lt_succ_self k).not_ge (h (k + 1))
abbrev FiniteSizesHaveNoUniformWitness := @theorem_41A_size_argument

theorem exercise_4_1_1_corrected {A : Type*} (z : A) (s : A → A) (nz : ∀ x, s x ≠ z)
    (inj : Function.Injective s) (ind : ∀ X : A → Prop, X z → (∀ x, X x → X (s x)) → ∀ x, X x) :
    ∃ f : ℕ ≃ A, f 0 = z ∧ ∀ n, f (n+1) = s (f n) := by
  let g : ℕ → A := Nat.rec z (fun _ a => s a)
  have onto : Function.Surjective g := by
    apply ind (fun x => ∃ n, g n = x) ⟨0, rfl⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨n+1, rfl⟩
  have one : Function.Injective g := by
    intro m n h
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact (nz (g n) h.symm).elim
    | succ m ih =>
      cases n with
      | zero => exact (nz (g m) h).elim
      | succ n => exact congrArg Nat.succ (ih n (inj (show s (g m) = s (g n) from h)))
  exact ⟨Equiv.ofBijective g ⟨one, onto⟩, rfl, fun _ => rfl⟩
abbrev PeanoCategoricity := @exercise_4_1_1_corrected

theorem p301_l06 {A : Type*} (R : A → A → Prop) :
    (∀ x, ∃ y, R x y) ↔ ∃ f : A → A, ∀ x, R x (f x) := Classical.skolem
abbrev SkolemWitness := @p301_l06

theorem p301_l17 {A : Type*} (R : A → A → A → A → A → A → Prop) :
    (∃ a, ∀ x, ∃ b, ∀ y z, ∃ c, R a x b y z c) ↔
      ∃ (a : A) (f : A → A) (g : A → A → A → A), ∀ x y z, R a x (f x) y z (g x y z) := by
  constructor
  · rintro ⟨a, h⟩
    have aux := fun x => Classical.choose_spec (h x)
    exact ⟨a, fun x => Classical.choose (h x), fun x y z => Classical.choose (aux x y z),
      fun x y z => Classical.choose_spec (aux x y z)⟩
  · rintro ⟨a, f, g, h⟩
    exact ⟨a, fun x => ⟨f x, fun y z => ⟨g x y z, h x y z⟩⟩⟩
abbrev NestedSkolemWitnesses := @p301_l17

theorem p304_l09 : ∃ R : Bool → Bool → Prop, (∀ x, ∃ y, R x y) ∧ ¬ ∃ y, ∀ x, R x y := by
  refine ⟨Eq, fun x => ⟨x, rfl⟩, ?_⟩
  rintro ⟨y, h⟩
  exact (show false ≠ true by decide) ((h false).trans (h true).symm)
abbrev NoConstantWitness := @p304_l09

structure p314_l55 (A : Type*) where
  relations : ∀ n, Set (p296_l18 A n)
  operations : ∀ n, Set (p296_l24 A n)
abbrev GeneralPrestructureDomains := @p314_l55

end Enderton.AMathematicalIntroductionToLogic.Chapter04
