import Schroder.OrderedSets.Chapter01.Basics
import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Finite

namespace Schroder.OrderedSets.Chapter02

open Set Chapter01

variable {P : Type*} [PartialOrder P]

abbrev definition_2_1 (S : Set P) := IsChain (· ≤ ·) S
abbrev Chain := @definition_2_1

theorem remark_2_3_1 : ¬ definition_1_18 ℕ := by
  intro h
  obtain ⟨x, hx⟩ := h Nat.succ (fun _ _ he => Nat.succ_le_succ he)
  exact Nat.succ_ne_self x hx
abbrev ChainWithoutFixedPointProperty := remark_2_3_1

abbrev definition_2_4 (x : P) := IsMin x
abbrev MinimalPoint := @definition_2_4

def definition_2_5 [Finite P] (rank : P → ℕ) : Prop :=
  ∀ p n, rank p = n ↔ Minimal (fun x => n ≤ rank x) p
abbrev RankBySuccessiveMinima := @definition_2_5

noncomputable def definition_2_7 (C : Set P) (_h : IsChain (· ≤ ·) C) (_hf : C.Finite) : ℤ :=
  (Nat.card C : ℤ) - 1
noncomputable abbrev ChainLength := @definition_2_7

-- `none` records unbounded finite lengths; the empty chain has length −1.
def definition_2_10 (P : Type*) [PartialOrder P] (height : Option ℤ) : Prop :=
  let lengths := {n : ℤ | ∃ (C : Set P) (h : IsChain (· ≤ ·) C) (hf : C.Finite),
    definition_2_7 C h hf = n}
  match height with
  | some n => IsGreatest lengths n
  | none => ¬ BddAbove lengths
abbrev Height := @definition_2_10

abbrev definition_2_13 (P : Type*) [PartialOrder P] := (P ≃o P) × (P →o P)
abbrev AutomorphismAndEndomorphism := @definition_2_13

abbrev definition_2_15 (p : P) := IsMax p
abbrev MaximalPoint := @definition_2_15

abbrev definition_2_16 (A : Set P) := lowerBounds A
abbrev LowerBoundSet := @definition_2_16

abbrev definition_2_17 (A : Set P) := upperBounds A
abbrev UpperBoundSet := @definition_2_17

abbrev definition_2_19 (S : Set P) := IsAntichain (· ≤ ·) S
abbrev Antichain := @definition_2_19

theorem proposition_2_20 [Finite P] (A : Set P) (hA : IsAntichain (· ≤ ·) A) :
    ∃ B, IsMaxAntichain (· ≤ ·) B ∧ A ⊆ B := by
  let F := {B : Set P | IsAntichain (· ≤ ·) B}
  obtain ⟨B, h, hb, maximal⟩ := F.toFinite.exists_le_maximal (show A ∈ F from hA)
  exact ⟨B, ⟨hb, fun _ hc sub => Subset.antisymm sub (maximal hc sub)⟩, h⟩
abbrev FiniteAntichainExtension := @proposition_2_20

theorem proposition_2_21 (S : Set P) :
    IsChain (· ≤ ·) S ↔ ¬∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬x ≤ y ∧ ¬y ≤ x := by
  constructor
  · rintro h ⟨x, hx, y, hy, ne, a, b⟩
    exact (h hx hy ne).elim a b
  · intro h x hx y hy ne
    by_contra e
    exact h ⟨x, hx, y, hy, ne, fun hxy => e (.inl hxy), fun hyx => e (.inr hyx)⟩
abbrev ChainWithoutIncomparablePair := @proposition_2_21

def definition_2_22 (P : Type*) [PartialOrder P] (width : Option ℕ) : Prop :=
  let sizes := {n : ℕ | ∃ A : Set P, IsAntichain (· ≤ ·) A ∧ A.Finite ∧ Nat.card A = n}
  match width with
  | some n => IsGreatest sizes n
  | none => ¬ BddAbove sizes
abbrev Width := @definition_2_22

abbrev definition_2_24 (C : Set P) := IsMaxChain (· ≤ ·) C
abbrev MaximalChain := @definition_2_24

def definition_2_25 (p : P) : Set P := Ici p ∪ Iic p
abbrev ComparabilityNeighborhood := @definition_2_25

noncomputable def definition_2_31_1 (n : ℕ) :=
  Nat.card {A : Set (Set (Fin n)) // IsAntichain (· ≤ ·) A}
noncomputable abbrev DedekindCount := definition_2_31_1

noncomputable def definition_2_31_2 (n : ℕ) :=
  Nat.card {A : Set (Set (Fin n)) // IsAntichain (· ≤ ·) A ∧ ⋃₀ A = univ}
noncomputable abbrev CoveringAntichainCount := definition_2_31_2

noncomputable def definition_2_33 (n j : ℕ) :=
  Nat.card {A : Set (Set (Fin n)) // IsAntichain (· ≤ ·) A ∧ ⋃₀ A = univ ∧ Nat.card A = j}
noncomputable abbrev CoveringAntichainsBySize := definition_2_33

def definition_2_37 {n : ℕ} (f : Fin (n + 1) → P) : Prop :=
  Function.Injective f ∧ ∃ parity : ℕ, parity < 2 ∧ ∀ i j,
    f i < f j ↔ i.val % 2 = parity ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
abbrev InducedFence := @definition_2_37

def definition_2_40 {n : ℕ} (c : Fin n → P) : Prop :=
  4 ≤ n ∧ n % 2 = 0 ∧ Function.Injective c ∧ ∀ i j,
    c i < c j ↔ i.val % 2 = 0 ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
abbrev Crown := @definition_2_40

def definition_2_43 (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y : P, ∃ n : ℕ, ∃ f : Fin (n + 1) → P,
    definition_2_37 f ∧ f 0 = x ∧ f (Fin.last n) = y
abbrev FenceConnected := @definition_2_43

def definition_2_47 (S : Set P) : Prop := Maximal (fun A : Set P => definition_2_43 A) S
abbrev ConnectedComponent := @definition_2_47

def definition_2_48 (x y : P) (d : Option ℕ) : Prop :=
  let lengths := {n : ℕ | ∃ f : Fin (n + 1) → P,
    definition_2_37 f ∧ f 0 = x ∧ f (Fin.last n) = y}
  match d with
  | some n => IsLeast lengths n
  | none => lengths = ∅
abbrev FenceDistance := @definition_2_48

def definition_2_52 (P : Type*) [PartialOrder P] : Prop :=
  ∀ C : Set P, IsChain (· ≤ ·) C → C.Nonempty → BddAbove C
abbrev InductivelyOrdered := @definition_2_52

theorem axiom_2_53_corrected [Nonempty P] (h : definition_2_52 P) : ∃ m : P, IsMax m :=
  zorn_le_nonempty h
abbrev InhabitedZornPrinciple := @axiom_2_53_corrected

theorem axiom_2_53_counterexample [IsEmpty P] : definition_2_52 P ∧ ¬∃ m : P, IsMax m := by
  constructor
  · rintro C _ ⟨x, _⟩
    exact isEmptyElim x
  · rintro ⟨x, _⟩
    exact isEmptyElim x
abbrev EmptyOrderObstruction := @axiom_2_53_counterexample

theorem theorem_2_54 {ι X : Type*} (A : ι → Set X) (h : ∀ i, (A i).Nonempty) :
    ∃ f : ι → X, ∀ i, f i ∈ A i :=
  ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩
abbrev IndexedSelection := @theorem_2_54

theorem proposition_2_55 (C : Set P) (h : IsChain (· ≤ ·) C) :
    ∃ M, IsMaxChain (· ≤ ·) M ∧ C ⊆ M := h.exists_maxChain
abbrev ChainExtension := @proposition_2_55

abbrev definition_2_56 (S : Set P) (s : P) := IsLeast S s
abbrev SmallestMember := @definition_2_56

def definition_2_57 (P : Type*) [PartialOrder P] : Prop :=
  ∀ S : Set P, S.Nonempty → ∃ a, IsLeast S a
abbrev LeastElementPrinciple := @definition_2_57

theorem p061_l34 (h : definition_2_57 P) (x y : P) : x ≤ y ∨ y ≤ x := by
  obtain ⟨z, hz, hl⟩ := h {x, y} ⟨x, by simp⟩
  rcases show z = x ∨ z = y from hz with rfl | rfl
  · exact Or.inl (hl (by simp))
  · exact Or.inr (hl (by simp))
abbrev WellOrderIsTotal := @p061_l34

theorem proposition_2_58 (h : definition_2_57 P) (x : P) (hx : ¬IsMax x) :
    ∃ y, x < y ∧ ∀ z, x < z → y ≤ z := by
  have ne : (Ioi x).Nonempty := by
    by_contra hn
    exact hx (fun z hz => by
      by_contra nz
      exact hn ⟨z, lt_of_le_not_ge hz nz⟩)
  obtain ⟨y, hy, hl⟩ := h _ ne
  exact ⟨y, hy, fun _ hz => hl hz⟩
abbrev ImmediateSuccessor := @proposition_2_58

def definition_2_61 (_h : definition_2_57 P) (V : Set P) : Prop := ∀ w ∉ V, w ∈ upperBounds V
abbrev InitialSegmentCondition := @definition_2_61

def definition_2_63 (A B : Set P) : Prop := A ⊆ B ∧ ∀ b ∈ B, ∃ a ∈ A, b ≤ a
abbrev CofinalIn := @definition_2_63

theorem proposition_2_44_paths (h : definition_1_18 P) (a b : P) :
    Relation.ReflTransGen p019_l20 a b := by
  classical
  by_contra hab
  let R := Relation.ReflTransGen p019_l20 a
  let f : P → P := fun x => if R x then b else a
  have hm : Monotone f := by
    intro x y xy
    have eq : R x ↔ R y := ⟨fun e => Relation.ReflTransGen.tail e (Or.inl xy), fun e => Relation.ReflTransGen.tail e (Or.inr xy)⟩
    simp only [f, eq, le_refl]
  obtain ⟨x, hx⟩ := h f hm
  change (if R x then b else a) = x at hx
  split at hx
  · rename_i e
    exact hab (hx.symm ▸ e : R b)
  · rename_i e
    exact e (hx ▸ (show R a from .refl))
abbrev ComparabilityPathFromFixedPoints := @proposition_2_44_paths

theorem p040_l31 [Finite P] {r : P → ℕ} (h : definition_2_5 r) : StrictMono r := by
  intro x y xy
  by_contra hxy
  exact xy.not_ge (((h y (r y)).mp rfl).2 (le_of_not_gt hxy) xy.le)
abbrev RankStrictlyIncreases := @p040_l31

theorem p051_l09_counterexample : definition_2_31_1 0 ≠ 1 := by
  let A := {s : Set (Set (Fin 0)) | IsAntichain (· ≤ ·) s}
  let u : A := ⟨∅, IsAntichain.empty⟩
  let v : A := ⟨{∅}, IsAntichain.singleton⟩
  intro h
  have ho : Nat.card A = 1 := h
  haveI : Subsingleton A := (Nat.card_eq_one_iff_unique.mp ho).1
  have eq := Subsingleton.elim u v
  have he : (∅ : Set (Set (Fin 0))) = {∅} := congrArg Subtype.val eq
  simp at he
abbrev EmptyFamilyAndSingletonDiffer := p051_l09_counterexample

theorem exercise_2_39 (A : Set P) (hA : IsAntichain (· ≤ ·) A) :
    ∃ B, IsMaxAntichain (· ≤ ·) B ∧ A ⊆ B := by
  let F := {B : Set P | IsAntichain (· ≤ ·) B}
  have step : ∀ C ⊆ F, IsChain (· ⊆ ·) C → C.Nonempty → ∃ D ∈ F, ∀ E ∈ C, E ⊆ D := by
    intro C sub hc _
    refine ⟨⋃₀ C, ?_, fun E hE => subset_sUnion_of_mem hE⟩
    rintro x ⟨X, hX, hx⟩ y ⟨Y, hY, hy⟩ ne
    rcases hc.total hX hY with xy | yx
    · exact (show IsAntichain (· ≤ ·) Y from sub hY) (xy hx) hy ne
    · exact (show IsAntichain (· ≤ ·) X from sub hX) hx (yx hy) ne
  obtain ⟨B, h, hb, maximal⟩ := zorn_subset_nonempty F step A hA
  exact ⟨B, ⟨hb, fun _ hc sub => Subset.antisymm sub (maximal hc sub)⟩, h⟩
abbrev ArbitraryAntichainExtension := @exercise_2_39

def definition_2_48_diameter (P : Type*) [PartialOrder P] (d : Option ℕ) : Prop :=
  let lengths := {n : ℕ | ∃ x y : P, definition_2_48 x y (some n)}
  match d with
  | some n => (∀ x y : P, ¬definition_2_48 x y none) ∧ IsGreatest lengths n
  | none => (∃ x y : P, definition_2_48 x y none) ∨ ¬BddAbove lengths
abbrev FenceDiameter := @definition_2_48_diameter

def definition_2_63_initial (A B : Set P) : Prop := A ⊆ B ∧ ∀ b ∈ B, ∃ a ∈ A, a ≤ b
abbrev CoinitialIn := @definition_2_63_initial

end Schroder.OrderedSets.Chapter02
