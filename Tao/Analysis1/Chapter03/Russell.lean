import Mathlib.Data.Nat.Find
import Tao.Analysis1.Chapter03.Fundamentals

/-! §3.2. A hypothetical object universe with a membership relation.
The proposed comprehension principle is a proposition, not a postulate. -/

namespace Tao.Analysis1.Chapter03

variable {U : Type*} (M : U → U → Prop)

def axiom_3_8 : Prop := ∀ P : U → Prop, ∃ A, ∀ x, M x A ↔ P x

abbrev UnrestrictedComprehension := @axiom_3_8

theorem p063_l31 (h : axiom_3_8 M) (blue natural isSet : U → Prop) :
    (∃ B, ∀ x, M x B ↔ blue x) ∧ (∃ N, ∀ x, M x N ↔ natural x) ∧
    (∃ S, ∀ x, M x S ↔ isSet x) := ⟨h blue, h natural, h isSet⟩

abbrev ComprehensionInstances := @p063_l31

theorem p064_l04 :
    Sum.inr ({2,3,4} : Set ℕ) ∉ (Sum.inl : ℕ → ℕ ⊕ Set ℕ) '' {2,3,4} := by simp

abbrev TripleExcludesItself := p064_l04

theorem p064_l06 (isSet : U → Prop) (S : U) (hs : isSet S)
    (h : ∀ x, M x S ↔ isSet x) : M S S ∧ ¬(isSet S ∧ ¬M S S) :=
  ⟨(h S).mpr hs, fun k => k.2 ((h S).mpr hs)⟩

abbrev AllSetsWouldContainItself := @p064_l06

theorem p064_l11 (isSet : U → Prop) :
    ¬ ∃ R, isSet R ∧ ∀ x, M x R ↔ isSet x ∧ ¬M x x := by
  rintro ⟨R, hr, h⟩
  have no : ¬M R R := fun p => ((h R).mp p).2 p
  exact no ((h R).mpr ⟨hr, no⟩)

abbrev RussellDiagonal := @p064_l11

theorem p064_l13 : ¬ axiom_3_8 M := by
  intro h
  obtain ⟨R, hr⟩ := h (fun x => True ∧ ¬M x x)
  exact p064_l11 M (fun _ => True) ⟨R, trivial, hr⟩

abbrev NoUnrestrictedComprehension := @p064_l13

theorem p064_l18 (h : axiom_3_8 M) : ∃ Ω, (∀ x, M x Ω) ∧ M Ω Ω := by
  obtain ⟨Ω,k⟩ := h (fun _ => True)
  exact ⟨Ω,fun x => (k x).mpr trivial,(k Ω).mpr trivial⟩

abbrev UniversalSetContainsItself := @p064_l18

theorem p064_l23 (level : U → ℕ) (h : ∀ x y, M x y → level x < level y) (x : U) :
    ¬ M x x := fun hx => lt_irrefl _ (h x x hx)

abbrev StrictLevelsPreventLoops := @p064_l23

theorem p064_l25 :
    let A : Set ℕ := {3,4,7}
    let B : Set (ℕ ⊕ Set ℕ) := Sum.inl '' A ∪ {.inr A}
    37 ∈ (Set.univ : Set ℕ) ∧ (∅ : Set ℕ) ⊆ A ∧
      B = {.inl 3, .inl 4, .inl 7, .inr A} := by
  dsimp
  refine ⟨trivial, Set.empty_subset _, ?_⟩
  simp only [Set.image_insert_eq, Set.image_singleton]
  ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto

abbrev FirstHierarchyLevels := p064_l25

theorem p064_l40 : ∀ A : Set Empty, A = ∅ := fun _ => Set.ext fun x => nomatch x

abbrev FirstPureLevel := p064_l40

theorem axiom_3_9 (A : ZFSet.{0}) (h : A ≠ ∅) : ∃ x ∈ A, x ∩ A = ∅ := by
  obtain ⟨x,hx,k⟩ := ZFSet.regularity A h
  refine ⟨x,hx,Eq.trans ?_ k⟩
  exact SetLike.ext fun _ => ZFSet.mem_inter.trans (and_comm.trans ZFSet.mem_inter.symm)

abbrev Regularity := axiom_3_9

theorem axiom_3_9_levels (level : U → ℕ) (isSet : U → Prop)
    (lower : ∀ x y, M x y → level x < level y) (A : U) (ha : ∃ x, M x A) :
    ∃ x, M x A ∧ (¬ isSet x ∨ ∀ y, M y A → ¬ M y x) := by
  classical
  have h : ∃ n, ∃ x, M x A ∧ level x = n := by
    obtain ⟨x, hx⟩ := ha
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec h
  refine ⟨x, hx, .inr (fun y hy hyx => ?_)⟩
  exact (not_lt_of_ge (Nat.find_min' h ⟨y, hy, rfl⟩)) ((lower y x hyx).trans_eq he)

abbrev RegularityWithAtoms := @axiom_3_9_levels

theorem p065_l07 :
    let L : ℕ ⊕ Set ℕ := .inr {3,4}
    let low : Set (ℕ ⊕ Set ℕ) := {.inl 3, .inl 4}
    let high := insert L low
    let A : Set ((ℕ ⊕ Set ℕ) ⊕ Set (ℕ ⊕ Set ℕ)) := {.inl L, .inr high}
    Sum.inl L ∈ A ∧ Sum.inr high ∈ A ∧ Disjoint (Sum.inl '' low) A ∧
      Sum.inl L ∈ (Sum.inl '' high : Set ((ℕ ⊕ Set ℕ) ⊕ Set (ℕ ⊕ Set ℕ))) := by
  simp [Set.image_insert_eq, Set.disjoint_left]

abbrev LowerAndHigherMember := p065_l07

theorem exercise_3_2_1_empty (h : axiom_3_8 M) : ∃ E, ∀ x, ¬M x E := by
  obtain ⟨E, e⟩ := h (fun _ => False)
  exact ⟨E, fun x => (e x).mp⟩

abbrev ComprehendEmpty := @exercise_3_2_1_empty

theorem exercise_3_2_1_pair (h : axiom_3_8 M) (a b : U) :
    (∃ S, ∀ x, M x S ↔ x = a) ∧ (∃ P, ∀ x, M x P ↔ x = a ∨ x = b) :=
  ⟨h (· = a), h (fun x => x = a ∨ x = b)⟩

abbrev ComprehendSingletonAndPair := @exercise_3_2_1_pair

theorem exercise_3_2_1_union (h : axiom_3_8 M) (A B : U) :
    ∃ C, ∀ x, M x C ↔ M x A ∨ M x B := h (fun x => M x A ∨ M x B)

abbrev ComprehendUnion := @exercise_3_2_1_union

theorem exercise_3_2_1_separation (h : axiom_3_8 M) (A : U) (P : U → Prop) :
    ∃ B, ∀ x, M x B ↔ M x A ∧ P x := h (fun x => M x A ∧ P x)

abbrev ComprehendSelection := @exercise_3_2_1_separation

theorem exercise_3_2_1_replacement (h : axiom_3_8 M) (A : U) (P : U → U → Prop)
    (_unique : ∀ x, M x A → ∀ y z, P x y → P x z → y = z) :
    ∃ B, ∀ y, M y B ↔ ∃ x, M x A ∧ P x y := h (fun y => ∃ x, M x A ∧ P x y)

abbrev ComprehendOutputs := @exercise_3_2_1_replacement

theorem exercise_3_2_1_infinity (h : axiom_3_8 M) (e : ℕ ↪ U) :
    ∃ N, (∀ x, M x N ↔ x ∈ Set.range e) ∧
      ∃ (z : {x // M x N}) (s : {x // M x N} → {x // M x N}), Chapter02.p038_l04 z s := by
  obtain ⟨N, hn⟩ := h (· ∈ Set.range e)
  let f : ℕ → {x // M x N} := fun n => ⟨e n, (hn _).mpr ⟨n, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ k => e.injective (congrArg Subtype.val k), ?_⟩
    intro y
    obtain ⟨n, en⟩ := (hn y.val).mp y.property
    exact ⟨n, Subtype.ext en⟩
  exact ⟨N, hn, _, _, Chapter02.remark_2_1_14 (Equiv.ofBijective f hf)⟩

abbrev ComprehendEmbeddedNaturals := @exercise_3_2_1_infinity

theorem exercise_3_2_2_self (A : ZFSet.{0}) : A ∉ A := by
  have h : ({A} : ZFSet.{0}) ≠ ∅ := fun e =>
    ZFSet.notMem_empty A ((congrArg (A ∈ ·) e).mp (ZFSet.mem_singleton.mpr rfl))
  obtain ⟨x, hx, he⟩ := axiom_3_9 _ h
  obtain rfl := ZFSet.mem_singleton.mp hx
  intro m
  exact ZFSet.notMem_empty _ ((congrArg (_ ∈ ·) he).mp (ZFSet.mem_inter.mpr ⟨m, hx⟩))

abbrev NoMembershipLoop := exercise_3_2_2_self

theorem exercise_3_2_2_pair (A B : ZFSet.{0}) : A ∉ B ∨ B ∉ A := by
  have a : A ∈ ({A,B} : ZFSet.{0}) := ZFSet.mem_pair.mpr (.inl rfl)
  have b : B ∈ ({A,B} : ZFSet.{0}) := ZFSet.mem_pair.mpr (.inr rfl)
  have h : ({A,B} : ZFSet.{0}) ≠ ∅ := fun e =>
    ZFSet.notMem_empty A ((congrArg (A ∈ ·) e).mp a)
  obtain ⟨x, hx, he⟩ := axiom_3_9 _ h
  rcases ZFSet.mem_pair.mp hx with rfl | rfl
  · right; intro m
    exact ZFSet.notMem_empty B ((congrArg (B ∈ ·) he).mp (ZFSet.mem_inter.mpr ⟨m, b⟩))
  · left; intro m
    exact ZFSet.notMem_empty A ((congrArg (A ∈ ·) he).mp (ZFSet.mem_inter.mpr ⟨m, a⟩))

abbrev NoMutualMembership := exercise_3_2_2_pair

theorem exercise_3_2_3 (sep : ∀ A (P : U → Prop), ∃ B, ∀ x, M x B ↔ M x A ∧ P x) :
    axiom_3_8 M ↔ ∃ Ω, ∀ x, M x Ω := by
  constructor
  · intro h
    obtain ⟨Ω, hΩ⟩ := h (fun _ => True)
    exact ⟨Ω, fun x => (hΩ x).mpr trivial⟩
  · rintro ⟨Ω, hΩ⟩ P
    obtain ⟨B, hB⟩ := sep Ω P
    exact ⟨B, fun x => (hB x).trans (and_iff_right (hΩ x))⟩

abbrev ComprehensionIffUniversalSet := @exercise_3_2_3

theorem exercise_3_2_3_foundation :
    (¬ ∃ Ω : ZFSet.{0}, ∀ x, x ∈ Ω) ∧ ¬ axiom_3_8 (fun x y : ZFSet.{0} => x ∈ y) := by
  have no : ¬ ∃ Ω : ZFSet.{0}, ∀ x, x ∈ Ω := by
    rintro ⟨Ω, h⟩
    exact exercise_3_2_2_self Ω (h Ω)
  exact ⟨no, fun h => no ((exercise_3_2_3 _ (fun A P =>
    ⟨ZFSet.sep P A, fun _ => ZFSet.mem_sep⟩)).mp h)⟩

abbrev FoundationExcludesComprehension := exercise_3_2_3_foundation

end Tao.Analysis1.Chapter03
