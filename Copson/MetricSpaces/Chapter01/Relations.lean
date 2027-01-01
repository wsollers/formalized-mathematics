import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open Set
namespace Copson.MetricSpaces.Chapter01

abbrev p014_l27 : Fin 4 → ℕ → ℕ → Prop :=
  fun index a b => match index.val with
    | 0 => a < b
    | 1 => a ≡ b [MOD 3]
    | 2 => a ∣ b
    | _ => b ∣ a
abbrev ArithmeticRelations := p014_l27

-- Homogeneous plane coordinates; the symmetric matrix gives the polar form.
def p014_l31 (form : Fin 3 → Fin 3 → ℝ) (_symmetric : ∀ i j, form i j = form j i)
    (x y : {v : Fin 3 → ℝ // v ≠ 0}) : Prop :=
  ∑ i, ∑ j, x.val i * form i j * y.val j = 0
abbrev ConicConjugacy := p014_l31

def p015_l02 {Person Country : Type*} (father : Person → Option Person)
    (nationality : Person → Country) (a b : Person) : Prop × Prop :=
  (father b = some a, nationality a = nationality b)
abbrev ParentAndNationalityRelations := @p015_l02

abbrev p015_l08 (X Y : Type*) := X × Y
abbrev CartesianProduct := p015_l08

variable {X : Type*}

def p015_l14 (graph : Set (X × X)) : Prop := ∀ x : X, ∃ y, (x, y) ∈ graph
abbrev LeftTotal := @p015_l14

def p015_l20 (graph : Set (X × X)) := graph.Nonempty ∧ p015_l14 graph
abbrev TotalNonemptyRelation := @p015_l20

theorem p015_l18_counterexample :
    p015_l14 (∅ : Set (Empty × Empty)) ∧ ¬(∅ : Set (Empty × Empty)).Nonempty :=
  ⟨fun x => Empty.elim x, by simp⟩
abbrev EmptyTotalRelation := p015_l18_counterexample

-- `[Nonempty X]` added because of Errata Copson-006.
theorem p015_l18_corrected [Nonempty X] {graph : Set (X × X)} (total : p015_l14 graph) :
    graph.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, related⟩ := total x
  exact ⟨(x, y), related⟩
abbrev InhabitedTotalRelation := @p015_l18_corrected

theorem p015_l22 (relation : X → X → Prop) :
    Equivalence relation ↔ Reflexive relation ∧ Symmetric relation ∧ Transitive relation :=
  ⟨fun equiv => ⟨equiv.refl, fun ⦃_ _⦄ h => equiv.symm h,
      fun ⦃_ _ _⦄ h₁ h₂ => equiv.trans h₁ h₂⟩,
   fun laws => ⟨laws.1, fun h => laws.2.1 h, fun h₁ h₂ => laws.2.2 h₁ h₂⟩⟩
abbrev EquivalenceLaws := @p015_l22

theorem p015_l25 : Transitive (fun x y : ℕ => x < y) ∧
    ¬Reflexive (fun x y : ℕ => x < y) ∧ ¬Symmetric (fun x y : ℕ => x < y) :=
  ⟨fun ⦃_ _ _⦄ => lt_trans, fun refl => lt_irrefl _ (refl 0),
   fun symm => (by norm_num : ¬ (1 : ℕ) < 0) (symm (by decide : (0 : ℕ) < 1))⟩
abbrev StrictOrderLaws := p015_l25

theorem p015_l27 : Reflexive (fun x y : ℕ => x ∣ y) ∧
    Transitive (fun x y : ℕ => x ∣ y) ∧ ¬Symmetric (fun x y : ℕ => x ∣ y) :=
  ⟨dvd_refl, fun ⦃_ _ _⦄ => dvd_trans, fun symm =>
    (by decide : ¬ (2 : ℕ) ∣ 1) (symm (one_dvd 2))⟩
abbrev DivisibilityLaws := p015_l27

theorem p015_l28 : Equivalence (Nat.ModEq 3) :=
  ⟨Nat.ModEq.refl, fun related => related.symm, fun first second => first.trans second⟩
abbrev ResidueEquivalence := p015_l28

def p015_l31 (relation : Setoid X) (representative : X) : Set X :=
  {x | relation x representative}
abbrev ClassOf := @p015_l31

theorem p015_l33 :
    let residues : Setoid ℕ := ⟨Nat.ModEq 3, p015_l28⟩
    let progressions := fun r : ℕ => {n : ℕ | n % 3 = r}
    residues.classes = {progressions 0, progressions 1, progressions 2} ∧
      residues.classes.ncard = 3 := by
  let residues : Setoid ℕ := ⟨Nat.ModEq 3, p015_l28⟩
  let progressions := fun r : ℕ => {n : ℕ | n % 3 = r}
  have classes : residues.classes = {progressions 0, progressions 1, progressions 2} := by
    ext block
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨representative, rfl⟩
      change {n | n % 3 = representative % 3} = _ ∨
        {n | n % 3 = representative % 3} = _ ∨ {n | n % 3 = representative % 3} = _
      have alternatives : representative % 3 = 0 ∨ representative % 3 = 1 ∨
          representative % 3 = 2 := by omega
      rcases alternatives with zero | one | two
      · exact Or.inl (by rw [zero])
      · exact Or.inr (Or.inl (by rw [one]))
      · exact Or.inr (Or.inr (by rw [two]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  refine ⟨classes, ?_⟩
  change residues.classes.ncard = 3
  have distinct {i j : ℕ} (small : i < 3) (different : i ≠ j) :
      progressions i ≠ progressions j := by
    intro same
    have member : i ∈ progressions i := Nat.mod_eq_of_lt small
    rw [same] at member
    exact different ((Nat.mod_eq_of_lt small).symm.trans member)
  rw [classes, ncard_insert_of_notMem (by
    simp only [mem_insert_iff, mem_singleton_iff]
    exact not_or.mpr ⟨distinct (by decide) (by decide), distinct (by decide) (by decide)⟩),
    ncard_insert_of_notMem (by
      rw [mem_singleton_iff]
      exact distinct (by decide) (by decide)), ncard_singleton]
abbrev ThreeResidueClasses := p015_l33

theorem p015_l37 (relation : Setoid X) (a b : X) :
    relation a b ↔ p015_l31 relation a = p015_l31 relation b := by
  constructor
  · intro related
    ext x
    exact ⟨fun first => relation.trans' first related,
      fun second => relation.trans' second (relation.symm' related)⟩
  · intro equal
    have member : a ∈ p015_l31 relation a := relation.refl' a
    rw [equal] at member
    exact member
abbrev EqualClassesCriterion := @p015_l37

abbrev p016_l08 (blocks : Set (Set X)) := Setoid.IsPartition blocks
abbrev Partition := @p016_l08

theorem p016_l11 (relation : Setoid X) {first second : Set X}
    (left : first ∈ relation.classes) (right : second ∈ relation.classes) :
    first = second ∨ Disjoint first second := by
  by_cases same : first = second
  · exact Or.inl same
  · exact Or.inr ((Setoid.isPartition_classes relation).pairwiseDisjoint left right same)
abbrev ClassesCoincideOrDisjoint := @p016_l11

theorem p016_l13 (relation : Setoid X) : p016_l08 relation.classes :=
  Setoid.isPartition_classes relation
abbrev ClassesPartitionCarrier := @p016_l13

end Copson.MetricSpaces.Chapter01
