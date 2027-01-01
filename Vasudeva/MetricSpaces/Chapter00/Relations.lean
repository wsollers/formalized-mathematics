import Vasudeva.MetricSpaces.Chapter00.Sets

namespace Vasudeva.MetricSpaces.Chapter00
open Set
variable {X ι : Type*}

abbrev p011_l06 (graph : Set (X × X)) (x y : X) := (x, y) ∈ graph
abbrev GraphRelation := @p011_l06

abbrev p011_l08 (relation : X → X → Prop) := Equivalence relation
abbrev EquivalenceLaws := @p011_l08

def p011_l13 (relation : X → X → Prop) (x : X) := {y | relation x y}
abbrev RelationClass := @p011_l13

theorem p011_l15 {relation : X → X → Prop} (laws : Equivalence relation) :
    (∀ x y, p011_l13 relation x = p011_l13 relation y ∨
      Disjoint (p011_l13 relation x) (p011_l13 relation y)) ∧
    (∀ x, x ∈ p011_l13 relation x) ∧ (⋃ x, p011_l13 relation x) = univ := by
  refine ⟨?_, laws.refl, eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨x, laws.refl x⟩)⟩
  intro x y
  by_cases related : relation x y
  · left
    ext z
    exact ⟨fun xz => laws.trans (laws.symm related) xz, fun yz => laws.trans related yz⟩
  · exact Or.inr (disjoint_left.mpr fun _ xz yz => related (laws.trans xz (laws.symm yz)))
abbrev EquivalenceClassesPartition := @p011_l15

def sameBlock (blocks : ι → Set X) (x y : X) : Prop := ∃ i, x ∈ blocks i ∧ y ∈ blocks i

-- `B.Nonempty` added because of Errata Vasudeva-002.
theorem p011_l18 (blocks : ι → Set X) (apart : p009_l46 blocks)
    (cover : (⋃ i, blocks i) = univ) :
    Equivalence (sameBlock blocks) ∧
    ∀ B, B ∈ range (p011_l13 (sameBlock blocks)) ↔ B ∈ range blocks ∧ B.Nonempty := by
  have uniqueBlock : ∀ {i j x}, x ∈ blocks i → x ∈ blocks j → i = j :=
    fun {_ _ _} first second => by
      by_contra different
      exact disjoint_left.mp (apart different) first second
  have covered (x : X) : ∃ i, x ∈ blocks i :=
    mem_iUnion.mp (cover.symm ▸ mem_univ x : x ∈ ⋃ i, blocks i)
  have classOf {x : X} {i : ι} (member : x ∈ blocks i) :
      p011_l13 (sameBlock blocks) x = blocks i := by
    ext y
    constructor
    · rintro ⟨j, belongs, other⟩
      exact uniqueBlock belongs member ▸ other
    · exact fun other => ⟨i, member, other⟩
  constructor
  · constructor
    · intro x
      obtain ⟨i, member⟩ := covered x
      exact ⟨i, member, member⟩
    · rintro x y ⟨i, first, second⟩
      exact ⟨i, second, first⟩
    · rintro x y z ⟨i, first, middle⟩ ⟨j, middle', last⟩
      exact ⟨i, first, uniqueBlock middle' middle ▸ last⟩
  · intro B
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨i, member⟩ := covered x
      rw [classOf member]
      exact ⟨⟨i, rfl⟩, x, member⟩
    · rintro ⟨⟨i, rfl⟩, x, member⟩
      exact ⟨x, classOf member⟩
abbrev ClassesAreNonemptyBlocks := @p011_l18

theorem p011_l22_counterexample :
    let blocks := fun i : Bool => if i then (univ : Set Unit) else ∅
    p009_l46 blocks ∧ (⋃ i, blocks i) = univ ∧
      blocks false ∉ range (p011_l13 (sameBlock blocks)) := by
  intro blocks
  refine ⟨?_, eq_univ_of_forall (fun _ => mem_iUnion.mpr ⟨true, mem_univ _⟩), ?_⟩
  · intro i j different
    cases i <;> cases j <;> simp_all [blocks]
  · rintro ⟨x, equal⟩
    have member : x ∈ p011_l13 (sameBlock blocks) x := ⟨true, mem_univ _, mem_univ _⟩
    rw [equal] at member
    exact member
abbrev EmptyBlockIsNotAClass := p011_l22_counterexample

end Vasudeva.MetricSpaces.Chapter00
