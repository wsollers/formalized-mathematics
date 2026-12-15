import Mathlib.Data.Set.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Tao.Analysis1.Chapter03.Boolean
import Tao.Analysis1.Chapter03.Images

/-! §3.4. Function spaces, power sets and operations on families. -/

namespace Tao.Analysis1.Chapter03

variable {X Y I : Type*}

theorem axiom_3_10 (X Y : Type*) : ∃ F : Set (X → Y), ∀ f, f ∈ F :=
  ⟨Set.univ, fun _ => trivial⟩

abbrev AllMapsFormASet := axiom_3_10

theorem axiom_3_10_pure (A B : ZFSet.{0}) :
    ∃ F : ZFSet.{0}, ∀ f, f ∈ F ↔ ZFSet.IsFunc A B f :=
  ⟨ZFSet.funs A B, fun _ => ZFSet.mem_funs⟩

abbrev PureFunctionSet := axiom_3_10_pure

theorem example_3_4_8 :
    let D : Set ℕ := {4,7}
    let a : D := ⟨4, by simp [D]⟩
    let b : D := ⟨7, by simp [D]⟩
    Function.Bijective (fun f : D → Fin 2 => (f a, f b)) ∧
    (Set.univ : Set (Fin 2 × Fin 2)) = {(0,0),(0,1),(1,0),(1,1)} ∧
    Fintype.card (Fin 2 × Fin 2) = 4 := by
  intro D a b
  refine ⟨⟨?_, ?_⟩, ?_, by simp⟩
  · intro f g h
    funext x
    rcases x.property with hx | hx
    · rw [show x = a from Subtype.ext hx]; exact congrArg Prod.fst h
    · rw [show x = b from Subtype.ext hx]; exact congrArg Prod.snd h
  · rintro ⟨i,j⟩
    exact ⟨fun x => if x.val = 4 then i else j, by simp [a,b]⟩
  · apply Set.ext
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp

abbrev FourBinaryAssignments := example_3_4_8

open scoped Classical in
theorem p075_l31 (X Y : Type*) [Fintype X] [Fintype Y] :
    Fintype.card (X → Y) = Fintype.card Y ^ Fintype.card X := by
  classical
  exact Fintype.card_fun

abbrev CountFunctionSpace := p075_l31

theorem exercise_3_4_6 (A : Set X) :
    (fun f : A → Fin 2 => Subtype.val '' (f ⁻¹' {1})) '' Set.univ = 𝒫 A := by
  classical
  ext B
  constructor
  · rintro ⟨f, _, rfl⟩ _ ⟨x, _, rfl⟩
    exact x.property
  · intro h
    change B ⊆ A at h
    let f : A → Fin 2 := fun x => if x.val ∈ B then 1 else 0
    refine ⟨f, trivial, Set.ext fun x => ?_⟩
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_contra hn
      simp [f, hn] at hy
    · intro hx
      exact ⟨⟨x, h hx⟩, by simp [f, hx], rfl⟩

abbrev SubsetsByBinaryReplacement := @exercise_3_4_6

theorem lemma_3_4_9 (A : Set X) : ∃ P : Set (Set X), ∀ B, B ∈ P ↔ B ⊆ A := by
  obtain ⟨F,hF⟩ := axiom_3_10 A (Fin 2)
  let fiber := fun f : A → Fin 2 => Subtype.val '' (f ⁻¹' {1})
  obtain ⟨P,hP⟩ := axiom_3_6 F (fun f B => fiber f = B) (fun _ _ _ _ h k => h.symm.trans k)
  have e : F = Set.univ := Set.eq_univ_iff_forall.mpr hF
  have k : P = fiber '' F := Set.ext hP
  exact ⟨P, fun B => by rw [k,e,show fiber '' Set.univ = 𝒫 A from exercise_3_4_6 A] <;> rfl⟩

abbrev PowerSetExists := @lemma_3_4_9

theorem remark_3_4_10 (a b c : X) :
    𝒫 ({a,b,c} : Set X) = {∅,{a},{b},{c},{a,b},{a,c},{b,c},{a,b,c}} := by
  simp only [Set.powerset_insert, Set.powerset_singleton, Set.image_union, Set.image_insert_eq,
    Set.image_singleton, insert_empty_eq]
  ext S
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

abbrev EightSubsetsListed := @remark_3_4_10

theorem p076_l13 (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a,b,c} : Set X).ncard = 3 ∧ (𝒫 ({a,b,c} : Set X)).ncard = 2^3 ∧ (2 : ℕ)^3 = 8 := by
  rw [Set.ncard_powerset _ (by simp)]
  simp [Set.ncard_insert_of_notMem, hab, hac, hbc]

abbrev CountSubsetsOfTriple := @p076_l13

theorem axiom_3_11 (A : Set (Set X)) : ∃ B : Set X, ∀ x, x ∈ B ↔ ∃ S ∈ A, x ∈ S :=
  ⟨⋃₀ A, fun _ => Set.mem_sUnion⟩

abbrev UnionOfCollection := @axiom_3_11

theorem exercise_3_4_8 (A B : Set X) : ∃ U : Set X, ∀ x, x ∈ U ↔ x ∈ A ∨ x ∈ B := by
  obtain ⟨P, hp⟩ := (axiom_3_3 A B).2
  obtain ⟨U, hu⟩ := axiom_3_11 P
  refine ⟨U, fun x => (hu x).trans ?_⟩
  constructor
  · rintro ⟨S, h, hx⟩
    rcases (hp S).mp h with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · exact fun h => h.elim (fun m => ⟨A, (hp A).mpr (.inl rfl), m⟩)
      (fun m => ⟨B, (hp B).mpr (.inr rfl), m⟩)

abbrev BinaryUnionFromPair := @exercise_3_4_8

theorem example_3_4_11 : ⋃₀ ({{2,3},{3,4},{4,5}} : Set (Set ℕ)) = {2,3,4,5} := by
  ext x
  simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

abbrev FlattenOverlappingPairs := example_3_4_11

theorem p076_l30 (A : I → Set X) : (⋃ i, A i) = ⋃₀ Set.range A :=
  (Set.sUnion_range A).symm

abbrev IndexedUnionByReplacement := @p076_l30

theorem p076_l40 :
    (⋃ i ∈ ({1,2,3} : Set ℕ), ({i+1,i+2} : Set ℕ)) = {2,3,4,5} := by
  rw [Set.biUnion_insert,Set.biUnion_insert,Set.biUnion_singleton]
  ext x
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  omega

abbrev IndexedAdjacentPairs := p076_l40

theorem p077_l06 (A : I → Set X) (y : X) : y ∈ ⋃ i, A i ↔ ∃ i, y ∈ A i :=
  Set.mem_iUnion

abbrev IndexedUnionMembership := @p077_l06

theorem p077_l14 [IsEmpty I] (A : I → Set X) : (⋃ i, A i) = ∅ := by ext; simp

abbrev UnionWithoutLabels := @p077_l14

def p077_l17 (A : I → Set X) (b : I) := {x ∈ A b | ∀ i, x ∈ A i}

abbrev BasedIntersection := @p077_l17

theorem exercise_3_4_9_membership (A : I → Set X) (b : I) (x : X) :
    x ∈ p077_l17 A b ↔ ∀ i, x ∈ A i := ⟨And.right, fun k => ⟨k b, k⟩⟩

abbrev BasedIntersectionMembership := @exercise_3_4_9_membership

theorem p077_l29 (A : I → Set X) (b : I) :
    p077_l17 A b = ⋂ i, A i := Set.ext fun x =>
  (exercise_3_4_9_membership A b x).trans Set.mem_iInter.symm

abbrev BasedIntersectionEqualsMathlib := @p077_l29

theorem exercise_3_4_9 (A : I → Set X) (b c : I) : p077_l17 A b = p077_l17 A c :=
  (p077_l29 A b).trans (p077_l29 A c).symm

abbrev IndependentOfBase := @exercise_3_4_9

abbrev exercise_3_4_7_partial (X Y : Type*) := Σ A : Set X, Σ B : Set Y, (A → B)

abbrev PartialMapWithTarget := exercise_3_4_7_partial

theorem exercise_3_4_7 (X Y : Type*) :
    ∃ P : Set (exercise_3_4_7_partial X Y), ∀ p, p ∈ P := by
  obtain ⟨DX, dx⟩ := lemma_3_4_9 (Set.univ : Set X)
  obtain ⟨DY, dy⟩ := lemma_3_4_9 (Set.univ : Set Y)
  let F (A : Set X) (B : Set Y) : Set (exercise_3_4_7_partial X Y) :=
    (fun f : A → B => (⟨A, B, f⟩ : exercise_3_4_7_partial X Y)) '' Set.univ
  refine ⟨⋃ A ∈ DX, ⋃ B ∈ DY, F A B, ?_⟩
  rintro ⟨A, B, f⟩
  exact Set.mem_biUnion ((dx A).mpr (Set.subset_univ A))
    (Set.mem_biUnion ((dy B).mpr (Set.subset_univ B)) ⟨f, trivial, rfl⟩)

abbrev UnionOfTaggedMapSpaces := exercise_3_4_7

theorem exercise_3_4_10_union (S T : Set I) (A : I → Set X) :
    (⋃ i ∈ S, A i) ∪ (⋃ i ∈ T, A i) = ⋃ i ∈ S ∪ T, A i :=
  (Set.biUnion_union S T A).symm

abbrev MergeUnionIndices := @exercise_3_4_10_union

theorem exercise_3_4_10_inter (S T : Set I) (_hs : S.Nonempty) (_ht : T.Nonempty)
    (A : I → Set X) :
    (⋂ i ∈ S, A i) ∩ (⋂ i ∈ T, A i) = ⋂ i ∈ S ∪ T, A i :=
  (Set.biInter_union S T A).symm

abbrev MergeIntersectionIndices := @exercise_3_4_10_inter

theorem exercise_3_4_11 [Nonempty I] (S : Set X) (A : I → Set X) (_h : ∀ i, A i ⊆ S) :
    S \ (⋃ i, A i) = (⋂ i, S \ A i) ∧ S \ (⋂ i, A i) = (⋃ i, S \ A i) :=
  ⟨Set.sdiff_iUnion S A, Set.sdiff_iInter S A⟩

abbrev ArbitraryDeMorgan := @exercise_3_4_11

end Tao.Analysis1.Chapter03
