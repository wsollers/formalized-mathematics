import Zorich.MathematicalAnalysis1.Chapter01.Sets

/-! §1.2.4. Product geometries use rectangular coordinates, including four coordinates
for the standard product embeddings of the two tori. -/

namespace Zorich.MathematicalAnalysis1.Chapter01

open Set

variable {α β : Type*}

theorem exercise_1_2_1_a (A B C : Set α) : A ⊆ C ∧ B ⊆ C ↔ A ∪ B ⊆ C :=
  union_subset_iff.symm

theorem exercise_1_2_1_b (A B C : Set α) : C ⊆ A ∧ C ⊆ B ↔ C ⊆ A ∩ B :=
  subset_inter_iff.symm

theorem exercise_1_2_1_c (M A : Set α) (a : A ⊆ M) : M \ (M \ A) = A := by
  ext x
  simp only [mem_sdiff]
  have : x ∈ A → x ∈ M := fun h => a h
  tauto

theorem exercise_1_2_1_d (M A B : Set α) (a : A ⊆ M) (b : B ⊆ M) :
    A ⊆ M \ B ↔ B ⊆ M \ A :=
  ⟨fun h _ y => ⟨b y, fun x => (h x).2 y⟩, fun h _ x => ⟨a x, fun y => (h y).2 x⟩⟩

theorem exercise_1_2_1_e (M A B : Set α) (a : A ⊆ M) :
    A ⊆ B ↔ M \ B ⊆ M \ A :=
  ⟨fun h _ y => ⟨y.1, fun x => y.2 (h x)⟩,
    fun h _ x => Classical.byContradiction fun n => (h ⟨a x, n⟩).2 x⟩

theorem exercise_1_2_2_a (A B C : Set α) : A ∪ (B ∪ C) = (A ∪ B) ∪ C :=
  (union_assoc ..).symm

theorem exercise_1_2_2_b (A B C : Set α) : A ∩ (B ∩ C) = (A ∩ B) ∩ C :=
  (inter_assoc ..).symm

theorem exercise_1_2_2_c (A B C : Set α) : A ∩ (B ∪ C) = A ∩ B ∪ A ∩ C :=
  inter_union_distrib_left ..

theorem exercise_1_2_2_d (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  union_inter_distrib_left ..

theorem exercise_1_2_3_a (M A B : Set α) : M \ (A ∪ B) = (M \ A) ∩ (M \ B) :=
  equation_1_1 M A B

theorem exercise_1_2_3_b (M A B : Set α) : M \ (A ∩ B) = (M \ A) ∪ (M \ B) :=
  equation_1_2 M A B

theorem exercise_1_2_4_a (a b c d : ℝ) :
    Icc a b ×ˢ Icc c d = {p | a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 ≤ d} := by
  ext p
  change ((_ ∧ _) ∧ (_ ∧ _)) ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 ≤ d
  tauto

theorem exercise_1_2_4_b : (univ : Set ℝ) ×ˢ (univ : Set ℝ) = univ := by simp

private def rim : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 = 1}
private def disk : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 ≤ 1}

theorem exercise_1_2_4_c (z x y : ℝ) :
    (z,x,y) ∈ (univ : Set ℝ) ×ˢ rim ↔ x^2 + y^2 = 1 := by simp [rim]

theorem exercise_1_2_4_d (z x y : ℝ) :
    (z,x,y) ∈ (univ : Set ℝ) ×ˢ disk ↔ x^2 + y^2 ≤ 1 := by simp [disk]

theorem exercise_1_2_4_e (x y u v : ℝ) :
    ((x,y),(u,v)) ∈ rim ×ˢ rim ↔ x^2+y^2 = 1 ∧ u^2+v^2 = 1 := Iff.rfl

theorem exercise_1_2_4_f (x y u v : ℝ) :
    ((x,y),(u,v)) ∈ rim ×ˢ disk ↔ x^2+y^2 = 1 ∧ u^2+v^2 ≤ 1 := Iff.rfl

theorem p032_l33 (X : Set α) :
    (X ×ˢ X) ∩ diagonal α = (fun x => (x,x)) '' X := by
  ext ⟨x,y⟩
  simp only [mem_inter_iff, mem_prod, mem_diagonal_iff, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx,_⟩,rfl⟩; exact ⟨x,hx,rfl,rfl⟩
  · rintro ⟨z,hz,rfl,rfl⟩; exact ⟨⟨hz,hz⟩,rfl⟩

theorem exercise_1_2_5_a (a b : ℝ) :
    (Icc a b ×ˢ Icc a b) ∩ diagonal ℝ = (fun t => (t,t)) '' Icc a b := p032_l33 _

theorem exercise_1_2_5_b : diagonal ℝ = range (fun t : ℝ => (t,t)) := by
  simpa using p032_l33 (univ : Set ℝ)

theorem exercise_1_2_5_e :
    (rim ×ˢ rim) ∩ diagonal (ℝ × ℝ) = (fun t => (t,t)) '' rim := p032_l33 _

theorem exercise_1_2_6_a (X : Set α) (Y : Set β) : X ×ˢ Y = ∅ ↔ X = ∅ ∨ Y = ∅ :=
  prod_eq_empty_iff

theorem exercise_1_2_6_b_obstruction :
    (({0} : Set ℕ) ×ˢ ({0} : Set ℕ)).Nonempty ∧
    (∅ : Set ℕ) ×ˢ ({1} : Set ℕ) ⊆ ({0} : Set ℕ) ×ˢ ({0} : Set ℕ) ∧
    ¬ ({1} : Set ℕ) ⊆ {0} := by
  exact ⟨⟨(0,0), by simp⟩, by simp, by simp⟩

theorem exercise_1_2_6_b_corrected (A X : Set α) (B Y : Set β) :
    (A ×ˢ B ⊆ X ×ˢ Y ↔ (A ⊆ X ∧ B ⊆ Y) ∨ A = ∅ ∨ B = ∅) ∧
    ((A ×ˢ B).Nonempty → (A ×ˢ B ⊆ X ×ˢ Y ↔ A ⊆ X ∧ B ⊆ Y)) :=
  ⟨prod_subset_prod_iff, fun h => prod_subset_prod_iff' h⟩

theorem exercise_1_2_6_c (X Z : Set α) (Y : Set β) :
    X ×ˢ Y ∪ Z ×ˢ Y = (X ∪ Z) ×ˢ Y := by rw [union_prod]

theorem exercise_1_2_6_d (X X' : Set α) (Y Y' : Set β) :
    X ×ˢ Y ∩ X' ×ˢ Y' = (X ∩ X') ×ˢ (Y ∩ Y') := by rw [prod_inter_prod]

theorem exercise_1_2_7 (M A B : Set α) (x : α) (h : x ∈ M) :
    (x ∈ M \ A ↔ x ∉ A) ∧ (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) ∧
    (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧
    (x ∈ M \ (A ∩ B) ↔ x ∉ A ∨ x ∉ B) ∧
    (x ∈ M \ (A ∪ B) ↔ x ∉ A ∧ x ∉ B) := by
  classical
  simp only [mem_sdiff, mem_inter_iff, mem_union, h, true_and]
  tauto

abbrev CommonUpperSet := @exercise_1_2_1_a
abbrev CommonLowerSet := @exercise_1_2_1_b
abbrev RelativeInvolution := @exercise_1_2_1_c
abbrev SymmetricExclusion := @exercise_1_2_1_d
abbrev ComplementReversesInclusion := @exercise_1_2_1_e
abbrev AssociateUnions := @exercise_1_2_2_a
abbrev AssociateIntersections := @exercise_1_2_2_b
abbrev DistributeIntersection := @exercise_1_2_2_c
abbrev DistributeUnion := @exercise_1_2_2_d
abbrev DualityUnion := @exercise_1_2_3_a
abbrev DualityIntersection := @exercise_1_2_3_b
abbrev ClosedRectangle := @exercise_1_2_4_a
abbrev CoordinatePlane := @exercise_1_2_4_b
abbrev CylindricalSurface := @exercise_1_2_4_c
abbrev SolidCylinder := @exercise_1_2_4_d
abbrev ProductTorus := @exercise_1_2_4_e
abbrev FilledTorus := @exercise_1_2_4_f
abbrev SquareDiagonal := @p032_l33
abbrev SegmentDiagonal := @exercise_1_2_5_a
abbrev LineDiagonal := @exercise_1_2_5_b
abbrev TorusDiagonal := @exercise_1_2_5_e
abbrev EmptyProductCriterion := @exercise_1_2_6_a
abbrev WrongProductSide := @exercise_1_2_6_b_obstruction
abbrev ProductSubsetCriterion := @exercise_1_2_6_b_corrected
abbrev ProductOfUnion := @exercise_1_2_6_c
abbrev ProductOfIntersection := @exercise_1_2_6_d
abbrev SetLogicDictionary := @exercise_1_2_7

end Zorich.MathematicalAnalysis1.Chapter01
