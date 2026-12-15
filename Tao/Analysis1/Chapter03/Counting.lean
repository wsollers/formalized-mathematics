import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Finite.Lattice
import Tao.Analysis1.Chapter03.Tuples

/-! §3.6. Bijections first, numbers second. A count of n uses labels 1,...,n. -/

namespace Tao.Analysis1.Chapter03

open Function
variable {X Y Z : Type*} {m n : ℕ}

def definition_3_6_1 (X Y : Type*) := ∃ f : X → Y, Bijective f

abbrev Equinumerous := definition_3_6_1

theorem definition_3_6_1_iff (X Y : Type*) :
    definition_3_6_1 X Y ↔ Nonempty (X ≃ Y) :=
  ⟨by rintro ⟨f,h⟩; exact ⟨Equiv.ofBijective f h⟩,
   by rintro ⟨e⟩; exact ⟨e,e.bijective⟩⟩

abbrev EquinumerosityViaEquivalences := definition_3_6_1_iff

theorem exercise_3_6_1 (X Y Z : Type*) :
    definition_3_6_1 X X ∧ (definition_3_6_1 X Y → definition_3_6_1 Y X) ∧
    (definition_3_6_1 X Y → definition_3_6_1 Y Z → definition_3_6_1 X Z) := by
  simp only [definition_3_6_1_iff]
  exact ⟨⟨Equiv.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

abbrev MatchByIdentityInverseAndComposition := exercise_3_6_1

universe u

theorem proposition_3_6_4 : Equivalence (fun X Y : Type u => definition_3_6_1 X Y) :=
  ⟨fun X => (exercise_3_6_1 X X X).1, fun {X Y} => (exercise_3_6_1 X Y X).2.1,
    fun {X Y Z} => (exercise_3_6_1 X Y Z).2.2⟩

abbrev EquinumerosityIsEquivalence := proposition_3_6_4

theorem p085_l18 :
    Set.BijOn (fun n : ℕ => n+3) {1,2,3} {4,5,6} ∧
    ¬definition_3_6_1 ↥({1,2,3} : Set ℕ) ↥({8,9} : Set ℕ) ∧
    ¬definition_3_6_1 ↥({4,5,6} : Set ℕ) ↥({8,9} : Set ℕ) := by
  refine ⟨⟨?_,fun _ _ _ _ h => Nat.add_right_cancel h,?_⟩,?_,?_⟩
  · intro x hx; simp at hx ⊢ <;> omega
  · intro y hy
    simp at hy
    exact ⟨y-3,by simp <;> omega, by dsimp only; omega⟩
  · rw [definition_3_6_1_iff]; rintro ⟨e⟩
    have := Set.ncard_congr' e
    simp [Set.ncard_insert_of_notMem] at this <;> omega
  · rw [definition_3_6_1_iff]; rintro ⟨e⟩
    have := Set.ncard_congr' e
    simp [Set.ncard_insert_of_notMem] at this <;> omega

abbrev MatchTwoTriplesButNotAPair := p085_l18

theorem example_3_6_2 :
    definition_3_6_1 ↥({0,1,2} : Set ℕ) ↥({3,4,5} : Set ℕ) := by
  have h : Set.BijOn (fun n : ℕ => n+3) {0,1,2} {3,4,5} := by
    refine ⟨?_, fun _ _ _ _ e => Nat.add_right_cancel e, ?_⟩
    · intro x hx; simp at hx ⊢ <;> omega
    · intro y hy; simp at hy
      exact ⟨y-3,by simp <;> omega, by dsimp only; omega⟩
  exact (definition_3_6_1_iff _ _).mpr ⟨h.equiv⟩

abbrev TranslateZeroBasedTriple := example_3_6_2

theorem remark_3_6_3 :
    let E := Set.range (fun n : ℕ => 2*n)
    E ⊂ Set.univ ∧ Bijective (fun n : ℕ => (⟨2*n,n,rfl⟩ : E)) := by
  intro E
  refine ⟨⟨Set.subset_univ _, fun h => ?_⟩, fun i j k => ?_, ?_⟩
  · obtain ⟨n,hn⟩ := h (Set.mem_univ 1)
    change 2*n = 1 at hn
    omega
  · have : 2*i = 2*j := congrArg Subtype.val k
    omega
  · rintro ⟨_,n,rfl⟩; exact ⟨n,rfl⟩

abbrev DoublingOntoProperSubset := remark_3_6_3

def definition_3_6_5 (X : Type*) (n : ℕ) := definition_3_6_1 X ↥(Set.Icc 1 n)

abbrev HasCardinality := definition_3_6_5

def remark_3_6_6 (n : ℕ) : Fin n ≃ ↥(Set.Icc 1 n) where
  toFun i := ⟨i.val+1,by simp only [Set.mem_Icc]; omega⟩
  invFun j := ⟨j.val-1, by have := j.property; simp only [Set.mem_Icc] at this; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv j := Subtype.ext (by change j.val - 1 + 1 = j.val; have h := j.property.1; omega)

abbrev ShiftCountingLabels := remark_3_6_6

def p086_l27 (n : ℕ) : ↥(Set.Iio n) ≃ ↥(Set.Icc 1 n) :=
  let e : ↥(Set.Iio n) ≃ Fin n :=
    ⟨fun i => ⟨i.val,i.property⟩,fun i => ⟨i.val,i.isLt⟩,fun _ => rfl,fun _ => rfl⟩
  e.trans (remark_3_6_6 n)

abbrev InitialSegmentsDifferByOne := p086_l27

theorem p086_l19 (n : ℕ) :
    definition_3_6_5 ↥(Set.Icc 1 n) n ∧ Set.Icc (1 : ℕ) 0 = ∅ :=
  ⟨⟨id,bijective_id⟩, by ext; simp <;> omega⟩

abbrev LabelsCountThemselves := p086_l19

theorem definition_3_6_5_iff (X : Type*) (n : ℕ) :
    definition_3_6_5 X n ↔ Finite X ∧ Nat.card X = n := by
  unfold definition_3_6_5
  rw [definition_3_6_1_iff]
  constructor
  · rintro ⟨e⟩
    let d := e.trans (remark_3_6_6 n).symm
    exact ⟨Finite.of_equiv _ d.symm, Nat.card_eq_of_equiv_fin d⟩
  · rintro ⟨h,k⟩
    letI := h
    exact ⟨(Finite.equivFinOfCardEq k).trans (remark_3_6_6 n)⟩

abbrev CountIffFiniteAndCard := definition_3_6_5_iff

theorem example_3_6_7 (a b c d : X) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    definition_3_6_5 ↥({a,b,c,d} : Set X) 4 ∧ definition_3_6_5 ↥({a} : Set X) 1 ∧
    Set.Iio (4 : ℕ) = {0,1,2,3} ∧ Set.Icc (1 : ℕ) 4 = {1,2,3,4} := by
  refine ⟨?_,?_,by ext; simp <;> omega,by ext; simp <;> omega⟩ <;>
    rw [definition_3_6_5_iff, Set.finite_coe_iff, Nat.card_coe_set_eq] <;>
    simp [Set.ncard_insert_of_notMem, ab, ac, ad, bc, bd, cd]

abbrev FourDistinctAndSingleton := @example_3_6_7

theorem exercise_3_6_2 (A : Set X) : definition_3_6_5 A 0 ↔ A = ∅ := by
  rw [definition_3_6_5_iff, Set.finite_coe_iff, Nat.card_coe_set_eq]
  exact ⟨fun h => (Set.ncard_eq_zero h.1).mp h.2,
    by rintro rfl; exact ⟨Set.finite_empty,Set.ncard_empty _⟩⟩

abbrev ZeroCountExactlyEmpty := @exercise_3_6_2

theorem p087_l36 (hn : 1 ≤ n) : (n-1).succ = n ∧ ∀ m : ℕ, m.succ = n → m = n-1 :=
  ⟨by omega,fun _ _ => by omega⟩

abbrev CountPredecessor := @p087_l36

def lemma_3_6_9_compress (e : X ≃ ↥(Set.Icc 1 n)) (x : X) :
    {y : X // y ≠ x} ≃ ↥(Set.Icc 1 (n-1)) where
  toFun y :=
    ⟨if (e y.val).val < (e x).val then (e y.val).val else (e y.val).val - 1, by
      have ne : (e y.val).val ≠ (e x).val := fun h => y.property (e.injective (Subtype.ext h))
      have a := (e y.val).property
      have b := (e x).property
      simp only [Set.mem_Icc] at a b ⊢
      split <;> omega⟩
  invFun i := by
    let j : ↥(Set.Icc 1 n) :=
      ⟨if i.val < (e x).val then i.val else i.val + 1, by
        have a := i.property; have b := (e x).property
        simp only [Set.mem_Icc] at a b ⊢; split <;> omega⟩
    refine ⟨e.symm j, fun h => ?_⟩
    have eq := congrArg Subtype.val ((e.apply_symm_apply j).symm.trans (congrArg e h))
    dsimp [j] at eq
    split at eq <;> omega
  left_inv y := by
    have ne : (e y.val).val ≠ (e x).val := fun h => y.property (e.injective (Subtype.ext h))
    apply Subtype.ext
    apply e.injective
    dsimp
    rw [e.apply_symm_apply]
    apply Subtype.ext
    dsimp
    split_ifs <;> omega
  right_inv i := by
    apply Subtype.ext
    dsimp
    simp only [e.apply_symm_apply]
    split_ifs <;> omega

abbrev CloseDeletedLabelGap := @lemma_3_6_9_compress

theorem lemma_3_6_9 (hn : 1 ≤ n) (h : definition_3_6_5 X n) :
    Nonempty X ∧ ∀ x : X, definition_3_6_5 {y : X // y ≠ x} (n-1) := by
  obtain ⟨e⟩ := (definition_3_6_1_iff _ _).mp h
  exact ⟨⟨e.symm ⟨1,le_rfl,hn⟩⟩,fun x =>
    (definition_3_6_1_iff _ _).mpr ⟨lemma_3_6_9_compress e x⟩⟩

abbrev DeleteOneFromPositiveCount := @lemma_3_6_9

private theorem emptyCount {T : Type*} (e : definition_3_6_5 T 0) : ¬ Nonempty T := by
    rintro ⟨t⟩
    obtain ⟨f,_⟩ := e
    have a := (f t).property
    simp only [Set.mem_Icc] at a
    omega

theorem proposition_3_6_8 (h : definition_3_6_5 X n) (k : definition_3_6_5 X m) : n = m := by
  induction n generalizing X m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact (emptyCount h (lemma_3_6_9 (by omega) k).1).elim
  | succ n ih =>
    obtain ⟨⟨x⟩,d⟩ := lemma_3_6_9 (by omega) h
    cases m with
    | zero => exact (emptyCount k ⟨x⟩).elim
    | succ m => exact congrArg Nat.succ (ih (d x) ((lemma_3_6_9 (by omega) k).2 x))

abbrev UniqueCountByDeletion := @proposition_3_6_8

theorem example_3_6_11 :
    definition_3_6_5 ↥({0,1,2} : Set ℕ) 3 ∧ definition_3_6_5 ↥({3,4} : Set ℕ) 2 ∧
      definition_3_6_5 ↥(∅ : Set ℕ) 0 := by
  refine ⟨?_,?_,(exercise_3_6_2 _).mpr rfl⟩ <;>
    rw [definition_3_6_5_iff, Set.finite_coe_iff, Nat.card_coe_set_eq] <;>
    simp [Set.ncard_insert_of_notMem]

abbrev CountsThreeTwoZero := example_3_6_11

theorem p087_l30 : ¬definition_3_6_1 ↥({0,1,2} : Set ℕ) ↥({3,4} : Set ℕ) := by
  rintro ⟨f,h⟩
  obtain ⟨g,k⟩ := example_3_6_11.2.1
  exact (by decide : (3 : ℕ) ≠ 2) (proposition_3_6_8 example_3_6_11.1 ⟨g ∘ f,k.comp h⟩)

abbrev NoMatchingThreeToTwo := p087_l30

theorem definition_3_6_10 (X : Type*) :
    (Finite X ↔ ∃ n, definition_3_6_5 X n) ∧ (Infinite X ↔ ¬∃ n, definition_3_6_5 X n) := by
  have e : Finite X ↔ ∃ n, definition_3_6_5 X n :=
    ⟨fun h => ⟨_,(definition_3_6_5_iff _ _).mpr ⟨h,rfl⟩⟩,
      by rintro ⟨n,h⟩; exact ((definition_3_6_5_iff _ _).mp h).1⟩
  exact ⟨e, not_finite_iff_infinite.symm.trans (not_congr e)⟩

abbrev FiniteAndInfiniteByCounting := definition_3_6_10

theorem exercise_3_6_3 (n : ℕ) (f : ↥(Set.Icc 1 n) → ℕ) :
    ∃ M, ∀ i, f i ≤ M := by
  have bound : ∀ k (g : Fin k → ℕ), ∃ M, ∀ i, g i ≤ M := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0,fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro g
      obtain ⟨M,hM⟩ := ih (fun i => g i.castSucc)
      exact ⟨max M (g (Fin.last k)), fun i =>
        Fin.lastCases (le_max_right _ _) (fun j => (hM j).trans (le_max_left _ _)) i⟩
  obtain ⟨M,hM⟩ := bound n (f ∘ remark_3_6_6 n)
  exact ⟨M,fun i => by simpa using hM ((remark_3_6_6 n).symm i)⟩

abbrev BoundInitialSegmentByInduction := exercise_3_6_3

theorem exercise_3_6_3_subset (A : Set ℕ) (h : A.Finite) : ∃ M, ∀ x ∈ A, x ≤ M := by
  obtain ⟨n, f, hf⟩ := (definition_3_6_10 A).1.mp h
  let e := Equiv.ofBijective f hf
  obtain ⟨M,k⟩ := exercise_3_6_3 n (fun i => (e.symm i).val)
  exact ⟨M,fun x hx => by simpa using k (e ⟨x,hx⟩)⟩

abbrev FiniteNaturalsBounded := exercise_3_6_3_subset

theorem theorem_3_6_12 : Infinite ℕ := by
  apply not_finite_iff_infinite.mp
  intro h
  obtain ⟨M,k⟩ := exercise_3_6_3_subset Set.univ (Set.finite_univ_iff.mpr h)
  exact Nat.not_succ_le_self _ (k _ (Set.mem_univ M.succ))

abbrev NaturalsEscapeEveryFiniteList := theorem_3_6_12

theorem remark_3_6_13 {T : Type*} [LinearOrder T] [Nonempty T] (A : Set T)
    (h : ¬BddAbove A ∨ ¬BddBelow A) : A.Infinite :=
  fun k => h.elim (fun u => u k.bddAbove) (fun l => l k.bddBelow)

abbrev UnboundedImpliesInfinite := @remark_3_6_13

theorem p088_l17 : Infinite ℤ ∧ Infinite ℚ ∧ Infinite ℝ ∧
    (∃ f : ℕ → Set ℕ, Injective f) ∧ ¬ ∃ g : ℕ → Set ℕ, Surjective g :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨fun n => {n}, by
    intro x y h; simpa using h⟩, by rintro ⟨g,h⟩; exact cantor_surjective g h⟩

abbrev InfiniteExamplesAndStrictGrowth := p088_l17

end Tao.Analysis1.Chapter03
