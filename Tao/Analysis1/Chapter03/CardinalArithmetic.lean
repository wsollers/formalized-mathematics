import Mathlib.Data.Set.Card.Arithmetic
import Tao.Analysis1.Chapter02.Powers
import Tao.Analysis1.Chapter03.Counting

/-! §3.6. Finite counting laws and explicit arithmetic equivalences. -/

namespace Tao.Analysis1.Chapter03

open Function
variable {X Y : Type*} {A B : Set X}

theorem proposition_3_6_14_a (h : A.Finite) {x : X} (k : x ∉ A) :
    (A ∪ {x}).Finite ∧ (A ∪ {x}).ncard = A.ncard + 1 := by
  rw [Set.union_comm, Set.singleton_union]
  exact ⟨h.insert _, Set.ncard_insert_of_notMem k h⟩

abbrev CountOneNewObject := @proposition_3_6_14_a

theorem proposition_3_6_14_b (h : A.Finite) (k : B.Finite) :
    (A ∪ B).Finite ∧ (A ∪ B).ncard ≤ A.ncard + B.ncard ∧
    (Disjoint A B → (A ∪ B).ncard = A.ncard + B.ncard) :=
  ⟨h.union k, Set.ncard_union_le _ _,fun d => Set.ncard_union_eq d h k⟩

abbrev CountFiniteUnion := @proposition_3_6_14_b

theorem proposition_3_6_14_c (h : A.Finite) (k : B ⊆ A) :
    B.Finite ∧ B.ncard ≤ A.ncard ∧ (B ≠ A → B.ncard < A.ncard) :=
  ⟨h.subset k,Set.ncard_le_ncard k h,
    fun ne => Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨k,ne⟩) h⟩

abbrev CountFiniteSubset := @proposition_3_6_14_c

theorem proposition_3_6_14_d [Finite X] (f : X → Y) :
    (Set.range f).Finite ∧ (Set.range f).ncard ≤ Nat.card X ∧
    (Injective f → (Set.range f).ncard = Nat.card X) := by
  refine ⟨Set.finite_range f,?_,fun h => Set.ncard_range_of_injective h⟩
  rw [← Set.image_univ, ← Set.ncard_univ X]
  exact Set.ncard_image_le Set.finite_univ

abbrev CountFiniteImage := @proposition_3_6_14_d

theorem proposition_3_6_14_e (X Y : Type*) [Finite X] [Finite Y] :
    Finite (X × Y) ∧ Nat.card (X × Y) = Nat.card X * Nat.card Y :=
  ⟨inferInstance, Nat.card_prod _ _⟩

abbrev CountFiniteProduct := proposition_3_6_14_e

theorem proposition_3_6_14_f (X Y : Type*) [Finite X] [Finite Y] :
    Finite (X → Y) ∧ Nat.card (X → Y) = Nat.card Y ^ Nat.card X :=
  ⟨inferInstance, Nat.card_fun⟩

abbrev CountFiniteMaps := proposition_3_6_14_f

theorem exercise_3_6_4 (h : A.Finite) (k : B.Finite) {x : X} (hx : x ∉ A)
    (f : A → Y) :
    ((A ∪ {x}).Finite ∧ (A ∪ {x}).ncard = A.ncard + 1) ∧
    ((A ∪ B).Finite ∧ (A ∪ B).ncard ≤ A.ncard + B.ncard ∧
      (Disjoint A B → (A ∪ B).ncard = A.ncard + B.ncard)) ∧
    (∀ C ⊆ A, C.Finite ∧ C.ncard ≤ A.ncard ∧ (C ≠ A → C.ncard < A.ncard)) ∧
    ((Set.range f).Finite ∧ (Set.range f).ncard ≤ A.ncard ∧
      (Injective f → (Set.range f).ncard = A.ncard)) ∧
    (Finite (A × B) ∧ Nat.card (A × B) = A.ncard * B.ncard) ∧
    (Finite (A → B) ∧ Nat.card (A → B) = B.ncard ^ A.ncard) := by
  letI : Finite A := h
  letI : Finite B := k
  exact ⟨proposition_3_6_14_a h hx, proposition_3_6_14_b h k,
    fun _ s => proposition_3_6_14_c h s, proposition_3_6_14_d f,
    proposition_3_6_14_e A B, proposition_3_6_14_f A B⟩

abbrev SixCountingLaws := @exercise_3_6_4

theorem remark_3_6_15 (a b : ℕ) :
    Nat.card (Fin a ⊕ Fin b) = Chapter02.AddByCounting a b ∧
    Nat.card (Fin a × Fin b) = Chapter02.MultiplyByAdding a b ∧
    Nat.card (Fin b → Fin a) = Chapter02.PowerByMultiplying a b := by
  simp [Nat.card_sum,Nat.card_prod,Nat.card_fun,Nat.card_fin,
    Chapter02.definition_2_2_1_eq, Chapter02.definition_2_3_1_eq, Chapter02.definition_2_3_11_eq]

abbrev CardinalAndRecursiveArithmetic := remark_3_6_15

def exercise_3_6_5 (X Y : Type*) : (X × Y) ≃ (Y × X) :=
  ⟨fun p => (p.2,p.1), fun p => (p.2,p.1), fun _ => rfl, fun _ => rfl⟩

abbrev ExchangeCoordinates := exercise_3_6_5

theorem exercise_3_6_5_arithmetic (a b : ℕ) :
    Chapter02.MultiplyByAdding a b = Chapter02.MultiplyByAdding b a := by
  have e := Nat.card_congr (exercise_3_6_5 (Fin a) (Fin b))
  rw [(proposition_3_6_14_e (Fin a) (Fin b)).2,
    (proposition_3_6_14_e (Fin b) (Fin a)).2] at e
  simpa only [Chapter02.definition_2_3_1_eq,Nat.card_fin] using e

abbrev MultiplicationCommutesBySwap := exercise_3_6_5_arithmetic

def exercise_3_6_6 (A B C : Type*) : (C → B → A) ≃ (B × C → A) where
  toFun f p := f p.2 p.1
  invFun g c b := g (b,c)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev ExponentialBijection := exercise_3_6_6

theorem exercise_3_6_6_power (a b c : ℕ) : (a^b)^c = a^(b*c) := by
  have e := Nat.card_congr (exercise_3_6_6 (Fin a) (Fin b) (Fin c))
  simpa only [Nat.card_fun, Nat.card_prod, Nat.card_fin] using e

abbrev PowerOfPowerByPairing := exercise_3_6_6_power

def exercise_3_6_6_split (A B C : Type*) : ((B → A) × (C → A)) ≃ (B ⊕ C → A) where
  toFun p := Sum.elim p.1 p.2
  invFun g := (fun b => g (.inl b),fun c => g (.inr c))
  left_inv _ := rfl
  right_inv g := by funext i; cases i <;> rfl

abbrev SplitBySummand := exercise_3_6_6_split

theorem exercise_3_6_6_sum (a b c : ℕ) : a^b * a^c = a^(b+c) := by
  have e := Nat.card_congr (exercise_3_6_6_split (Fin a) (Fin b) (Fin c))
  simpa only [Nat.card_fun, Nat.card_prod, Nat.card_sum, Nat.card_fin] using e

abbrev AddExponentsByGluing := exercise_3_6_6_sum

def exercise_3_6_7_le (X Y : Type*) := ∃ f : X → Y, Injective f

abbrev SizeAtMost := exercise_3_6_7_le

theorem exercise_3_6_7 (X Y : Type*) [Finite X] [Finite Y] :
    exercise_3_6_7_le X Y ↔ Nat.card X ≤ Nat.card Y := by
  constructor
  · rintro ⟨f,h⟩
    exact Nat.card_le_card_of_injective f h
  · intro h
    let i : Fin (Nat.card X) → Fin (Nat.card Y) := fun x => ⟨x.val,x.isLt.trans_le h⟩
    have k : Injective i := fun _ _ e => by
      have eq := congrArg Fin.val e
      exact Fin.ext eq
    exact ⟨_,(Finite.equivFin Y).symm.injective.comp (k.comp (Finite.equivFin X).injective)⟩

abbrev FiniteComparison := exercise_3_6_7

theorem exercise_3_6_8_counterexample :
    exercise_3_6_7_le Empty Unit ∧ ¬∃ g : Unit → Empty, Surjective g :=
  ⟨⟨Empty.elim,fun x => nomatch x⟩,by rintro ⟨g,_⟩; exact nomatch g ()⟩

abbrev EmptySourceObstruction := exercise_3_6_8_counterexample

theorem exercise_3_6_8_corrected (h : exercise_3_6_7_le X Y) :
    (∃ g : Y → X, Surjective g) ↔ (Nonempty X ∨ IsEmpty Y) := by
  constructor
  · rintro ⟨g,_⟩
    by_cases k : Nonempty X
    · exact .inl k
    · exact .inr ⟨fun y => k ⟨g y⟩⟩
  · obtain ⟨f,k⟩ := h
    rintro (a | b)
    · letI := a
      exact ⟨invFun f,invFun_surjective k⟩
    · exact ⟨fun y => (b.false y).elim, fun x => (b.false (f x)).elim⟩

abbrev ExactReverseSurjectionCondition := @exercise_3_6_8_corrected

theorem exercise_3_6_8_converse (g : Y → X) (h : Surjective g) : exercise_3_6_7_le X Y :=
  ⟨surjInv h,injective_surjInv h⟩

abbrev ReverseSurjectionUsingChoice := @exercise_3_6_8_converse

theorem exercise_3_6_9 (h : A.Finite) (k : B.Finite) :
    (A ∪ B).Finite ∧ (A ∩ B).Finite ∧
    A.ncard + B.ncard = (A ∪ B).ncard + (A ∩ B).ncard :=
  ⟨h.union k,h.subset Set.inter_subset_left,(Set.ncard_union_add_ncard_inter A B h k).symm⟩

abbrev CountOverlapOnceMore := @exercise_3_6_9

theorem exercise_3_6_10 {n : ℕ} (A : Fin n → Set X) (h : ∀ i, (A i).Finite)
    (k : n < (⋃ i, A i).ncard) : ∃ i, 2 ≤ (A i).ncard := by
  by_contra hn
  have small (i : Fin n) : (A i).ncard ≤ 1 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun e => hn ⟨i,e⟩)
  have bound := (Set.ncard_iUnion_le_of_fintype A).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => small i))
  exact not_le_of_gt k (by simpa using bound)

abbrev PigeonholeByUnionBound := @exercise_3_6_10

theorem exercise_3_6_10_labels {n : ℕ} (A : ↥(Set.Icc 1 n) → Set X)
    (h : ∀ i, (A i).Finite) (k : n < (⋃ i, A i).ncard) :
    (⋃ i, A i).Finite ∧ ∃ i, 2 ≤ (A i).ncard := by
  let e := remark_3_6_6 n
  have u : (⋃ i, A (e i)) = ⋃ j, A j := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩,fun ⟨j,hj⟩ => ⟨e.symm j,by simpa using hj⟩⟩
  rw [← u] at k
  obtain ⟨i,hi⟩ := exercise_3_6_10 (fun i => A (e i)) (fun i => h _) k
  exact ⟨u ▸ Set.finite_iUnion (fun i => h (e i)),e i,hi⟩

abbrev PigeonholeWithOriginalLabels := @exercise_3_6_10_labels

end Tao.Analysis1.Chapter03
