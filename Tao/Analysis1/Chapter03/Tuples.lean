import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Tao.Analysis1.Chapter03.Products
import Tao.Analysis1.Chapter03.Families

/-! §3.5. Tuple positions i in Fin n stand for the labels i+1. -/

namespace Tao.Analysis1.Chapter03

variable {X Y : Type*} {n : ℕ}

abbrev definition_3_5_7 (n : ℕ) (X : Type*) := Fin n → X

abbrev OrderedTuple := definition_3_5_7

theorem definition_3_5_7_eq (u v : Fin n → X) : u = v ↔ ∀ i, u i = v i :=
  ⟨congrFun, funext⟩

abbrev TupleEquality := @definition_3_5_7_eq

def definition_3_5_7_product {I : Type*} (A : I → Set X) : Set (I → X) :=
  {x | ∀ i, x i ∈ A i}

abbrev TupleProduct := @definition_3_5_7_product

theorem remark_3_5_8 {I : Type*} (A : I → Set X) :
    definition_3_5_7_product A =
      (fun f : I → ↥(⋃ i, A i) => fun i => (f i).val) ''
        {f | ∀ i, (f i).val ∈ A i} ∧
    definition_3_5_7_product A = Set.pi Set.univ A := by
  constructor
  · ext x
    constructor
    · intro hx
      exact ⟨fun i => ⟨x i, Set.mem_iUnion.mpr ⟨i,hx i⟩⟩, hx, rfl⟩
    · rintro ⟨f,hf,rfl⟩; exact hf
  · ext x; simp [definition_3_5_7_product, Set.pi]

abbrev ProductBySeparation := @remark_3_5_8

def example_3_5_9_flat (X : Type*) : (X × X × X) ≃ (Fin 3 → X) where
  toFun p := Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 Fin.elim0))
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

abbrev FlattenTriple := example_3_5_9_flat

theorem example_3_5_9 (a b c d e f : X) (Z : Type*) (encode : X → X → X → Z) :
    (fun p : X × X × X => encode p.1 p.2.1 p.2.2) ''
        (({a,b} : Set X) ×ˢ (({c,d} : Set X) ×ˢ ({e,f} : Set X))) =
      {encode a c e, encode a c f, encode a d e, encode a d f,
       encode b c e, encode b c f, encode b d e, encode b d f} := by
  ext z
  simp only [Set.mem_image, Prod.exists, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,y,w,⟨(rfl|rfl),(rfl|rfl),(rfl|rfl)⟩,rfl⟩ <;> simp
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first
      | exact ⟨a,c,e, by simp⟩
      | exact ⟨a,c,f, by simp⟩
      | exact ⟨a,d,e, by simp⟩
      | exact ⟨a,d,f, by simp⟩
      | exact ⟨b,c,e, by simp⟩
      | exact ⟨b,c,f, by simp⟩
      | exact ⟨b,d,e, by simp⟩
      | exact ⟨b,d,f, by simp⟩

abbrev EightTriplesInAnyEncoding := @example_3_5_9

theorem example_3_5_9_views (f : (Fin 3 → X) → Y) :
    ∃ (l : ((X × X) × X) ≃ (Fin 3 → X)) (r : (X × X × X) ≃ (Fin 3 → X))
      (g : X → X → X → Y), ∀ x y z, f (l ((x,y),z)) = g x y z ∧
        f (r (x,y,z)) = g x y z ∧ (Function.curry (f ∘ r)) x (y,z) = g x y z :=
  ⟨(Equiv.prodAssoc X X X).trans (example_3_5_9_flat X), example_3_5_9_flat X,
   fun x y z => f (example_3_5_9_flat X (x,y,z)), fun _ _ _ => ⟨rfl,rfl,rfl⟩⟩

abbrev TripleArgumentViews := @example_3_5_9_views

theorem p081_l19 (F : Fin 3 → Type*) :
    Nonempty (((F 0 × F 1) × F 2) ≃ (F 0 × F 1 × F 2)) ∧
    Nonempty (((F 0 × F 1) × F 2) ≃ ((i : Fin 3) → F i)) := by
  refine ⟨⟨Equiv.prodAssoc _ _ _⟩,?_⟩
  exact ⟨⟨fun p => Fin.cons (α := F) p.1.1
    (Fin.cons (α := fun i : Fin 2 => F i.succ) p.1.2
      (Fin.cons (α := fun i : Fin 1 => F i.succ.succ) p.2 (fun i => Fin.elim0 i))),
    fun u => ((u 0,u 1),u 2),fun _ => rfl,fun u => by funext i; fin_cases i <;> rfl⟩⟩

abbrev RegroupTypedTriples := p081_l19

theorem p081_l19_tags (A : Set (Fin 3 → X)) (B : Set ((X × X) × X))
    (C : Set (X × X × X)) (h : A.Nonempty) (k : B.Nonempty) :
    let T := (Fin 3 → X) ⊕ (((X × X) × X) ⊕ (X × X × X))
    let flat : Set T := Sum.inl '' A
    let left : Set T := (fun p => Sum.inr (.inl p)) '' B
    let right : Set T := (fun p => Sum.inr (.inr p)) '' C
    flat ≠ left ∧ flat ≠ right ∧ left ≠ right := by
  intro T flat left right
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  have p : Sum.inl a ∈ flat := ⟨a,ha,rfl⟩
  have q : Sum.inr (.inl b) ∈ left := ⟨b,hb,rfl⟩
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rw [e] at p; simp [left] at p
  · rw [e] at p; simp [right] at p
  · rw [e] at q; simp [right] at q

abbrev TripleShapesAreDistinct := @p081_l19_tags

abbrev remark_3_5_10_finite (n : ℕ) (X : Type*) := definition_3_5_7 n X

abbrev FiniteSequence := remark_3_5_10_finite

abbrev remark_3_5_10 (X : Type*) := ℕ → X

abbrev InfiniteSequence := remark_3_5_10

def example_3_5_11_one (X : Type*) : (Fin 1 → X) ≃ X where
  toFun x := x 0
  invFun x := fun _ => x
  left_inv f := funext fun i => congrArg f (Subsingleton.elim _ _)
  right_inv _ := rfl

abbrev EvaluateOneTuple := example_3_5_11_one

theorem example_3_5_11 (A : Fin 1 → Set X) :
    example_3_5_11_one X '' definition_3_5_7_product A = A 0 := by
  ext x
  constructor
  · rintro ⟨f,h,rfl⟩; exact h 0
  · intro hx
    exact ⟨fun _ => x, fun i => by rw [Subsingleton.elim i 0]; exact hx, rfl⟩

abbrev OneFactorProduct := @example_3_5_11

theorem example_3_5_11_empty (A : Fin 0 → Set X) :
    definition_3_5_7_product A = {Fin.elim0} :=
  Set.ext fun x => ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩

abbrev EmptyProductSingleton := @example_3_5_11_empty

theorem p082_l04 (X : Type*) :
    Nonempty ((Fin 2 → X) ≃ X × X) ∧ Nonempty ((Fin 1 → X) ≃ X) ∧
    ∃! _x : Fin 0 → X, True :=
  ⟨⟨finTwoArrowEquiv X⟩, ⟨example_3_5_11_one X⟩,
    ⟨Fin.elim0, trivial, fun _ _ => funext fun i => Fin.elim0 i⟩⟩

abbrev CartesianPowersTwoOneZero := p082_l04

theorem lemma_3_5_12 (A : Fin n → Set X) (h : ∀ i, (A i).Nonempty) :
    (definition_3_5_7_product A).Nonempty := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (fun i => A i.castSucc) (fun i => h i.castSucc)
    obtain ⟨x,hx⟩ := h (Fin.last n)
    refine ⟨Fin.snoc f x, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact hx
    · rw [Fin.snoc_castSucc]; exact hf j

abbrev FiniteChoiceByAppending := @lemma_3_5_12

theorem remark_3_5_13 {I : Type*} (A : I → Set X) (h : ∀ i, (A i).Nonempty) :
    (definition_3_5_7_product A).Nonempty :=
  remark_3_1_7 A (fun i => (h i).ne_empty)

abbrev UnrestrictedProductUsingChoice := @remark_3_5_13

abbrev exercise_3_5_2_tuple (n : ℕ) (X : Type*) :=
  Σ R : Set X, {u : Fin n → R // Function.Surjective u}

abbrev TupleWithExactRange := exercise_3_5_2_tuple

theorem exercise_3_5_2 (p q : exercise_3_5_2_tuple n X) :
    p = q ↔ ∀ i, (p.2.val i).val = (q.2.val i).val := by
  refine ⟨by rintro rfl i; rfl, ?_⟩
  rcases p with ⟨A,u,hu⟩
  rcases q with ⟨B,v,hv⟩
  change (∀ i, (u i).val = (v i).val) → _
  intro k
  have e : A = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := hu ⟨x,hx⟩
      have w := k i
      rw [hi] at w
      exact (show x = (v i).val from w).symm ▸ (v i).property
    · intro hx
      obtain ⟨i,hi⟩ := hv ⟨x,hx⟩
      have w := k i
      rw [hi] at w
      exact (show (u i).val = x from w) ▸ (u i).property
  subst B
  have : u = v := funext fun i => Subtype.ext (k i)
  subst v; rfl

abbrev SurjectiveTupleExtensionality := @exercise_3_5_2

def exercise_3_5_2_equiv (n : ℕ) (X : Type*) : exercise_3_5_2_tuple n X ≃ (Fin n → X) where
  toFun p i := (p.2.val i).val
  invFun u := ⟨Set.range u, fun i => ⟨u i,i,rfl⟩, by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩⟩
  left_inv p := (exercise_3_5_2 _ p).mpr (fun _ => rfl)
  right_inv _ := rfl

abbrev ForgetAndRecoverTupleRange := exercise_3_5_2_equiv

theorem exercise_3_5_2_product (A : Fin n → Set X) :
    ∃ P : Set (exercise_3_5_2_tuple n X), ∀ p, p ∈ P ↔
      ∀ i, (p.2.val i).val ∈ A i := by
  obtain ⟨F,hF⟩ := exercise_3_4_7 (Fin n) X
  let tag : exercise_3_5_2_tuple n X → exercise_3_4_7_partial (Fin n) X :=
    fun p => ⟨Set.univ, p.1, fun i => p.2.val i.val⟩
  obtain ⟨P,hP⟩ := axiom_3_5 (tag ⁻¹' F) (fun p => ∀ i, (p.2.val i).val ∈ A i)
  exact ⟨P, fun p => (hP p).trans (and_iff_right (hF (tag p)))⟩

abbrev SeparateEligibleTuples := @exercise_3_5_2_product

theorem exercise_3_5_3_tuple (u v w : Fin n → X) :
    (∀ i, u i = u i) ∧ ((∀ i, u i = v i) → ∀ i, v i = u i) ∧
    ((∀ i, u i = v i) → (∀ i, v i = w i) → ∀ i, u i = w i) :=
  exercise_3_3_1 u v w

abbrev TupleEqualityLaws := @exercise_3_5_3_tuple

theorem exercise_3_5_8 (A : Fin n → Set X) :
    definition_3_5_7_product A = ∅ ↔ ∃ i, A i = ∅ := by
  constructor
  · intro h
    by_contra hn
    exact (lemma_3_5_12 A (fun i => Set.nonempty_iff_ne_empty.mpr
      (fun e => hn ⟨i,e⟩))).ne_empty h
  · rintro ⟨i,hi⟩
    apply Set.eq_empty_of_forall_notMem
    intro f hf
    have k := hf i
    rw [hi] at k
    exact k

abbrev EmptyProductCriterion := @exercise_3_5_8

end Tao.Analysis1.Chapter03
