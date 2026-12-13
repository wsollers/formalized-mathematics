import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Inclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Tao.Analysis1.Chapter02.Addition

/-! §3.3. Total functional relations and maps with a specified codomain. -/

noncomputable section
namespace Tao.Analysis1.Chapter03

open Function
variable {X Y Z W : Type*}

def definition_3_3_1 (P : X → Y → Prop) : Prop := ∀ x, ∃! y, P x y

abbrev VerticalLineTest := @definition_3_3_1

def definition_3_3_1_map {P : X → Y → Prop} (h : definition_3_3_1 P) (x : X) : Y :=
  Classical.choose (h x).exists

abbrev MapOfRule := @definition_3_3_1_map

theorem definition_3_3_1_spec {P : X → Y → Prop} (h : definition_3_3_1 P) (x : X) (y : Y) :
    y = definition_3_3_1_map h x ↔ P x y := by
  have k : P x (definition_3_3_1_map h x) := Classical.choose_spec (h x).exists
  exact ⟨by rintro rfl; exact k, fun hy => (h x).unique hy k⟩

abbrev RuleCharacterizesMap := @definition_3_3_1_spec

theorem p067_l23 (P : X → Y → Prop) :
    definition_3_3_1 P ↔ ∃! f : X → Y, ∀ x y, y = f x ↔ P x y := by
  constructor
  · intro h
    refine ⟨_, definition_3_3_1_spec h, fun f hf => funext fun x => ?_⟩
    exact (definition_3_3_1_spec h x _).mpr ((hf x _).mp rfl)
  · rintro ⟨f, hf, _⟩ x
    exact ⟨f x, (hf x _).mp rfl, fun y => (hf x y).mpr⟩

abbrev ImplicitAndExplicitRules := @p067_l23

theorem example_3_3_2 (n : ℕ) :
    definition_3_3_1 (fun x y : ℕ => y = x.succ) ∧
    Nat.succ 4 = 5 ∧ Nat.succ (2*n+3) = 2*n+4 :=
  ⟨fun x => ⟨_, rfl, fun _ h => h⟩, rfl, rfl⟩

abbrev IncrementFunction := example_3_3_2

theorem example_3_3_2_decrement :
    ¬definition_3_3_1 (fun x y : ℕ => y.succ = x) ∧
    definition_3_3_1 (fun (x : {n : ℕ // n ≠ 0}) (y : ℕ) => y.succ = x.val) :=
  ⟨fun h => by obtain ⟨y, hy, _⟩ := h 0; exact Nat.succ_ne_zero y hy,
   fun x => Chapter02.lemma_2_2_10 x.val x.property⟩

abbrev DomainOfDecrement := example_3_3_2_decrement

theorem p067_l04 (n : ℕ) :
    let h := definition_3_3_1_map example_3_3_2_decrement.2
    h ⟨4, by decide⟩ = 3 ∧ h ⟨2*n+3, by omega⟩ = 2*n+2 := by
  constructor <;> symm <;> apply (definition_3_3_1_spec _ _ _).mpr <;> rfl

abbrev DecrementValues := p067_l04

theorem example_3_3_3_negative : ¬ ∃ y : ℝ, y^2 = -1 := by
  rintro ⟨y, h⟩; nlinarith [sq_nonneg y]

abbrev NegativeInputHasNoRoot := example_3_3_3_negative

theorem example_3_3_3_four : (2 : ℝ)^2 = 4 ∧ (-2 : ℝ)^2 = 4 ∧
    (2 : ℝ) ≠ -2 ∧ ¬ ∃! y : ℝ, y^2 = 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun h => ?_⟩
  exact (by norm_num : (2 : ℝ) ≠ -2) (h.unique (by norm_num) (by norm_num))

abbrev FourHasTwoRoots := example_3_3_3_four

theorem example_3_3_3 :
    definition_3_3_1 (fun (x y : Set.Ici (0 : ℝ)) => y.val^2 = x.val) := by
  intro x
  refine ⟨⟨√x.val, Real.sqrt_nonneg _⟩, Real.sq_sqrt x.property, fun y h => Subtype.ext ?_⟩
  exact ((Real.sqrt_eq_iff_eq_sq x.property y.property).mpr h.symm).symm

abbrev UniqueNonnegativeRoot := example_3_3_3

theorem p067_l40 (f : X → Y) {x x' : X} (h : x = x') : f x = f x' := congrArg f h

abbrev FunctionSubstitution := @p067_l40

theorem example_3_3_4 : definition_3_3_1 (fun _ y : ℕ => y = 7) ∧
    ¬ Injective (fun _ : ℕ => (7 : ℕ)) :=
  ⟨fun _ => ⟨7, rfl, fun _ h => h⟩, fun h => (by decide : (0 : ℕ) ≠ 1) (h rfl)⟩

abbrev ConstantSeven := example_3_3_4

theorem remark_3_3_5 (a : ℕ → ℕ) :
    (2 : ℕ) + (3 * 4) = 14 ∧ ((2 : ℕ) + 3) * 4 = 20 ∧ (fun n => a n) = a :=
  ⟨rfl, rfl, rfl⟩

abbrev GroupingAndSequenceApplication := remark_3_3_5

theorem definition_3_3_7 (f g : X → Y) : f = g ↔ ∀ x, f x = g x :=
  ⟨congrFun, funext⟩

abbrev FunctionEquality := @definition_3_3_7

theorem remark_3_3_6 (f g : X → Y) :
    Set.range (fun x => (x, f x)) = Set.range (fun x => (x, g x)) ↔ f = g := by
  refine ⟨fun h => funext fun x => ?_, by rintro rfl; rfl⟩
  have hx : (x, f x) ∈ Set.range (fun t => (t, g t)) := by rw [← h]; exact ⟨x, rfl⟩
  obtain ⟨t, ht⟩ := hx
  obtain ⟨rfl, he⟩ := Prod.mk.inj ht
  exact he.symm

abbrev GraphDeterminesFunction := @remark_3_3_6

theorem example_3_3_8 : (fun x : ℝ => x^2 + 2*x + 1) = (fun x => (x+1)^2) ∧
    (fun x : Set.Ioi (0 : ℝ) => x.val) = (fun x => |x.val|) ∧
    (fun x : ℝ => x) ≠ (fun x => |x|) := by
  refine ⟨by funext x; ring, funext fun x => (abs_of_pos x.property).symm, fun h => ?_⟩
  have k := congrFun h (-1)
  norm_num at k

abbrev PolynomialAndAbsoluteValue := example_3_3_8

theorem example_3_3_9 (X : Type*) : ∃! _f : Empty → X, True :=
  ⟨Empty.elim, trivial, fun _ _ => funext fun x => nomatch x⟩

abbrev UniqueEmptyMap := example_3_3_9

abbrev definition_3_3_10 (g : Y → Z) (f : X → Y) := g ∘ f

abbrev Composition := @definition_3_3_10

theorem p069_l19 (f : X → Y) (g : Y → Z) :
    definition_3_3_1 (fun x z => ∃ y, y = f x ∧ z = g y) := by
  intro x
  refine ⟨g (f x), ⟨f x,rfl,rfl⟩, ?_⟩
  rintro _ ⟨_,rfl,rfl⟩
  rfl

abbrev CompositeHasOneOutput := @p069_l19

theorem example_3_3_11 :
    let f := fun n : ℕ => 2*n
    let g := fun n : ℕ => n+3
    (∀ n, (g ∘ f) n = 2*n+3 ∧ (f ∘ g) n = 2*n+6) ∧
    (g ∘ f) 1 = 5 ∧ (g ∘ f) 2 = 7 ∧ (f ∘ g) 1 = 8 ∧ (f ∘ g) 2 = 10 ∧
    f ∘ g ≠ g ∘ f := by
  refine ⟨fun n => ⟨rfl, by simp [mul_add]⟩, rfl, rfl, rfl, rfl, fun h => ?_⟩
  exact (by decide : (8 : ℕ) ≠ 5) (congrFun h 1)

abbrev CompositionDoesNotCommute := example_3_3_11

theorem lemma_3_3_12 (f : Z → W) (g : Y → Z) (h : X → Y) :
    f ∘ (g ∘ h) = (f ∘ g) ∘ h := rfl

abbrev CompositionAssociative := @lemma_3_3_12

theorem remark_3_3_13 (f : X → Y) (g : Y → Z) (x : X) :
    definition_3_3_10 g f x = g (f x) := rfl

abbrev ApplyRightmostFirst := @remark_3_3_13

theorem definition_3_3_14 (f : X → Y) : Injective f ↔ ∀ a b, a ≠ b → f a ≠ f b :=
  ⟨fun h _ _ k e => k (h e), fun a x y e => Classical.byContradiction fun k => a x y k e⟩

abbrev OneToOne := @definition_3_3_14

theorem example_3_3_15 : (-1 : ℤ)^2 = 1 ∧ (1 : ℤ)^2 = 1 ∧
    ¬ Injective (fun x : ℤ => x^2) ∧ Injective (fun x : ℕ => (x : ℤ)^2) := by
  refine ⟨by norm_num, by norm_num, fun h => ?_, ?_⟩
  · exact (by decide : (-1 : ℤ) ≠ 1) (h (by norm_num : (-1 : ℤ)^2 = 1^2))
  · intro a b e
    have k : (a : ℤ) = b := (sq_eq_sq₀ (Int.ofNat_nonneg a) (Int.ofNat_nonneg b)).mp e
    exact_mod_cast k

abbrev SquaringDependsOnDomain := example_3_3_15

theorem remark_3_3_16 (f : X → Y) :
    ¬ Injective f ↔ ∃ x y, x ≠ y ∧ f x = f y := by
  rw [definition_3_3_14]
  simp only [not_forall, Classical.not_imp, ne_eq, not_not]

abbrev CollisionCriterion := @remark_3_3_16

theorem definition_3_3_17 (f : X → Y) : Surjective f ↔ f '' Set.univ = Set.univ := by
  rw [Set.image_univ, Set.eq_univ_iff_forall] <;> rfl

abbrev Onto := @definition_3_3_17

theorem example_3_3_18 :
    (∀ z : ℤ, z < 0 → z ∉ Set.range (fun x : ℤ => x^2)) ∧
    ¬ Surjective (fun x : ℤ => x^2) ∧
    Surjective (fun x : ℤ => (⟨x^2, x, rfl⟩ : Set.range (fun y : ℤ => y^2))) := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · rintro _ hz ⟨x, rfl⟩; exact not_lt_of_ge (sq_nonneg x) hz
  · obtain ⟨x, hx⟩ := h (-1)
    nlinarith [sq_nonneg x]
  · rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩

abbrev SquaringDependsOnCodomain := example_3_3_18

abbrev definition_3_3_20 (f : X → Y) := Bijective f

abbrev InvertibleMap := @definition_3_3_20

-- Outputs are numbered from zero internally and decoded by the displayed offset.
theorem example_3_3_21_f :
    let f : Fin 3 → Fin 2 := fun i => if i = 2 then 1 else 0
    (3 + (f 0).val = 3 ∧ 3 + (f 1).val = 3 ∧ 3 + (f 2).val = 4) ∧
      ¬Injective f ∧ ¬Bijective f := by
  intro f
  have h : ¬Injective f := fun k => (by decide : (0 : Fin 3) ≠ 1) (k (show f 0 = f 1 by rfl))
  exact ⟨⟨rfl, rfl, rfl⟩, h, fun k => h k.1⟩

abbrev FiniteCollision := example_3_3_21_f

theorem example_3_3_21_g :
    let g : Fin 2 → Fin 3 := fun i => i.castSucc
    (2 + (g 0).val = 2 ∧ 2 + (g 1).val = 3 ∧ ∀ i, 2 + (g i).val ≠ 4) ∧
      ¬Surjective g ∧ ¬Bijective g := by
  intro g
  have h : ¬Surjective g := by
    intro k
    obtain ⟨i, hi⟩ := k 2
    exact (by decide : ∀ j : Fin 2, j.castSucc ≠ 2) i hi
  exact ⟨⟨rfl, rfl, by intro i; change 2 + i.val ≠ 4; omega⟩, h, fun k => h k.2⟩

abbrev FiniteMiss := example_3_3_21_g

theorem example_3_3_21_h :
    let h : Fin 3 → Fin 3 := id
    3 + (h 0).val = 3 ∧ 3 + (h 1).val = 4 ∧ 3 + (h 2).val = 5 ∧
      Bijective h ∧ ∀ y, ∃! x, h x = y :=
  ⟨rfl, rfl, rfl, bijective_id, (bijective_iff_existsUnique _).mp bijective_id⟩

abbrev FinitePerfectMatching := example_3_3_21_h

theorem example_3_3_22 :
    Bijective (fun n : ℕ => (⟨n.succ, Nat.succ_ne_zero n⟩ : {m : ℕ // m ≠ 0})) ∧
      ¬Bijective Nat.succ := by
  refine ⟨⟨fun _ _ h => Nat.succ.inj (congrArg Subtype.val h), ?_⟩, fun h => ?_⟩
  · intro y
    obtain ⟨n, hn, _⟩ := Chapter02.lemma_2_2_10 _ y.property
    exact ⟨n, Subtype.ext hn⟩
  · obtain ⟨n, hn⟩ := h.2 0
    exact Nat.succ_ne_zero n hn

abbrev SuccessorWithTwoCodomains := example_3_3_22

theorem p072_l05_counterexample :
    (∀ x, Chapter02.HalfGridStep x ≠ (0,false)) ∧ Injective Chapter02.HalfGridStep ∧
    (0,true) ≠ ((0,false) : ℕ × Bool) ∧ (0,true) ∉ Set.range Chapter02.HalfGridStep := by
  refine ⟨Chapter02.example_2_1_9.1,Chapter02.example_2_1_9.2.1,by decide,?_⟩
  rintro ⟨x,e⟩
  exact Chapter02.axiom_2_3 x.1 (congrArg Prod.fst e)

abbrev SuccessorLawsMissAChain := p072_l05_counterexample

theorem remark_3_3_23 (f : X → Y) : Bijective f ↔ ∀ y, ∃! x, f x = y :=
  bijective_iff_existsUnique f

abbrev PerfectMatchingCriterion := @remark_3_3_23

theorem remark_3_3_24 (f : X → Y) :
    (∀ x, ∃! y, y = f x) ∧ (¬ ∃ g : ℕ → ℕ, g 0 = 1 ∧ g 0 = 2) ∧
    (∀ x, ∃! y, y = Nat.succ x) ∧ ¬Bijective Nat.succ := by
  refine ⟨fun x => ⟨_, rfl, fun _ h => h⟩, ?_, (example_3_3_2 0).1, example_3_3_22.2⟩
  rintro ⟨g, h, k⟩; omega

abbrev UniqueOutputIsNotBijection := @remark_3_3_24

theorem p072_l22_counterexample :
    ¬ (¬Bijective (fun n : ℕ => (⟨n.succ,Nat.succ_ne_zero n⟩ : {m : ℕ // m ≠ 0})) ∧
      ¬Bijective Nat.succ) := fun h => h.1 example_3_3_22.1

abbrev FirstSuccessorMapIsBijective := p072_l22_counterexample

theorem p072_l22_corrected :
    let f : Fin 3 → Fin 2 := fun i => if i = 2 then 1 else 0
    let g : Fin 2 → Fin 3 := fun i => i.castSucc
    ¬Bijective f ∧ ¬Bijective g ∧ (∀ x, ∃! y, y = f x) ∧ ∀ x, ∃! y, y = g x := by
  intro f g
  exact ⟨example_3_3_21_f.2.2,example_3_3_21_g.2.2,
    (remark_3_3_24 f).1,(remark_3_3_24 g).1⟩

abbrev EarlierFiniteMapsNotBijective := p072_l22_corrected

def p072_l25 {f : X → Y} (h : Bijective f) : Y → X :=
  definition_3_3_1_map (P := fun y x => f x = y) ((remark_3_3_23 f).mp h)

abbrev InverseOfBijection := @p072_l25

end Tao.Analysis1.Chapter03
