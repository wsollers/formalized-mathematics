import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Logic.Function.Basic

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter03

open scoped ZFSet

variable {A B C D : Type*}

abbrev p046_l15 := ZFSet.pair
abbrev KuratowskiPair := @p046_l15

theorem theorem_3A (a b x y : ZFSet) : p046_l15 a b = p046_l15 x y ↔ a = x ∧ b = y := ZFSet.pair_inj
abbrev PairEquality := @theorem_3A

theorem lemma_3B {x y U : ZFSet} (hx : x ∈ U) (hy : y ∈ U) : ZFSet.pair x y ∈ U.powerset.powerset := by
  apply ZFSet.mem_powerset.mpr
  intro a ha
  apply ZFSet.mem_powerset.mpr
  intro b hb
  unfold ZFSet.pair at ha
  rcases ZFSet.mem_pair.mp ha with rfl | rfl
  · rw [ZFSet.mem_singleton.mp hb]
    exact hx
  · rcases ZFSet.mem_pair.mp hb with rfl | rfl
    · exact hx
    · exact hy
abbrev PairBound := @lemma_3B

theorem corollary_3C (U V : ZFSet) : ∃ P : ZFSet, ∀ z, z ∈ P ↔ ∃ x ∈ U, ∃ y ∈ V, z = ZFSet.pair x y :=
  ⟨U.prod V, fun _ => ZFSet.mem_prod⟩
abbrev ProductExists := @corollary_3C

theorem exercise_3_2_b {U V W : ZFSet} (ne : U.Nonempty) (h : U.prod V = U.prod W) : V = W := by
  obtain ⟨a, ha⟩ := ne
  apply ZFSet.ext
  intro b
  have e : ZFSet.pair a b ∈ U.prod V ↔ ZFSet.pair a b ∈ U.prod W := by rw [h]
  rw [ZFSet.pair_mem_prod, ZFSet.pair_mem_prod] at e
  exact ⟨fun hb => (e.mp ⟨ha, hb⟩).2, fun hb => (e.mpr ⟨ha, hb⟩).2⟩
abbrev LeftProductCancellation := @exercise_3_2_b

def p050_l21 (R : A → B → Prop) : Set A := {x | ∃ y, R x y}
abbrev Domain := @p050_l21

def p050_l26 (R : A → B → Prop) : Set B := {y | ∃ x, R x y}
abbrev Range := @p050_l26

theorem lemma_3D {x y U : ZFSet} (h : ZFSet.pair x y ∈ U) : x ∈ ⋃₀ ⋃₀ U ∧ y ∈ ⋃₀ ⋃₀ U := by
  unfold ZFSet.pair at h
  have hxy : ({x,y} : ZFSet) ∈ ⋃₀ U :=
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.mpr (Or.inr rfl)) h
  exact ⟨ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.mpr (Or.inl rfl)) hxy,
    ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.mpr (Or.inr rfl)) hxy⟩
abbrev RecoverCoordinates := @lemma_3D

def p052_l37 (R : A → B → Prop) := ∀ x y z, R x y → R x z → y = z
abbrev FunctionalGraph := @p052_l37

def p053_l34 (R : A → B → Prop) := ∀ y x z, R x y → R z y → x = z
abbrev SingleRooted := @p053_l34

theorem theorem_3E (R : A → B → Prop) : p050_l21 (Function.swap R) = p050_l26 R ∧
    p050_l26 (Function.swap R) = p050_l21 R ∧ Function.swap (Function.swap R) = R :=
  ⟨rfl, rfl, rfl⟩
abbrev ConverseLaws := @theorem_3E

theorem theorem_3F (R : A → B → Prop) : (p052_l37 (Function.swap R) ↔ p053_l34 R) ∧
    (p052_l37 R ↔ p053_l34 (Function.swap R)) := ⟨Iff.rfl, Iff.rfl⟩
abbrev ConverseFunction := @theorem_3F

theorem theorem_3I (F : B → C → Prop) (G : A → B → Prop) (x : A) (z : C) :
    (∃ y, G x y ∧ F y z) ↔ ∃ y, Function.swap F z y ∧ Function.swap G y x :=
  exists_congr fun _ => and_comm
abbrev InverseComposition := @theorem_3I

theorem theorem_3J_a [Nonempty A] (f : A → B) : (∃ g, Function.LeftInverse g f) ↔ Function.Injective f :=
  Function.injective_iff_hasLeftInverse.symm
abbrev LeftInverseCriterion := @theorem_3J_a

theorem theorem_3J_b [Nonempty A] (f : A → B) : (∃ g, Function.RightInverse g f) ↔ Function.Surjective f :=
  ⟨fun ⟨_, h⟩ => h.surjective, fun h => ⟨Function.surjInv h, Function.rightInverse_surjInv h⟩⟩
abbrev RightInverseCriterion := @theorem_3J_b

theorem exercise_3_11 {f g : A → B} (h : ∀ x, f x = g x) : f = g := funext h
abbrev FunctionExtensionality := @exercise_3_11

def p067_l10 (R : A → A → Prop) (x : A) : Set A := {y | R x y}
abbrev EquivalenceClass := @p067_l10

theorem lemma_3N {R : A → A → Prop} (e : Equivalence R) (x y : A) :
    p067_l10 R x = p067_l10 R y ↔ R x y := by
  constructor
  · intro h
    change y ∈ p067_l10 R x
    rw [h]
    exact e.refl y
  · exact fun h => Set.ext fun _ => ⟨e.trans (e.symm h), e.trans h⟩
abbrev EqualityOfClasses := @lemma_3N

theorem theorem_3R [LinearOrder A] : (∀ a : A, ¬ a < a) ∧ (∀ a b : A, a ≠ b → a < b ∨ b < a) :=
  ⟨lt_irrefl, fun _ _ h => lt_or_gt_of_ne h⟩
abbrev StrictOrderAlternatives := @theorem_3R

end Enderton.ElementsOfSetTheory.Chapter03
