import Zoerich.MathematicalAnalysis1.Chapter01.NaturalSets
import Zoerich.MathematicalAnalysis1.Chapter01.Relations

/-! §§1.4.3–1.4.4. The point of approach is a, the proposed value is A. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

open Filter Function
open scoped Topology

variable {X Y : Type*}

theorem p050_l39 (A B : ZFSet) : (∀ x, x ∈ A ↔ x ∈ B) ↔ A = B :=
  (axiom_1_4_1 A B).symm

abbrev p051_l07 (A B : Prop) (P : X → Prop) :=
  (¬ A, A ∧ B, A ∨ B, A → B, (∀ x, P x), (∃ x, P x))

theorem p051_l19 (P : X → Prop) : (∃! x, P x) ↔ ∃ x, P x ∧ ∀ y, P y → y = x := Iff.rfl

theorem p051_l45 (A : Set X) (P : X → Prop) :
    ((∀ x ∈ A, P x) ↔ ∀ x, x ∈ A → P x) ∧
    ((∃ x ∈ A, P x) ↔ ∃ x, x ∈ A ∧ P x) := ⟨Iff.rfl,Iff.rfl⟩

theorem p051_l56 (a : ℝ) (P : ℝ → Prop) :
    ((∀ x > a, P x) ↔ ∀ x ∈ Set.Ioi a, P x) ∧
    ((∃ x > a, P x) ↔ ∃ x ∈ Set.Ioi a, P x) := ⟨Iff.rfl,Iff.rfl⟩

theorem p051_l67_corrected (f : ℝ → ℝ) (a A : ℝ) :
    Tendsto f (𝓝[≠] a) (𝓝 A) ↔
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
      0 < |x-a| ∧ |x-a| < δ → |f x-A| < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Real.dist_eq,abs_pos,sub_ne_zero,and_imp]

theorem p051_l67_obstruction :
    Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] 0) (𝓝 1) ∧
    ¬ Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[≠] 1) (𝓝 0) :=
  ⟨tendsto_const_nhds, fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)⟩

theorem p052_l06 (P : X → Prop) :
    (¬ (∃ x, P x) ↔ ∀ x, ¬ P x) ∧ (¬ (∀ x, P x) ↔ ∃ x, ¬ P x) :=
  ⟨not_exists,not_forall⟩

theorem p052_l14 (P Q : Prop) :
    (¬ (P ∧ Q) ↔ ¬ P ∨ ¬ Q) ∧ (¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q) ∧
    (¬ (P → Q) ↔ P ∧ ¬ Q) :=
  ⟨exercise_1_1_2_a P Q,exercise_1_1_2_b P Q,exercise_1_1_2_e P Q⟩

theorem p052_l18 (P : ℝ → Prop) (a : ℝ) : ¬ (∀ x > a, P x) ↔ ∃ x > a, ¬ P x := by
  simp only [not_forall, Classical.not_imp]

theorem p052_l24 (a : ℝ) : (¬ ∀ x > a, x ≤ a) ∧ ¬ ∃ x ≤ a, ¬ x ≤ a :=
  ⟨fun h => (show a < a+1 by linarith).not_ge (h _ (by linarith)),fun ⟨_,h,n⟩ => n h⟩

theorem p052_l53 (f : ℝ → ℝ) (a A : ℝ) :
    ¬ Tendsto f (𝓝[≠] a) (𝓝 A) ↔
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x : ℝ,
      0 < |x-a| ∧ |x-a| < δ ∧ ε ≤ |f x-A| := by
  rw [p051_l67_corrected]
  simp only [not_forall,not_exists,Classical.not_imp,not_and,not_lt,and_assoc]

theorem p052_l66 (P : Prop) (h : ¬ P → False) : P := Classical.byContradiction h

section
open ZFSet
universe u

theorem exercise_1_4_4_a (x : ZFSet.{u}) :
    ∃ y : ZFSet.{u}, ∀ z, z ∈ y ↔ ∃ w, z ∈ w ∧ w ∈ x := by
  refine ⟨⋃₀ x,fun z => ?_⟩
  rw [mem_sUnion]; simp only [and_comm]

theorem exercise_1_4_4_b_1_obstruction :
    ∃ x y z : ZFSet.{u}, (z ∈ x ↔ z ∈ y) ∧ x ≠ y := by
  let a : ZFSet.{u} := ∅
  let b : ZFSet.{u} := {a}
  have n : b ≠ a := by
    intro h
    have t : a ∈ b := mem_singleton.mpr rfl
    rw [h] at t
    exact notMem_empty a t
  exact ⟨a,b,b,⟨fun h => (notMem_empty b h).elim,fun h => (n (mem_singleton.mp h)).elim⟩,n.symm⟩

theorem exercise_1_4_4_b_1_corrected (x y : ZFSet.{u}) :
    (∀ z, z ∈ x ↔ z ∈ y) ↔ x = y := (axiom_1_4_1 x y).symm

theorem exercise_1_4_4_b_2 (x y : ZFSet.{u}) :
    ∃ z : ZFSet.{u}, ∀ v, v ∈ z ↔ v = x ∨ v = y := (axiom_1_4_4 x y).1

theorem exercise_1_4_4_b_3 (x : ZFSet.{u}) :
    ∃ y : ZFSet.{u}, ∀ z, z ∈ y ↔ ∀ u, u ∈ z → u ∈ x :=
  ⟨powerset x, fun _ => mem_powerset.trans ⟨fun h _ ha => h ha,fun h a ha => h a ha⟩⟩

theorem exercise_1_4_4_b_4 :
    ∃ x : ZFSet.{u}, (∀ y, (¬ ∃ z, z ∈ y) → y ∈ x) ∧
      ∀ w ∈ x, ∀ u, (∀ v, v ∈ u ↔ v = w ∨ v ∈ w) → u ∈ x := by
  obtain ⟨x,a,b⟩ := axiom_1_4_6.{u}
  refine ⟨x,fun y h => ?_,fun w hw u hu => ?_⟩
  · rw [(ZFSet.eq_empty y).mpr (not_exists.mp h)]; exact a
  · have e : u = insert w w := ZFSet.ext fun v => (hu v).trans mem_insert_iff.symm
    rw [e]; exact b w hw

theorem exercise_1_4_4_c (x y f : ZFSet.{u}) :
    ((∀ z ∈ f, ∃ a b, a ∈ x ∧ b ∈ y ∧ z = pair a b) ∧
     (∀ a ∈ x, ∃ b z, b ∈ y ∧ z = pair a b ∧ z ∈ f) ∧
     (∀ a b c, (∃ z w, z ∈ f ∧ w ∈ f ∧ z = pair a b ∧ w = pair a c) → b = c)) ↔
    IsFunc x y f := by
  constructor
  · rintro ⟨sub,total,sv⟩
    constructor
    · intro z hz
      obtain ⟨a,b,ha,hb,e⟩ := sub z hz
      exact mem_prod.mpr ⟨a,ha,b,hb,e⟩
    · intro a ha
      obtain ⟨b,_,_,rfl,h⟩ := total a ha
      exact ⟨b,h,fun c hc => sv a c b ⟨_,_,hc,h,rfl,rfl⟩⟩
  · rintro ⟨sub,uniq⟩
    refine ⟨fun z hz => ?_,fun a ha => ?_,?_⟩
    · obtain ⟨a,ha,b,hb,e⟩ := mem_prod.mp (sub hz)
      exact ⟨a,b,ha,hb,e⟩
    · obtain ⟨b,hb,_⟩ := uniq a ha
      exact ⟨b,_,(pair_mem_prod.mp (sub hb)).2,rfl,hb⟩
    · rintro a b c ⟨_,_,h,k,rfl,rfl⟩
      exact (uniq a (pair_mem_prod.mp (sub h)).1).unique h k

end

theorem exercise_1_4_5_a (f : X → Y) : ¬ Surjective f ↔ ∃ y, ∀ x, f x ≠ y := by
  simp only [Surjective,not_forall,not_exists,Ne]

theorem exercise_1_4_5_b (f : X → Y) :
    ¬ Injective f ↔ ∃ x z, f x = f z ∧ x ≠ z := not_injective_iff

theorem exercise_1_4_5_c (f : X → Y) :
    ¬ Bijective f ↔ (∃ x z, f x = f z ∧ x ≠ z) ∨ (∃ y, ∀ x, f x ≠ y) := by
  rw [Bijective,not_and_or,exercise_1_4_5_b,exercise_1_4_5_a]

theorem exercise_1_4_6 (R : SetRel X Y) :
    ¬ (∃! f, graph f = R) ↔ (∃ x y z, (x,y) ∈ R ∧ (x,z) ∈ R ∧ y ≠ z) ∨
      (∃ x, ∀ y, (x,y) ∉ R) := by
  rw [p043_l28,not_and_or]
  apply or_congr
  · simp only [p042_l36,not_forall,Classical.not_imp,Ne]
  · rw [Set.eq_univ_iff_forall]
    simp only [not_forall,SetRel.mem_dom,not_exists]

abbrev MembershipLanguage := @p050_l39
abbrev FormulaFormation := @p051_l07
abbrev UniqueExistential := @p051_l19
abbrev SetBoundQuantifiers := @p051_l45
abbrev RayQuantifiers := @p051_l56
abbrev PuncturedLimit := @p051_l67_corrected
abbrev ReversedLimitSymbols := @p051_l67_obstruction
abbrev QuantifierDuality := @p052_l06
abbrev NegationRules := @p052_l14
abbrev NegateRayBound := @p052_l18
abbrev WrongRayBound := @p052_l24
abbrev NegatedLimit := @p052_l53
abbrev ContradictionRule := @p052_l66
abbrev RecognizeUnion := @exercise_1_4_4_a
abbrev OneTestDoesNotDetermineASet := @exercise_1_4_4_b_1_obstruction
abbrev RecognizeExtensionality := @exercise_1_4_4_b_1_corrected
abbrev RecognizePairing := @exercise_1_4_4_b_2
abbrev RecognizePowerSet := @exercise_1_4_4_b_3
abbrev RecognizeInfinity := @exercise_1_4_4_b_4
abbrev FunctionFormula := @exercise_1_4_4_c
abbrev FailureOfSurjection := @exercise_1_4_5_a
abbrev FailureOfInjection := @exercise_1_4_5_b
abbrev FailureOfBijection := @exercise_1_4_5_c
abbrev FailureOfFunctionality := @exercise_1_4_6

end Zoerich.MathematicalAnalysis1.Chapter01
