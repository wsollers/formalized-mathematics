import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic

namespace OSearcoid.MetricSpaces.AppendixB

open Set

def definition_b_20_1 (K : Type*) [Add K] [Mul K] : Prop :=
  (∀ a b : K, a + b = b + a ∧ a * b = b * a) ∧
  (∀ a b c : K, (a + b) + c = a + (b + c) ∧ (a * b) * c = a * (b * c)) ∧
  (∀ a b c : K, a * (b + c) = a * b + a * c) ∧
  ∃ zero one : K, zero ≠ one ∧
    (∀ a, zero + a = a ∧ one * a = a) ∧
    (∀ z, (∀ a, z + a = a) → z = zero) ∧
    (∀ u, (∀ a, u * a = a) → u = one) ∧
    ∀ a, a ≠ zero → (∃! b, a + b = zero) ∧ ∃! b, a * b = one
abbrev FieldLaws := definition_b_20_1

private theorem fieldLawsOfField (K : Type*) [Field K] : FieldLaws K := by
  refine ⟨fun _ _ => ⟨add_comm _ _, mul_comm _ _⟩,
    fun _ _ _ => ⟨add_assoc _ _ _, mul_assoc _ _ _⟩, mul_add,
    0, 1, zero_ne_one, fun _ => ⟨zero_add _, one_mul _⟩,
    fun z rule => (add_zero z).symm.trans (rule 0),
    fun u rule => (mul_one u).symm.trans (rule 1), ?_⟩
  intro a nonzero
  exact ⟨⟨-a, add_neg_cancel a, fun b sum => add_left_cancel (sum.trans (add_neg_cancel a).symm)⟩,
    ⟨a⁻¹, mul_inv_cancel₀ nonzero, fun b product =>
      mul_left_cancel₀ nonzero (product.trans (mul_inv_cancel₀ nonzero).symm)⟩⟩

theorem example_b_20_2 : FieldLaws ℚ ∧ FieldLaws ℝ ∧ FieldLaws ℂ :=
  ⟨fieldLawsOfField _, fieldLawsOfField _, fieldLawsOfField _⟩
abbrev RationalRealAndComplexFields := example_b_20_2

def definition_b_20_3 (K V : Type*) [Field K] [Add V] [SMul K V] : Prop :=
  (∃! zero : V, ∀ v, v + zero = v ∧ v + (-1 : K) • v = zero) ∧
  (∀ u v : V, u + v = v + u) ∧ (∀ u v w : V, u + (v + w) = (u + v) + w) ∧
  (∀ v : V, (1 : K) • v = v) ∧
  (∀ (a : K) (u v : V), a • (u + v) = a • u + a • v) ∧
  (∀ (a b : K) (v : V), (a + b) • v = a • v + b • v) ∧
  (∀ (a b : K) (v : V), a • b • v = (a * b) • v)
abbrev VectorSpaceLaws := definition_b_20_3

theorem p289_l10 (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    VectorSpaceLaws K V := by
  refine ⟨⟨0, fun v => by simp, fun z rule => (zero_add z).symm.trans (rule 0).1⟩,
    add_comm, fun _ _ _ => (add_assoc _ _ _).symm, one_smul K, smul_add, add_smul,
    fun a b v => (mul_smul a b v).symm⟩
abbrev ModulesOverFieldsSatisfyVectorSpaceLaws := p289_l10

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem p289_l12 (a : V) : (-1 : K) • a = -a := neg_one_smul K a
abbrev ScalarMinusOneGivesNegation := @p289_l12

open scoped Pointwise in
theorem p289_l13 (A B : Set V) (a : V) (c : K) :
    A + B = image2 (· + ·) A B ∧ A + B = B + A ∧
    c • B = (fun b => c • b) '' B ∧
    {a} + c • B = (fun b => a + c • b) '' B := by
  refine ⟨rfl, add_comm _ _, rfl, ?_⟩
  ext x
  change (∃ y ∈ ({a} : Set V), ∃ z ∈ (fun b => c • b) '' B, y + z = x) ↔ _
  simp [mem_image]
abbrev VectorSetSumsScalingsAndTranslations := @p289_l13
end

variable (K V : Type*) [Field K]

def definition_b_20_4 [AddCommGroup V] [Module K V] [Mul V] : Prop :=
  (∀ u v w : V, u * (v * w) = (u * v) * w) ∧
  (∀ u v w : V, u * (v + w) = u * v + u * w ∧ (v + w) * u = v * u + w * u) ∧
  (∀ (a : K) (u v : V), a • (u * v) = (a • u) * v ∧ a • (u * v) = u * (a • v))
abbrev AlgebraLawsWithoutAUnit := definition_b_20_4

theorem p289_l29 [NonUnitalRing V] [Module K V] [IsScalarTower K V V]
    [SMulCommClass K V V] : AlgebraLawsWithoutAUnit K V :=
  ⟨fun _ _ _ => (mul_assoc _ _ _).symm, fun _ _ _ => ⟨mul_add _ _ _, add_mul _ _ _⟩,
    fun a u v => ⟨(smul_mul_assoc a u v).symm, (mul_smul_comm a u v).symm⟩⟩
abbrev CompatibleRingMultiplicationGivesAlgebraLaws := p289_l29

theorem definition_b_20_5_linear [AddCommGroup V] [Module K V] (S : Set V) :
    (S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ (c : K) a, a ∈ S → c • a ∈ S)) ↔
      ∃ W : Submodule K V, (W : Set V) = S := by
  constructor
  · rintro ⟨⟨x, member⟩, add, scale⟩
    exact ⟨{ carrier := S
             zero_mem' := by simpa using scale 0 x member
             add_mem' := fun ha hb => add _ ha _ hb
             smul_mem' := fun c _ ha => scale c _ ha }, rfl⟩
  · rintro ⟨W, rfl⟩
    exact ⟨⟨0, W.zero_mem⟩, fun _ ha _ hb => W.add_mem ha hb, fun c _ ha => W.smul_mem c ha⟩
abbrev LinearClosureCriterion := definition_b_20_5_linear

theorem p289_l35 [AddCommGroup V] [Module K V] (S : Submodule K V) :
    VectorSpaceLaws K S := p289_l10 K S
abbrev SubmoduleInheritsVectorSpaceLaws := p289_l35

theorem definition_b_20_5_algebra [NonUnitalRing V] [Module K V] (S : Set V) :
    (S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ (∀ (c : K) a, a ∈ S → c • a ∈ S) ∧
      (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)) ↔ ∃ W : NonUnitalSubalgebra K V, (W : Set V) = S := by
  constructor
  · rintro ⟨inhabited, add, scale, multiply⟩
    obtain ⟨W, rfl⟩ := (definition_b_20_5_linear K V S).mp ⟨inhabited, add, scale⟩
    exact ⟨{ W with mul_mem' := fun ha hb => multiply _ ha _ hb }, rfl⟩
  · rintro ⟨W, rfl⟩
    exact ⟨⟨0, W.zero_mem⟩, fun _ ha _ hb => W.add_mem ha hb,
      fun c _ ha => W.smul_mem c ha, fun _ ha _ hb => W.mul_mem ha hb⟩
abbrev SubalgebraClosureCriterion := definition_b_20_5_algebra

theorem p289_l40 [NonUnitalRing V] [Module K V] [IsScalarTower K V V]
    [SMulCommClass K V V] (S : NonUnitalSubalgebra K V) :
    VectorSpaceLaws K S ∧ AlgebraLawsWithoutAUnit K S := ⟨p289_l10 K S, p289_l29 K S⟩
abbrev ClosedSubsetInheritsAlgebraOperations := p289_l40

theorem example_b_20_6_scalars :
    AlgebraLawsWithoutAUnit ℝ ℝ ∧ AlgebraLawsWithoutAUnit ℂ ℂ ∧
    AlgebraLawsWithoutAUnit ℝ ℂ ∧ AlgebraLawsWithoutAUnit ℚ ℂ ∧
    AlgebraLawsWithoutAUnit ℚ ℝ ∧ AlgebraLawsWithoutAUnit ℚ ℚ :=
  ⟨p289_l29 _ _, p289_l29 _ _, p289_l29 _ _, p289_l29 _ _, p289_l29 _ _, p289_l29 _ _⟩
abbrev ScalarAlgebrasOverThreeFields := example_b_20_6_scalars

theorem example_b_20_6 (m n : ℕ+) :
    VectorSpaceLaws K (Fin n.val → K) ∧
    VectorSpaceLaws K (Matrix (Fin m.val) (Fin n.val) K) ∧
    AlgebraLawsWithoutAUnit K (Matrix (Fin n.val) (Fin n.val) K) :=
  ⟨p289_l10 _ _, p289_l10 _ _, p289_l29 _ _⟩
abbrev CoordinateAndMatrixSpaces := example_b_20_6

theorem example_b_20_7 [AddCommGroup V] [Module K V] (X : Type*) [Nonempty X] :
    VectorSpaceLaws K (X → V) ∧ ∀ (f g : X → V) (c : K) (x : X),
      (f + g) x = f x + g x ∧ (c • f) x = c • f x :=
  ⟨p289_l10 _ _, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
abbrev PointwiseVectorSpaceOnAnArbitraryDomain := example_b_20_7

theorem example_b_20_8 (X : Type*) [Nonempty X] :
    VectorSpaceLaws K (X → K) ∧ AlgebraLawsWithoutAUnit K (X → K) ∧
    ∀ (f g : X → K) (x : X), (f * g) x = f x * g x :=
  ⟨p289_l10 _ _, p289_l29 _ _, fun _ _ _ => rfl⟩
abbrev PointwiseScalarFunctionAlgebra := example_b_20_8

theorem example_b_20_9 : VectorSpaceLaws ℝ (ℝ → ℝ) ∧ VectorSpaceLaws ℂ (ℂ → ℂ) ∧
    VectorSpaceLaws ℝ (ℕ → ℝ) ∧ VectorSpaceLaws ℂ (ℕ → ℂ) :=
  ⟨p289_l10 _ _, p289_l10 _ _, p289_l10 _ _, p289_l10 _ _⟩
abbrev SelfFunctionsAndSequencesAreVectorSpaces := example_b_20_9

variable [AddCommGroup V] [Module K V] (W : Type*) [AddCommGroup W] [Module K W]

theorem example_b_20_12_linear (f : V → W) :
    ((∀ a b, f (a + b) = f a + f b) ∧ (∀ (c : K) a, f (c • a) = c • f a)) ↔
      ∃ map : V →ₗ[K] W, ⇑map = f := by
  constructor
  · rintro ⟨add, scale⟩
    exact ⟨{ toFun := f, map_add' := add, map_smul' := scale }, rfl⟩
  · rintro ⟨map, rfl⟩
    exact ⟨map.map_add, map.map_smul⟩
abbrev LinearMapsByTheirTwoIdentities := example_b_20_12_linear

theorem example_b_20_12 : VectorSpaceLaws K (V →ₗ[K] W) ∧
    (∀ (f g : V →ₗ[K] W) (c : K) (x : V), (f + g) x = f x + g x ∧ (c • f) x = c • f x) ∧
    AlgebraLawsWithoutAUnit K (Module.End K V) ∧
    ∀ (f g : Module.End K V) (x : V), (f * g) x = f (g x) :=
  ⟨p289_l10 _ _, fun _ _ _ _ => ⟨rfl, rfl⟩, p289_l29 _ _, fun _ _ _ => rfl⟩
abbrev LinearMapSpacesAndEndomorphismAlgebra := example_b_20_12

end OSearcoid.MetricSpaces.AppendixB
