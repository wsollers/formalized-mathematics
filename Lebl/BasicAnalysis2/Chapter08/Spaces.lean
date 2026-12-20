import Lebl.BasicAnalysis1.Chapter07.Parameters
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Module Set Submodule
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z] {m n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev plane (x y : ℝ) : E 2 := !₂[x,y]
abbrev axis (i : Fin n) : E n := EuclideanSpace.single i 1
abbrev I := Icc (0 : ℝ) 1
abbrev Curves := C(I,ℝ)

def p007_l17 (x : E n) : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ => x i
abbrev CoordinateColumn := @p007_l17 -- 7:14-25 A Euclidean tuple displayed as a single column.

theorem p007_l26 (x y z : V) : (y-x)+(z-y) = z-x := by abel
abbrev ChainedDisplacements := @p007_l26 -- 7:26-8:11 Joining displacement arrows adds their vectors.

theorem definition_8_1_1 (u v w : V) (a b : ℝ) :
    u+(v+w) = u+v+w ∧ u+v = v+u ∧ v+0 = v ∧ v+(-v) = 0 ∧
    a • (u+v) = a • u + a • v ∧ (a+b) • v = a • v + b • v ∧
    (a*b) • v = a • (b • v) ∧ (1:ℝ) • v = v :=
  ⟨(add_assoc _ _ _).symm, add_comm _ _, add_zero _, add_neg_cancel _,
    smul_add _ _ _, add_smul _ _ _, mul_smul _ _ _, one_smul _ _⟩
abbrev RealVectorSpaceLaws := @definition_8_1_1 -- 8:16-33 The eight real module identities.

abbrev p008_l35 (V : Type*) [AddCommGroup V] [Module ℝ V] := Submodule ℝ V
abbrev VectorSubspace := p008_l35 -- 8:34-36 A subset inheriting both operations.

theorem p008_l37 (x : V) :
    (2:ℝ) • x = x+x ∧ (3:ℝ) • x = x+x+x ∧ (0:ℝ) • x = 0 ∧ (-1:ℝ) • x = -x := by
  simp only [show (3:ℝ) = 2+1 by norm_num, show (2:ℝ) = 1+1 by norm_num,
    add_smul, one_smul, zero_smul, neg_smul, and_self]
abbrev SmallIntegerActions := @p008_l37 -- 8:37-42 Small integer scalars recover addition, zero and negation.

theorem example_8_1_2 (x y : E n) (r : ℝ) (i : Fin n) :
    (0 : E n) i = 0 ∧ (x+y) i = x i + y i ∧ (r • x) i = r*x i := ⟨rfl,rfl,rfl⟩
abbrev TupleOperations := @example_8_1_2 -- 8:43-47 Vector operations project to scalar operations.

theorem example_8_1_3 (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Nonempty V ∧ Subsingleton (⊥ : Submodule ℝ V) :=
  ⟨⟨0⟩,inferInstance⟩
abbrev SmallestSpace := example_8_1_3 -- 9:6-8 Zero belongs to every space and alone forms a space.

theorem example_8_1_4 (f g : Curves) (r : ℝ) (x : I) :
    (0 : Curves) x = 0 ∧ (f+g) x = f x + g x ∧ (r • f) x = r*f x := ⟨rfl,rfl,rfl⟩
abbrev ContinuousFunctionModule := example_8_1_4 -- 9:9-15 Continuous maps on the closed interval carry pointwise operations.

def p009_l16 : Submodule ℝ Curves where
  carrier := {f | ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g I ∧ ∀ x : I, g x = f x}
  zero_mem' := ⟨fun _ => 0,contDiffOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨F,hF,eF⟩ ⟨G,hG,eG⟩
    exact ⟨fun x => F x + G x,hF.add hG,fun x => congrArg₂ (· + ·) (eF x) (eG x)⟩
  smul_mem' := by
    rintro r f ⟨F,hF,eF⟩
    exact ⟨fun x => r * F x,contDiffOn_const.mul hF,fun x => congrArg (r * ·) (eF x)⟩
abbrev OnceSmoothSubspace := p009_l16 -- 9:15-17 Relative C¹ restrictions form a linear subspace.

theorem proposition_8_1_6 (s : Set V) (z : 0 ∈ s) (h : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s)
    (k : ∀ a : ℝ, ∀ x ∈ s, a • x ∈ s) : ∃ p : Submodule ℝ V, (p : Set V) = s :=
  ⟨{ carrier := s, zero_mem' := z, add_mem' := fun hx hy => h _ hx _ hy,
     smul_mem' := fun a _ hx => k a _ hx },rfl⟩
abbrev ClosureCriterion := @proposition_8_1_6 -- 9:34-10:9 Closure under sums and scalar actions together with zero suffices.

def p010_l49 : Module ℚ ℝ := inferInstance
abbrev RationalScalarsOnReals := p010_l49 -- 10:49-49 Restricting scalars makes the reals a rational vector space.

def definition_8_1_7 (x : Fin n → V) (a : Fin n → ℝ) := ∑ i, a i • x i
abbrev LinearCombination := @definition_8_1_7 -- 10:15-18 The coefficients of a finite combination are real.

abbrev p010_l19 (s : Set V) := span ℝ s
abbrev GeneratedSpace := @p010_l19 -- 10:19-20 Span includes arbitrary finite combinations, including the empty one.

theorem example_8_1_8 : (span ℝ {plane 1 1} : Set (E 2)) = range (fun x => plane x x) := by
  ext v
  change v ∈ span ℝ {plane 1 1} ↔ _
  rw [mem_span_singleton]
  have e (x : ℝ) : x • plane 1 1 = plane x x := by ext i; fin_cases i <;> simp [plane]
  simp only [e,mem_range]
abbrev DiagonalLine := example_8_1_8 -- 10:21-31 Multiples of the all-ones pair are exactly the diagonal.

theorem example_8_1_9 : span ℝ {plane 1 1,plane 0 1} = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have e : x = x 0 • plane 1 1 + (x 1-x 0) • plane 0 1 := by
    ext i; fin_cases i <;> simp [plane] <;> ring
  rw [e]
  exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
abbrev ObliqueGenerators := example_8_1_9 -- 10:32-39 Subtracting the first coordinate gives the second oblique coefficient.

theorem proposition_8_1_11 (s : Set V) :
    (0 : V) ∈ span ℝ s ∧ (∀ x ∈ span ℝ s, ∀ y ∈ span ℝ s, x+y ∈ span ℝ s) ∧
    ∀ a : ℝ, ∀ x ∈ span ℝ s, a • x ∈ span ℝ s :=
  ⟨zero_mem _,fun _ h _ k => add_mem h k,fun a _ h => smul_mem _ a h⟩
abbrev SpanIsSubspace := @proposition_8_1_11 -- 10:44-11:9 Zero, addition and scaling stay in the span.

theorem p011_l10 (s : Set V) (p : Submodule ℝ V) :
    (span ℝ s ≤ p ↔ s ⊆ p) ∧ span ℝ (p : Set V) = p := ⟨span_le,span_eq p⟩
abbrev LeastContainingSpace := @p011_l10 -- 11:10-12 Span is minimal and fixes subspaces.

abbrev definition_8_1_12 := @Fintype.linearIndependent_iff
abbrev IndependenceByCoefficients := @definition_8_1_12 -- 11:13-18 A finite relation must have all coefficients zero.

abbrev p011_l19 := @Module.Basis
abbrev IndexedBasis := @p011_l19 -- 11:18-20 An indexed free spanning family supplies coordinates.

def p011_l21 (V : Type*) [AddCommGroup V] [Module ℝ V] : Set ℕ :=
  {n | ∃ v : Fin n → V, LinearIndependent ℝ v}
abbrev IndependentSizes := p011_l21 -- 11:21-24 The set of sizes realized by independent finite families.

theorem p011_l22 [FiniteDimensional ℝ V] : IsGreatest (p011_l21 V) (finrank ℝ V) := by
  refine ⟨⟨finBasis ℝ V,(finBasis ℝ V).linearIndependent⟩,?_⟩
  rintro n ⟨v,hv⟩
  simpa using hv.fintype_card_le_finrank
abbrev GreatestIndependentSize := @p011_l22 -- 11:21-24 The dimension in finite rank is exactly the greatest size in the book's definition.

theorem p011_l23 : ¬FiniteDimensional ℝ V ↔ ∀ n, n ∈ p011_l21 V := by
  constructor
  · intro h n
    exact exists_linearIndependent_of_le_rank
      (Cardinal.natCast_lt_aleph0.le.trans (le_of_not_gt fun k => h (Module.rank_lt_aleph0_iff.mp k)))
  · intro h hf
    letI := hf
    exact Nat.not_succ_le_self _ ((p011_l22 (V := V)).2 (h (finrank ℝ V + 1)))
abbrev UnboundedIndependentSizes := @p011_l23 -- 11:21-24 Infinite dimension means independent families of every finite length exist.

theorem p011_l25 (h : n ∈ p011_l21 V) (e : m ≤ n) : m ∈ p011_l21 V := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v ∘ Fin.castLE e,hv.comp _ (Fin.castLE_injective e)⟩
abbrev IndependentSubfamilies := @p011_l25 -- 11:25-29 Independent sizes are downward closed.

theorem p011_l28 : IsGreatest (p011_l21 V) n ↔ n ∈ p011_l21 V ∧ n+1 ∉ p011_l21 V :=
  ⟨fun h => ⟨h.1,fun k => Nat.not_succ_le_self n (h.2 k)⟩,
    fun h => ⟨h.1,fun _ k => le_of_not_gt fun e => h.2 (p011_l25 k e)⟩⟩
abbrev DimensionCutoff := @p011_l28 -- 11:27-29 The successor test detects maximal size.

theorem p011_l30 [FiniteDimensional ℝ V] : finrank ℝ V = 0 ↔ Subsingleton V :=
  Module.finrank_zero_iff
abbrev ZeroDimension := @p011_l30 -- 11:30-33 Dimension zero characterizes the trivial space.

theorem p011_l31 (x : V) : LinearIndepOn ℝ id {x} ↔ x ≠ 0 := linearIndepOn_singleton_iff (R := ℝ) (v := id) (i := x)
abbrev IndependentSingleton := @p011_l31 -- 11:30-31 A one-element family is independent precisely for a nonzero member.

theorem p011_l32 {s : Set V} (h : LinearIndepOn ℝ id s) : (0:V) ∉ s := fun hz =>
  (p011_l31 0).mp (h.mono (singleton_subset_iff.mpr hz)) rfl
abbrev ExcludeZeroVector := @p011_l32 -- 11:30-32 Restricting to one element excludes zero from any independent set.

theorem p011_l33 [Subsingleton V] : Nonempty (Basis (Fin 0) ℝ V) := by
  letI : FiniteDimensional ℝ V := Module.Finite.of_surjective
    (0 : ℝ →ₗ[ℝ] V) (fun _ => ⟨0,Subsingleton.elim _ _⟩)
  exact ⟨finBasisOfFinrankEq ℝ V (p011_l30.mpr inferInstance)⟩
abbrev EmptyBasis := @p011_l33 -- 11:33-33 The empty family is a basis of a space containing only its zero vector.

theorem p011_l34 : LinearIndependent ℝ (![plane 1 1,plane 0 1] : Fin 2 → E 2) ∧
    ∀ v : Fin 3 → E 2, ¬ LinearIndependent ℝ v := by
  constructor
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · simpa [Matrix.range_cons_cons_empty,Set.pair_comm (plane 1 1)] using example_8_1_9.ge
    · simp [E]
  · intro v hv
    simpa [E] using hv.fintype_card_le_finrank
abbrev TwoButNotThree := p011_l34 -- 11:34-38 The oblique pair is independent; no triple in the plane is.

abbrev p011_l39 := @linearIndependent_iff_notMem_span
abbrev RedundantGeneratorCriterion := @p011_l39 -- 11:39-40 A dependent family has a member generated by the others.

theorem p011_l48_counterexample :
    (1:ℝ) • (2:ℝ) + (-2:ℝ) • (1:ℝ) = 0 ∧
    (2:ℝ) ≠ (-(-2:ℝ)/(-2)) • (1:ℝ) := by norm_num
abbrev WrongLastDenominator := p011_l48_counterexample -- 11:41-49 A two-term relation refutes division by the last coefficient.

theorem p011_l48_corrected (x : Fin n → V) (a : Fin n → ℝ) (k : Fin n)
    (h : ∑ i, a i • x i = 0) (hk : a k ≠ 0) :
    x k = ∑ i ∈ Finset.univ.erase k, (-a i/a k) • x i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
  have e := eq_neg_of_add_eq_zero_left h
  calc
    x k = (a k)⁻¹ • (a k • x k) := (inv_smul_smul₀ hk _).symm
    _ = _ := by rw [e,← Finset.sum_neg_distrib,Finset.smul_sum]; simp [div_eq_mul_inv,← mul_smul,mul_comm]
abbrev IsolateOneCoefficient := @p011_l48_corrected -- 11:41-49 Divide every other coefficient by the chosen pivot.

abbrev p011_l50 := @linearIndependent_iff'
abbrev FiniteRelations := @p011_l50 -- 11:50-51 Only finite relations are tested even on an infinite index type.

theorem p012_l03 : plane 2 3 = (3:ℝ) • plane 0 1 + (2:ℝ) • plane 1 0 := by
  ext i; fin_cases i <;> norm_num [plane]
abbrev RedundantThirdDirection := p012_l03 -- 12:3-12 The off-axis vector can instead be formed from the two unit directions.

theorem proposition_8_1_13 (b : Basis (Fin n) ℝ V) (x : V) :
    ∃! a : Fin n → ℝ, ∑ i, a i • b i = x := by
  simp_rw [← b.equivFun_symm_apply]
  exact b.equivFun.symm.bijective.existsUnique x
abbrev UniqueExpansion := @proposition_8_1_13 -- 12:13-37 Basis expansion exists uniquely.

theorem p012_l38 (x : E n) : ∑ i, x i • axis i = x := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
abbrev StandardExpansion := @p012_l38 -- 12:38-50 The unit axes recover a vector with its original coordinates.

end Lebl.BasicAnalysis2.Chapter08
