import Lebl.BasicAnalysis2.Chapter08.Spaces
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Module Set Submodule Function
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z] {m n : ℕ}

theorem proposition_8_1_14_i {v : Fin n → V} (h : span ℝ (range v) = ⊤) :
    FiniteDimensional ℝ V ∧ finrank ℝ V ≤ n := by
  have e := h
  rw [← Finsupp.range_linearCombination,LinearMap.range_eq_top] at e
  letI := Module.Finite.of_surjective _ e
  refine ⟨inferInstance,?_⟩
  have l := finrank_range_le_card (R := ℝ) v
  change finrank ℝ (span ℝ (range v)) ≤ _ at l
  rw [h] at l
  simpa using l
abbrev SpanningBound := @proposition_8_1_14_i -- 12:52-52 The size of a spanning tuple bounds dimension.

theorem proposition_8_1_14_ii {s : Set V} (h : LinearIndepOn ℝ id s) {x : V}
    (hx : x ∉ span ℝ s) : LinearIndepOn ℝ id (insert x s) := h.insert (by simpa)
abbrev AdjoinOutsideSpan := @proposition_8_1_14_ii -- 12:53-53 Adjoining an exterior vector preserves independence.

theorem proposition_8_1_14_iii :
    (FiniteDimensional ℝ V ∧ finrank ℝ V = n) ↔ Nonempty (Basis (Fin n) ℝ V) := by
  constructor
  · rintro ⟨h,e⟩
    letI := h
    exact ⟨finBasisOfFinrankEq ℝ V e⟩
  · rintro ⟨b⟩
    exact ⟨(proposition_8_1_14_i b.span_eq).1,by simpa using finrank_eq_card_basis b⟩
abbrev DimensionByBasis := @proposition_8_1_14_iii -- 12:54-54 A basis of length n characterizes finite dimension n.

theorem p012_l54 (n : ℕ) : finrank ℝ (E n) = n := by simp [E]
abbrev EuclideanDimension := p012_l54 -- 12:54-54 The dimension of the coordinate space is its number of axes.

theorem proposition_8_1_14_iv [FiniteDimensional ℝ V] (s : Submodule ℝ V) :
    finrank ℝ s ≤ finrank ℝ V := s.finrank_le
abbrev SubspaceBound := @proposition_8_1_14_iv -- 12:55-55 Dimension does not grow on restriction.

theorem proposition_8_1_14_v {v : Fin n → V} (h : span ℝ (range v) = ⊤)
    (e : finrank ℝ V = n) : LinearIndependent ℝ v :=
  linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp [e])
abbrev MinimalSpanningFamily := @proposition_8_1_14_v -- 12:56-56 A spanning family of the right length is free.

theorem proposition_8_1_14_vi [FiniteDimensional ℝ V] {v : Fin m → V}
    (h : LinearIndependent ℝ v) (e : finrank ℝ V = n) :
    ∃ b : Basis (Fin n) ℝ V, range v ⊆ range b := by
  suffices aux : ∀ k, m ≤ k → k ≤ n → ∃ w : Fin k → V, LinearIndependent ℝ w ∧
      range v ⊆ range w by
    have le : m ≤ n := by simpa [e] using h.fintype_card_le_finrank
    obtain ⟨w,hw,hs⟩ := aux n le le_rfl
    exact ⟨Basis.mk hw (hw.span_eq_top_of_card_eq_finrank' (by simp [e])).ge,by simpa⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => ⟨v,h,Subset.rfl⟩
  | succ k hk ih =>
    intro hkn
    obtain ⟨w,hw,hs⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hw (by omega)
    refine ⟨_,hx,hs.trans ?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castSucc,by simp⟩
abbrev CompleteIndependentFamily := @proposition_8_1_14_vi -- 12:57-58 Extend one vector at a time to a basis, adding exactly the dimension deficit.

abbrev p013_l03 := @LinearIndependent.span_eq_top_of_card_eq_finrank'
abbrev FullIndependentFamilySpans := @p013_l03 -- 13:3-5 Full length independence gives spanning and basis lengths agree.

abbrev definition_8_1_15 (V W : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] := V →ₗ[ℝ] W
abbrev RealLinearMap := definition_8_1_15 -- 14:25-39 Maps respecting sums and real scalar actions; endomorphisms compose.

theorem proposition_8_1_16_i (A : V →ₗ[ℝ] W) : A 0 = 0 := map_zero A
abbrev LinearPreservesZero := @proposition_8_1_16_i -- 14:41-41 A linear map preserves zero.
theorem proposition_8_1_16_ii (A B : V →ₗ[ℝ] W) (x : V) : (A+B) x = A x + B x := rfl
abbrev PointwiseOperatorSum := @proposition_8_1_16_ii -- 14:42-42 Pointwise addition gives another linear map.
theorem proposition_8_1_16_iii (A : V →ₗ[ℝ] W) (a : ℝ) (x : V) : (a • A) x = a • A x := rfl
abbrev PointwiseOperatorScale := @proposition_8_1_16_iii -- 14:43-43 Scaling outputs defines a linear map.
theorem proposition_8_1_16_iv (A : W →ₗ[ℝ] Z) (B : V →ₗ[ℝ] W) (x : V) :
    (A.comp B) x = A (B x) := rfl
abbrev ComposeLinearMaps := @proposition_8_1_16_iv -- 14:44-44 Composition stays linear.
def proposition_8_1_16_v (A : V →ₗ[ℝ] W) (h : Bijective A) : W →ₗ[ℝ] V :=
  (LinearEquiv.ofBijective A h).symm.toLinearMap
abbrev InverseLinearMap := @proposition_8_1_16_v -- 14:45-15:12 Inverting a linear bijection gives a linear map.

def p014_l46 (V : Type*) [AddCommGroup V] [Module ℝ V] : Algebra ℝ (End ℝ V) := inferInstance
abbrev EndomorphismAlgebra := p014_l46 -- 14:46-48 Multiplication in the endomorphism algebra is composition.

theorem proposition_8_1_17 {ι : Type*} (b : Basis ι ℝ V) (y : ι → W) :
    ∃! A : V →ₗ[ℝ] W, ∀ i, A (b i) = y i := by
  refine ⟨b.constr ℝ y,fun i => by simp,fun A h => b.ext fun i => ?_⟩
  simp [h]
abbrev UniqueLinearExtension := @proposition_8_1_17 -- 15:13-47 Prescribing values on any basis determines a unique linear extension.

theorem p015_l48 (A : V →ₗ[ℝ] W) : Injective A ↔ ∀ x, A x = 0 → x = 0 := by
  refine ⟨fun h x hx => h (hx.trans (map_zero A).symm),fun h x y e => sub_eq_zero.mp ?_⟩
  exact h _ (by rw [map_sub,e,sub_self])
abbrev InjectivityAtZero := @p015_l48 -- 15:48-52 A zero kernel detects injectivity.

theorem proposition_8_1_18 [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) :
    Injective A ↔ Surjective A := LinearMap.injective_iff_surjective
abbrev FiniteEndomorphismCriterion := @proposition_8_1_18 -- 15:53-16:36 In finite dimension an endomorphism is onto exactly when injective.

theorem proposition_8_1_19 [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    FiniteDimensional ℝ (V →ₗ[ℝ] W) := inferInstance
abbrev FiniteOperatorSpace := @proposition_8_1_19 -- 16:38-39 Linear maps between finite dimensional spaces form a finite dimensional space.

def p016_l40 (b : Basis (Fin n) ℝ V) : V ≃ₗ[ℝ] E n :=
  b.equiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Equiv.refl _)
abbrev CoordinatesInEuclideanSpace := @p016_l40 -- 16:40-49 The chosen basis goes to the orthonormal coordinate basis.

theorem exercise_8_1_2 (u v w : E n) (a b : ℝ) :
    u+(v+w) = u+v+w ∧ u+v = v+u ∧ v+0 = v ∧ v+(-v) = 0 ∧
    a • (u+v) = a • u + a • v ∧ (a+b) • v = a • v + b • v ∧
    (a*b) • v = a • (b • v) ∧ (1:ℝ) • v = v := definition_8_1_1 u v w a b
abbrev TupleModuleLaws := @exercise_8_1_2 -- 18:19-19 The tuple operations satisfy all eight laws.

theorem exercise_8_1_3 (s : Set V) : LinearIndepOn ℝ id s ↔
    ∀ i ∈ s, span ℝ (s \ {i}) < span ℝ s := by
  rw [linearIndepOn_iff_notMem_span]
  simp only [image_id,id_eq,Set.image_id']
  refine ⟨fun h i hi => ⟨span_mono diff_subset,fun k => h i hi (k (subset_span hi))⟩,?_⟩
  intro h i hi k
  apply (h i hi).not_ge
  apply span_le.mpr
  intro x hx
  by_cases e : x = i
  · exact e.symm ▸ k
  · exact subset_span ⟨hx,e⟩
abbrev StrictDropOnDeletion := @exercise_8_1_3 -- 18:20-24 Every deletion shrinks span exactly for independent sets.

theorem exercise_8_1_10 (b : Basis (Fin n) ℝ V) (y : Fin n → W) :
    ∃ A : V →ₗ[ℝ] W, ∀ x, A x = ∑ i, b.repr x i • y i :=
  ⟨b.constr ℝ y,fun x => by rw [Basis.constr_apply_fintype]; rfl⟩
abbrev ExtensionFormula := @exercise_8_1_10 -- 19:7-21 The weighted family formula is linear in the input.

theorem exercise_8_1_11 [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    FiniteDimensional ℝ (V →ₗ[ℝ] W) ∧
    finrank ℝ (V →ₗ[ℝ] W) = finrank ℝ V * finrank ℝ W :=
  ⟨proposition_8_1_19,Module.finrank_linearMap ℝ ℝ V W⟩
abbrev CountOperatorCoordinates := @exercise_8_1_11 -- 19:22-25 Operator dimension counts ordered pairs of basis indices.

theorem p019_l24 (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) (j : Fin n) (k : Fin m) :
    ∃ A : V →ₗ[ℝ] W, ∀ i, A (b i) = if i = j then c k else 0 :=
  (proposition_8_1_17 b (fun i => if i = j then c k else 0)).exists
abbrev ElementaryOperators := @p019_l24 -- 19:23-25 Each pair defines a map supported at a single input basis vector.

def exercise_8_1_12_a (A : V →ₗ[ℝ] W) : Submodule ℝ V := LinearMap.ker A
abbrev KernelSpace := @exercise_8_1_12_a -- 19:26-27 The set of inputs giving zero is a subspace.
def exercise_8_1_12_b (A : V →ₗ[ℝ] W) : Submodule ℝ W := LinearMap.range A
abbrev ImageSpace := @exercise_8_1_12_b -- 19:28-28 The attainable outputs form a subspace.

theorem exercise_8_1_19 {ι : Type*} (p : ι → Submodule ℝ V) :
    ∃ q : Submodule ℝ V, (q : Set V) = ⋂ i, (p i : Set V) :=
  ⟨⨅ i, p i, by ext x; simp⟩
abbrev SubspaceIntersection := @exercise_8_1_19 -- 19:47-50 The infimum represents any intersection including the empty one.

theorem exercise_8_1_20 (A B : V →ₗ[ℝ] W) (C : W →ₗ[ℝ] Z) (a : ℝ) (x : V) :
    A 0 = 0 ∧ (A+B) x = A x+B x ∧ (a • A) x = a • A x ∧ C.comp A x = C (A x) :=
  ⟨proposition_8_1_16_i A,proposition_8_1_16_ii A B x,proposition_8_1_16_iii A a x,
    proposition_8_1_16_iv C A x⟩
abbrev OperatorLawsTogether := @exercise_8_1_20 -- 19:51-53 Verify zero, sum, scaling and composition for bundled maps.

end Lebl.BasicAnalysis2.Chapter08
