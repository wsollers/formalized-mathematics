import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rel
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Appendix A.2.2: functions, their graphs, images and composition. -/

namespace Bruckner.ElementaryRealAnalysis.AppendixA

open Set Function

variable {α β γ δ : Type*}

noncomputable abbrev p969_l24 (x : ℝ) := x ^ 2 + x + 1
noncomputable abbrev QuadraticExample := p969_l24

theorem p969_l26 :
    Function.graph QuadraticExample = Set.range (fun x : ℝ => (x, x ^ 2 + x + 1)) := by
  apply Set.ext
  rintro ⟨x, y⟩
  simp [Function.graph, Set.mem_range, QuadraticExample, p969_l24]
abbrev QuadraticExampleGraph := p969_l26

theorem p969_l31 (f : ℝ → ℝ) (x : ℝ) :
    (f ∘ QuadraticExample) x = f (x ^ 2 + x + 1) := by
  rfl
abbrev EvaluationAtQuadraticArgument := p969_l31

abbrev definition_A_1 (α β : Type*) := α → β
abbrev MapFromTo := definition_A_1

theorem definition_A_1_range (f : MapFromTo α β) (b : β) :
    b ∈ Set.range f ↔ ∃ a : α, f a = b := by
  exact Set.mem_range
abbrev RangeMembership := @definition_A_1_range

theorem p970_l10 : Set.range QuadraticExample = Ici (3 / 4 : ℝ) := by
  ext y
  rw [Set.mem_range, Set.mem_Ici]
  constructor
  · rintro ⟨x, rfl⟩
    change 3 / 4 ≤ x ^ 2 + x + 1
    nlinarith [sq_nonneg (x + 1 / 2)]
  · intro hy
    refine ⟨Real.sqrt (y - 3 / 4) - 1 / 2, ?_⟩
    unfold QuadraticExample p969_l24
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hy)]
abbrev QuadraticExampleRange := p970_l10

theorem p970_l14 (f g : α → β) : Function.graph f = Function.graph g ↔ f = g := by
  exact Function.graph_inj
abbrev GraphDeterminesFunction := @p970_l14

theorem definition_A_2 [Nonempty α] [Nonempty β] (G : SetRel α β) :
    (∃! f : α → β, Function.graph f = G) ↔ ∀ x : α, ∃! y : β, (x, y) ∈ G := by
  exact SetRel.exists_graph_eq_iff G
abbrev FunctionGraphCriterion := @definition_A_2

theorem p970_l23 (f : α → β) (x : α) (y : β) :
    (x, y) ∈ Function.graph f ↔ f x = y := by
  exact Function.mem_graph
abbrev EvaluationAsGraphMembership := @p970_l23

theorem p970_l27 :
    ((-1 / 2, 3 / 4) : ℝ × ℝ) ∈ Function.graph QuadraticExample ∧
    HasDerivAt QuadraticExample 0 (-1 / 2) := by
  constructor
  · rw [p970_l23]
    norm_num [QuadraticExample, p969_l24]
  · have h := ((hasDerivAt_pow 2 (-1 / 2 : ℝ)).add (hasDerivAt_id' _)).add_const (1 : ℝ)
    norm_num at h
    exact h
abbrev HorizontalQuadraticTangent := p970_l27

theorem p971_l7 :
    {x : ℝ | ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 = x} = Ici 0 ∧
      ∀ x ∈ Ici (0 : ℝ), 0 ≤ Real.sqrt x ∧ Real.sqrt x ^ 2 = x := by
  constructor
  · ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact sq_nonneg y
    · intro h
      exact ⟨Real.sqrt x, Real.sqrt_nonneg x, Real.sq_sqrt h⟩
  · exact fun x hx => ⟨Real.sqrt_nonneg x, Real.sq_sqrt hx⟩
abbrev SquareRootNaturalDomain := p971_l7

theorem p971_l16 (f : α → β) (A : Set α) (B : Set β) (h : MapsTo f A B) :
    f '' A ⊆ B := by
  exact Set.mapsTo_iff_image_subset.mp h
abbrev RangeWithinCodomain := @p971_l16

theorem p971_l24 (f : α → β) :
    Injective f ↔ ∀ b ∈ Set.range f, ∃! a, f a = b := by
  constructor
  · intro hf b hb
    exact hf.mem_range_iff_existsUnique.mp hb
  · intro h x y hxy
    exact (h (f y) ⟨y, rfl⟩).unique hxy rfl
abbrev InjectivityByUniqueInputs := @p971_l24

theorem p971_l26 (f : α → β) : Surjective (Set.rangeFactorization f) := by
  exact Set.rangeFactorization_surjective
abbrev SurjectionOntoOwnRange := @p971_l26

theorem p971_l27 (f : α → β) : Surjective f ↔ Set.range f = univ := by
  exact Set.range_eq_univ.symm
abbrev SurjectivityCriterion := @p971_l27

theorem p971_l28 (f : α → β) : Bijective f ↔ Injective f ∧ Surjective f := by
  rfl
abbrev BijectivityCriterion := @p971_l28

theorem p972_l4 (f : α → β) :
    (∃ g : β → α, (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)) ↔ Bijective f := by
  exact Function.bijective_iff_has_inverse.symm
abbrev TwoSidedInverseCriterion := @p972_l4

theorem p972_l13 (E : Set ℝ) (x : ℝ) :
    (x ∈ E → E.indicator (fun _ => (1 : ℝ)) x = 1) ∧
    (x ∉ E → E.indicator (fun _ => (1 : ℝ)) x = 0) := by
  exact ⟨fun h => Set.indicator_of_mem h _, fun h => Set.indicator_of_notMem h _⟩
abbrev CharacteristicFunctionValues := p972_l13

theorem p972_l17 (f : β → γ) (g : α → β) (x : α) : (f ∘ g) x = f (g x) := by
  rfl
abbrev CompositionEvaluation := @p972_l17

theorem p972_l22 (f : β → γ) (g : α → β) (F : Set β) (G : Set α) :
    SetRel.dom (SetRel.comp (G.graphOn g) (F.graphOn f)) = {x ∈ G | g x ∈ F} := by
  ext x
  change (∃ z, ∃ y, (x, y) ∈ G.graphOn g ∧ (y, z) ∈ F.graphOn f) ↔ x ∈ G ∧ g x ∈ F
  constructor
  · rintro ⟨z, y, hg, hf⟩
    have hg' : x ∈ G ∧ g x = y := Set.mem_graphOn.mp hg
    exact ⟨hg'.1, hg'.2.symm ▸ (show y ∈ F from (Set.mem_graphOn.mp hf).1)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨f (g x), g x, Set.mem_graphOn.mpr ⟨hx, rfl⟩, Set.mem_graphOn.mpr ⟨hy, rfl⟩⟩
abbrev DomainOfRestrictedComposition := @p972_l22

theorem p974_l24 (f : α → β) (E : Set α) (y : β) :
    y ∈ f '' E ↔ ∃ x ∈ E, f x = y := by
  exact Set.mem_image f E y
abbrev ImageMembership := @p974_l24

theorem exercise_A_2_5_a :
    ∃ (f : ℝ → ℝ) (A B : Set ℝ), f '' (A ∩ B) ≠ f '' A ∩ f '' B := by
  refine ⟨fun _ => 0, {0}, {1}, ?_⟩
  intro h
  have hx : (0 : ℝ) ∈ (fun _ : ℝ => (0 : ℝ)) '' ({0} ∩ {1}) := by
    rw [h]
    exact ⟨⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩⟩
  obtain ⟨x, ⟨h₀, h₁⟩, _⟩ := hx
  exact zero_ne_one ((Set.mem_singleton_iff.mp h₀).symm.trans (Set.mem_singleton_iff.mp h₁))
abbrev ImageIntersectionCounterexample := exercise_A_2_5_a

theorem exercise_A_2_5_b (f : α → β) (A B : Set α) :
    f '' (A ∪ B) = f '' A ∪ f '' B := by
  exact Set.image_union f A B
abbrev ImageOfUnion := @exercise_A_2_5_b

theorem exercise_A_2_5_c :
    ∃ f : ℝ → ℝ, f '' Icc (0 : ℝ) 1 = {1, 2} := by
  classical
  refine ⟨fun x => if x = 0 then 1 else 2, ?_⟩
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    by_cases h : x = 0 <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
abbrev TwoPointImageOfUnitInterval := exercise_A_2_5_c

theorem exercise_A_2_6_a (f : α → β) :
    Injective f ↔ ∀ A B : Set α, f '' (A ∩ B) = f '' A ∩ f '' B := by
  constructor
  · exact fun h _ _ => Set.image_inter h
  · intro h x y hxy
    have hm : f x ∈ f '' ({x} ∩ {y}) := by
      rw [h]
      exact ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, hxy.symm⟩⟩
    obtain ⟨z, ⟨hx, hy⟩, _⟩ := hm
    exact (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)
abbrev InjectivityByImageIntersection := @exercise_A_2_6_a

theorem exercise_A_2_6_b (f : α → β) :
    Injective f ↔ ∀ A B : Set α, A ∩ B = ∅ → f '' A ∩ f '' B = ∅ := by
  constructor
  · intro hf A B h
    rw [← Set.image_inter hf, h, Set.image_empty]
  · intro h x y hxy
    by_contra hne
    have he : ({x} : Set α) ∩ {y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hx, hy⟩
      exact hne ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy))
    have hm : f x ∈ f '' {x} ∩ f '' {y} := ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, hxy.symm⟩⟩
    rw [h _ _ he] at hm
    exact Set.notMem_empty _ hm
abbrev InjectivityByDisjointImages := @exercise_A_2_6_b

theorem p975_l5 (f : α → β) (E : Set β) :
    f ⁻¹' E = {x | ∃ y ∈ E, f x = y} := by
  ext x
  exact ⟨fun h => ⟨f x, h, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩
abbrev PreimageWithoutInverse := @p975_l5

theorem exercise_A_2_7_a (f : α → β) (E : Set β) : f '' (f ⁻¹' E) ⊆ E := by
  exact Set.image_preimage_subset f E
abbrev ImageOfPreimageInclusion := @exercise_A_2_7_a

theorem exercise_A_2_7_b (f : α → β) (E : Set α) : E ⊆ f ⁻¹' (f '' E) := by
  exact Set.subset_preimage_image f E
abbrev PreimageOfImageInclusion := @exercise_A_2_7_b

theorem exercise_A_2_7_c (f : α → β) (A B : Set β) :
    f ⁻¹' (A ∪ B) = f ⁻¹' A ∪ f ⁻¹' B ∧ f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B := by
  exact ⟨Set.preimage_union, Set.preimage_inter⟩
abbrev PreimagesPreserveUnionAndIntersection := @exercise_A_2_7_c

theorem exercise_A_2_7_d (f : α → β) :
    Injective f ↔ ∀ b, (f ⁻¹' {b}).Subsingleton := by
  constructor
  · intro h b x hx y hy
    exact h ((show f x = b from hx).trans (show f y = b from hy).symm)
  · intro h x y hxy
    exact h (f y) (show x ∈ f ⁻¹' {f y} from hxy) (show y ∈ f ⁻¹' {f y} from rfl)
abbrev InjectivityBySingletonFibres := @exercise_A_2_7_d

theorem exercise_A_2_7_e (f : α → β) :
    Surjective f ↔ ∀ E : Set β, f '' (f ⁻¹' E) = E := by
  constructor
  · exact fun h E => Set.image_preimage_eq E h
  · intro h b
    have hb : b ∈ f '' (f ⁻¹' {b}) := by rw [h]; exact rfl
    obtain ⟨a, _, ha⟩ := hb
    exact ⟨a, ha⟩
abbrev SurjectivityByImageOfPreimage := @exercise_A_2_7_e

theorem exercise_A_2_8_a : ∃ f g : ℝ → ℝ, f ∘ g ≠ g ∘ f := by
  refine ⟨fun x => x + 1, fun x => 2 * x, ?_⟩
  intro h
  have := congrFun h 0
  norm_num [Function.comp] at this
abbrev NoncommutingFunctions := exercise_A_2_8_a

theorem p972_l25 : ¬ ∀ f g : ℝ → ℝ, f ∘ g = g ∘ f := by
  obtain ⟨f, g, h⟩ := exercise_A_2_8_a
  exact fun hcomm => h (hcomm f g)
abbrev CompositionIsNotCommutative := p972_l25

theorem exercise_A_2_8_b : ∃ f g : ℝ → ℝ, f ≠ g ∧ f ∘ g = g ∘ f := by
  refine ⟨fun x => x + 1, fun x => x + 2, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · funext x
    exact add_right_comm x 2 1
abbrev CommutingTranslations := exercise_A_2_8_b

theorem exercise_A_2_8_c (f : γ → δ) (g : β → γ) (h : α → β) :
    (f ∘ g) ∘ h = f ∘ (g ∘ h) := by
  exact Function.comp_assoc f g h
abbrev AssociativeComposition := @exercise_A_2_8_c

theorem exercise_A_2_8_d :
    (id : ℝ → ℝ) ∘ id = id ∧
    (∀ c : ℝ, (fun _ : ℝ => c) ∘ (fun _ : ℝ => c) = fun _ : ℝ => c) ∧
    (fun x : ℝ => |x|) ∘ (fun x : ℝ => |x|) = fun x : ℝ => |x| := by
  exact ⟨rfl, fun _ => rfl, funext abs_abs⟩
abbrev IdempotentFunctions := exercise_A_2_8_d

end Bruckner.ElementaryRealAnalysis.AppendixA
