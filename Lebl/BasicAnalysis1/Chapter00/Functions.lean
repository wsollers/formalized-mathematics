import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Topology.ContinuousMap.Basic

/-! §0.3.3. A type is a whole domain or codomain; a subset is a `Set`
on that type. The graph characterization also works for empty types. -/

namespace Lebl.BasicAnalysis1.Chapter00

noncomputable section

open Set Function Real MeasureTheory

variable {α β γ ι : Type*}

theorem p014_l09 :
    ∃ f : ↥({0, 1, 2} : Set ℕ) → ↥({0, 2} : Set ℕ),
      (f ⟨0, by simp⟩).val = 2 ∧ (f ⟨1, by simp⟩).val = 2 ∧
      (f ⟨2, by simp⟩).val = 0 := by
  refine ⟨fun x => if x.val = 2 then ⟨0, by simp⟩ else ⟨2, by simp⟩, ?_⟩
  simp

abbrev ThreeToTwoTable := p014_l09

theorem p014_l12 : (fun x : ℝ => x ^ 2) = (fun x => x * x) :=
  funext fun _ => pow_two _

abbrev DifferentFormulasSameMap := p014_l12

theorem p014_l13 {Code : Type*} [Countable Code] (eval : Code → ℝ → ℝ) :
    ¬ {r : ℝ | (fun _ : ℝ => r) ∉ range eval}.Countable := by
  intro h
  apply Set.not_countable_univ (α := ℝ)
  apply (h.union (countable_range (fun c => eval c 0))).mono
  intro r _
  by_cases hr : (fun _ : ℝ => r) ∈ range eval
  · obtain ⟨c, hc⟩ := hr
    exact Or.inr ⟨c, congrFun hc 0⟩
  · exact Or.inl hr

abbrev CountableSyntaxMissesUncountablyManyMaps := @p014_l13

abbrev definition_0_3_10 (A : Set α) (B : Set β) := A ×ˢ B

abbrev CartesianProduct := @definition_0_3_10

theorem p014_l21 (a b : α) (c d : β) :
    ({a, b} : Set α) ×ˢ ({c, d} : Set β) = {(a, c), (a, d), (b, c), (b, d)} := by
  ext ⟨x, y⟩
  simp only [mem_prod, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  tauto

abbrev ProductOfTwoPairs := @p014_l21

theorem p014_l26 :
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    (∀ x y : ℝ, (x, y) ∈ Q ↔ (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1)) ∧
    (0, 0) ∈ Q ∧ (0, 1) ∈ Q ∧ (1, 0) ∈ Q ∧ (1, 1) ∈ Q := by simp [and_assoc, and_left_comm, and_comm]

abbrev UnitSquareWithVertices := p014_l26

abbrev p014_l27 (A : Set α) := A ×ˢ A

abbrev CartesianSquare := @p014_l27

abbrev p014_l28 := ℝ × ℝ

abbrev RealCoordinatePlane := p014_l28

theorem definition_0_3_11 (G : Set (α × β)) :
    (∀ x : α, ∃! y : β, (x, y) ∈ G) ↔ ∃! f : α → β, G = univ.graphOn f := by
  constructor
  · intro h
    choose f hf using fun x => (h x).exists
    have hg : G = univ.graphOn f := by
      ext ⟨x, y⟩
      simp only [mem_graphOn, mem_univ, true_and]
      exact ⟨fun hy => (h x).unique (hf x) hy, fun e => e ▸ hf x⟩
    refine ⟨f, hg, ?_⟩
    intro g eg
    exact funext fun x => (h x).unique (by rw [eg]; simp) (hf x)
  · rintro ⟨f, rfl, _⟩ x
    exact ⟨f x, by simp, fun y hy => (mem_graphOn.mp hy).2.symm⟩

abbrev TotalSingleValuedGraph := @definition_0_3_11

theorem p014_l32 (f : α → β) :
    Prod.fst '' (univ.graphOn f) = univ ∧ Prod.snd '' (univ.graphOn f) = range f :=
  ⟨image_fst_graphOn f univ, by rw [image_snd_graphOn, image_univ]⟩

abbrev GraphDomainAndRange := @p014_l32

theorem p014_l35 : range (fun _ : Unit => false) ⊂ (univ : Set Bool) := by
  apply (ssubset_iff_of_subset (subset_univ _)).mpr
  exact ⟨true, mem_univ _, by simp⟩

abbrev RangeCanMissCodomainPoints := p014_l35

abbrev example_0_3_12 := ℝ → ℝ

abbrev RealScalarMaps := example_0_3_12

def example_0_3_12_deriv (f : {g : ℝ → ℝ // Differentiable ℝ g}) : ℝ → ℝ :=
  deriv f.val

abbrev DerivativeOperator := example_0_3_12_deriv

def example_0_3_12_laplace (f : ℝ → ℝ) :
    {s : ℝ // IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ici 0)} → ℝ :=
  fun s => ∫ t in Ici (0 : ℝ), Real.exp (-s.val * t) * f t

abbrev RealLaplaceTransform := example_0_3_12_laplace

def example_0_3_12_integral (g : C(Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, g (Set.projIcc 0 1 zero_le_one x)

abbrev UnitIntervalFunctional := example_0_3_12_integral

theorem definition_0_3_13 (f : α → β) (C : Set α) (D : Set β) (x : α) (y : β) :
    (y ∈ f '' C ↔ ∃ a ∈ C, f a = y) ∧ (x ∈ f ⁻¹' D ↔ f x ∈ D) :=
  ⟨Iff.rfl, Iff.rfl⟩

abbrev DirectAndInverseMembership := @definition_0_3_13

-- In Figure 3 the four inputs are one-based and the outputs alphabetical.
-- Use indices 0,1,2,3 in each column, preserving those orders.
def figureThree (i : Fin 4) : Fin 4 :=
  if i = 1 then 3 else if i = 2 then 2 else 1

theorem p015_l12 :
    figureThree '' {0, 1, 2, 3} = {1, 2, 3} ∧
    figureThree '' {0, 1, 3} = {1, 3} ∧ figureThree '' {0} = {1} ∧
    figureThree ⁻¹' {0, 1, 2} = {0, 2, 3} ∧ figureThree ⁻¹' {0} = ∅ ∧
    figureThree ⁻¹' {1} = {0, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [image_insert_eq, figureThree]

abbrev FourPointImageTable := p015_l12

theorem p015_l26 (f : α → β) : range f = f '' univ := image_univ.symm

abbrev RangeIsWholeDomainImage := @p015_l26

theorem example_0_3_14 :
    let f := fun x : ℝ => sin (π * x)
    f '' Icc 0 (1 / 2) = Icc 0 1 ∧ f ⁻¹' {0} = range (fun z : ℤ => (z : ℝ)) := by
  intro f
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      refine ⟨sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx) ?_, sin_le_one _⟩
      exact mul_le_of_le_one_right pi_pos.le (by linarith)
    · rintro y ⟨hy, hy'⟩
      refine ⟨arcsin y / π, ⟨div_nonneg (arcsin_nonneg.mpr hy) pi_pos.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ pi_pos]
        linarith [arcsin_le_pi_div_two y]
      · change sin (π * (arcsin y / π)) = y
        rw [mul_div_cancel₀ _ pi_ne_zero, sin_arcsin (by linarith : -1 ≤ y) hy']
  · ext x
    change sin (π * x) = 0 ↔ ∃ z : ℤ, (z : ℝ) = x
    rw [sin_eq_zero_iff, mul_comm π x]
    exact exists_congr fun z => mul_left_inj' pi_ne_zero

abbrev ScaledSineImageAndZeros := example_0_3_14

theorem exercise_0_3_3 (f : α → β) (C D : Set β) :
    f ⁻¹' (C ∩ D) = f ⁻¹' C ∩ f ⁻¹' D ∧ f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ :=
  ⟨preimage_inter, preimage_compl⟩

abbrev InverseImagesOfIntersectionAndComplement := @exercise_0_3_3

theorem proposition_0_3_15 (f : α → β) (C D : Set β) :
    f ⁻¹' (C ∪ D) = f ⁻¹' C ∪ f ⁻¹' D ∧
    f ⁻¹' (C ∩ D) = f ⁻¹' C ∩ f ⁻¹' D ∧ f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ :=
  ⟨preimage_union, exercise_0_3_3 f C D⟩

abbrev InverseImageLaws := @proposition_0_3_15

theorem exercise_0_3_4_a (f : α → β) (C D : Set α) :
    f '' (C ∪ D) = f '' C ∪ f '' D ∧ f '' (C ∩ D) ⊆ f '' C ∩ f '' D :=
  ⟨image_union f C D, image_inter_subset f C D⟩

abbrev ImageOfUnionAndIntersection := @exercise_0_3_4_a

theorem proposition_0_3_16 (f : α → β) (C D : Set α) :
    f '' (C ∪ D) = f '' C ∪ f '' D ∧ f '' (C ∩ D) ⊆ f '' C ∩ f '' D :=
  exercise_0_3_4_a f C D

abbrev DirectImageLaws := @proposition_0_3_16

theorem exercise_0_3_4_b :
    ∃ (f : Bool → Unit) (C D : Set Bool), f '' (C ∩ D) ⊂ f '' C ∩ f '' D := by
  refine ⟨fun _ => (), {true}, {false}, (ssubset_iff_of_subset (image_inter_subset _ _ _)).mpr ?_⟩
  exact ⟨(), ⟨⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩, by simp⟩

abbrev ImageIntersectionCanBeProper := exercise_0_3_4_b

theorem definition_0_3_17 (f : α → β) :
    (Injective f ↔ ∀ y, f ⁻¹' {y} = ∅ ∨ ∃ x, f ⁻¹' {y} = {x}) ∧
    (Surjective f ↔ range f = univ) ∧ (Bijective f ↔ Injective f ∧ Surjective f) := by
  refine ⟨?_, range_eq_univ.symm, Iff.rfl⟩
  constructor
  · intro hf y
    by_cases h : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := h
      exact Or.inr ⟨x, Set.ext fun _ => hf.eq_iff⟩
    · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx⟩)
  · intro h x z hx
    have hx' : x ∈ f ⁻¹' {f z} := hx
    have hz : z ∈ f ⁻¹' {f z} := rfl
    rcases h (f z) with he | ⟨w, he⟩
    · rw [he] at hx'
      exact False.elim hx'
    · rw [he] at hx' hz
      exact (mem_singleton_iff.mp hx').trans (mem_singleton_iff.mp hz).symm

abbrev FibersRangeAndBijectivity := @definition_0_3_17

theorem p016_l03 (f : α → β) (hf : Bijective f) :
    (∀ y, ∃! x, f x = y) ∧ ∃ g : β → α, LeftInverse g f ∧ RightInverse g f :=
  ⟨(bijective_iff_existsUnique f).mp hf, bijective_iff_has_inverse.mp hf⟩

abbrev UniqueFiberAndInverse := @p016_l03

def realCubeRoot (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ ((3 : ℝ)⁻¹) else -((-y) ^ ((3 : ℝ)⁻¹))

theorem p016_l06 :
    Bijective (fun x : ℝ => x ^ 3) ∧
    LeftInverse realCubeRoot (fun x : ℝ => x ^ 3) ∧
    RightInverse realCubeRoot (fun x : ℝ => x ^ 3) := by
  have inj : Injective (fun x : ℝ => x ^ 3) :=
    (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_injective
  have right (y : ℝ) : realCubeRoot y ^ 3 = y := by
    unfold realCubeRoot
    split <;> rename_i h
    · simpa using Real.rpow_inv_natCast_pow h (by decide : (3 : ℕ) ≠ 0)
    · have he := Real.rpow_inv_natCast_pow (neg_nonneg.mpr (not_le.mp h).le)
        (by decide : (3 : ℕ) ≠ 0)
      rw [(show Odd (3 : ℕ) from ⟨1, rfl⟩).neg_pow]
      simpa using congrArg Neg.neg he
  exact ⟨⟨inj, fun y => ⟨_, right y⟩⟩, fun x => inj (right (x ^ 3)), right⟩

abbrev SignedCubeRootInverse := p016_l06

abbrev definition_0_3_18 (f : α → β) (g : β → γ) := g ∘ f

abbrev ComposeInApplicationOrder := @definition_0_3_18

theorem p016_l12 (x : ℝ) : (sin ∘ (fun t : ℝ => t ^ 3)) x = sin (x ^ 3) := rfl

abbrev SineAfterCube := p016_l12

theorem p016_l13 (f : α → β) (g : β → γ) :
    (Injective f → Injective g → Injective (g ∘ f)) ∧
    (Surjective f → Surjective g → Surjective (g ∘ f)) ∧
    (Bijective f → Bijective g → Bijective (g ∘ f)) :=
  ⟨fun hf hg => hg.comp hf, fun hf hg => hg.comp hf, fun hf hg => hg.comp hf⟩

abbrev CompositionPreservesMapProperties := @p016_l13

theorem exercise_0_3_10_a (f : α → β) (g : β → γ) (h : Injective (g ∘ f)) : Injective f :=
  fun _ _ e => h (congrArg g e)

abbrev InjectiveFirstFactor := @exercise_0_3_10_a

theorem exercise_0_3_10_b (f : α → β) (g : β → γ) (h : Surjective (g ∘ f)) : Surjective g := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨f x, hx⟩

abbrev SurjectiveLastFactor := @exercise_0_3_10_b

theorem exercise_0_3_10_c :
    ∃ (f : Unit → Bool) (g : Bool → Unit), Bijective (g ∘ f) ∧ ¬Bijective f ∧ ¬Bijective g := by
  refine ⟨fun _ => false, fun _ => (), ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟩
    exact ⟨(), rfl⟩
  · intro h
    obtain ⟨_, he⟩ := h.2 true
    contradiction
  · intro h
    have he : false = true := h.1 rfl
    contradiction

abbrev BijectiveCompositeWithNeitherFactorBijective := exercise_0_3_10_c

theorem exercise_0_3_27 (f : α → β) (C : ι → Set α) (D : ι → Set β) :
    (f ⁻¹' (⋃ i, D i) = (⋃ i, f ⁻¹' D i)) ∧
    (f ⁻¹' (⋂ i, D i) = (⋂ i, f ⁻¹' D i)) ∧
    (f '' (⋃ i, C i) = (⋃ i, f '' C i)) ∧
    (f '' (⋂ i, C i) ⊆ ⋂ i, f '' C i) :=
  ⟨preimage_iUnion, preimage_iInter, image_iUnion, image_iInter_subset C f⟩

abbrev IndexedImageAndPreimageLaws := @exercise_0_3_27

end

end Lebl.BasicAnalysis1.Chapter00
