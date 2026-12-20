import Kinsey.TopologyOfSurfaces.Chapter01.Equivalence
import Kinsey.TopologyOfSurfaces.Chapter02.Relative

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Function
open scoped Topology
noncomputable section

variable {D R S : Type*}

theorem p025_l33 (f : D → R) :
    (∀ x, ∃! y, f x = y) ∧ Surjective (rangeFactorization f) :=
  ⟨fun x => ⟨f x, rfl, fun _ h => h.symm⟩, rangeFactorization_surjective⟩
abbrev FunctionAndActualRange := @p025_l33

def double (x : ℝ) := 2*x

theorem figure_2_10 (x y : ℝ) : double y - double x = 2 * (y - x) := by
  unfold double; ring
abbrev ConstantSlopeTwo := figure_2_10

theorem figure_2_11 : double 0 = 0 ∧ double 1 = 2 ∧ double (-2) = -4 ∧
    double '' Icc 0 1 = Icc 0 2 ∧ Bijective double ∧
    ∀ x y, dist (double x) (double y) = 2 * dist x y := by
  refine ⟨by norm_num [double], by norm_num [double], by norm_num [double], ?_, ⟨?_,?_⟩, ?_⟩
  · ext y
    constructor
    · rintro ⟨x,⟨a,b⟩,rfl⟩; unfold double; constructor <;> linarith
    · rintro ⟨a,b⟩; exact ⟨y/2,⟨by linarith,by linarith⟩,by unfold double; ring⟩
  · intro x y h; unfold double at h; linarith
  · exact fun y => ⟨y/2,by unfold double; ring⟩
  · intro x y; rw [Real.dist_eq, Real.dist_eq, figure_2_10, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
abbrev DilationAction := figure_2_11

theorem figure_2_12 : range (abs : ℝ → ℝ) = Ici 0 ∧
    (∀ x y : ℝ, |x| = |y| ↔ x = y ∨ x = -y) ∧
    |(-2 : ℝ)| = 2 ∧ |(0 : ℝ)| = 0 ∧ |(1 : ℝ)| = 1 := by
  refine ⟨?_,fun _ _ => abs_eq_abs, by norm_num,by norm_num,by norm_num⟩
  ext x
  exact ⟨fun ⟨y,h⟩ => h ▸ abs_nonneg y, fun h => ⟨x,abs_of_nonneg h⟩⟩
abbrev AbsoluteValueFold := figure_2_12

theorem p026_l12 : Bijective (fun x : ℝ => x + 3) ∧ ∀ x : ℝ, (x + 3) - x = 3 :=
  ⟨⟨fun _ _ h => add_right_cancel h,fun y => ⟨y-3,sub_add_cancel _ _⟩⟩,fun x => by ring⟩
abbrev TranslationByThree := p026_l12

abbrev XY := ℝ × ℝ
def square : Set XY := Icc 0 1 ×ˢ Icc 0 1
def scaleXY (p : XY) : XY := (2*p.1,3*p.2)
def turnXY (p : XY) : XY := (-p.1,-p.2)

theorem exercise_2_24_1 :
    (∀ t, scaleXY (t,0) = (2*t,0) ∧ scaleXY (0,t) = (0,3*t) ∧
      scaleXY (t,t) = (2*t,3*t)) ∧ scaleXY '' square = Icc 0 2 ×ˢ Icc 0 3 := by
  refine ⟨by simp [scaleXY], ?_⟩
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩
    simp only [scaleXY, Prod.mk.injEq] at h
    dsimp at a b c d
    exact ⟨⟨by linarith [h.1],by linarith [h.1]⟩,⟨by linarith [h.2],by linarith [h.2]⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    dsimp at a b c d
    refine ⟨(x/2,y/3), ?_, ?_⟩
    · simp only [square,mem_prod,mem_Icc]; constructor <;> constructor <;> linarith
    · simp only [scaleXY,Prod.mk.injEq]; constructor <;> ring
abbrev StretchAxesDiagonalSquare := exercise_2_24_1

theorem exercise_2_24_2 :
    (∀ t, turnXY (t,0) = (-t,0) ∧ turnXY (0,t) = (0,-t) ∧
      turnXY (t,t) = (-t,-t)) ∧ turnXY '' square = Icc (-1) 0 ×ˢ Icc (-1) 0 := by
  refine ⟨by simp [turnXY], ?_⟩
  ext ⟨x,y⟩
  simp only [mem_image, Prod.exists, square, mem_prod, mem_Icc, turnXY, Prod.mk.injEq]
  constructor
  · rintro ⟨u,v,⟨⟨a,b⟩,⟨c,d⟩⟩,e,f⟩; constructor <;> constructor <;> linarith
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine ⟨-x,-y,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,neg_neg _,neg_neg _⟩ <;> linarith
abbrev HalfTurnAxesDiagonalSquare := exercise_2_24_2

theorem exercise_2_24_3 :
    (∀ t : ℝ, Prod.swap (t,(0:ℝ)) = (0,t) ∧ Prod.swap ((0:ℝ),t) = (t,0) ∧
      Prod.swap (t,t) = (t,t)) ∧ Prod.swap '' square = square := by
  refine ⟨fun _ => ⟨rfl,rfl,rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p,h,rfl⟩; exact ⟨h.2,h.1⟩
  · exact fun p hp => ⟨p.swap,⟨hp.2,hp.1⟩,rfl⟩
abbrev SwapAxesDiagonalSquare := exercise_2_24_3

abbrev p027_l06 (f : D → R) (A : Set R) := f ⁻¹' A
abbrev InverseImage := @p027_l06

abbrev p029_l07 (g : R → S) (f : D → R) := g ∘ f
abbrev Composite := @p029_l07

abbrev p029_l10 (D : Type*) := @id D
abbrev IdentityMap := p029_l10

def definition_2_18 (f : D → R) := ∃ g, LeftInverse g f ∧ RightInverse g f
abbrev HasTwoSidedInverse := @definition_2_18

theorem p029_l21 (f : D → R) :
    Injective f ↔ ∀ y ∈ range f, ∃! x, f x = y := by
  constructor
  · rintro h _ ⟨x,rfl⟩; exact ⟨x,rfl,fun _ k => h k⟩
  · intro h x y e; exact (h _ (mem_range_self y)).unique e rfl
abbrev SingleValuedOnRange := @p029_l21

theorem p029_l24 (f : D → R) : definition_2_18 f ↔ Injective f ∧ Surjective f :=
  bijective_iff_has_inverse.symm
abbrev InvertibleIffBijective := @p029_l24

section
variable [TopologicalSpace D] [TopologicalSpace R] [TopologicalSpace S]

theorem definition_2_15 (f : D → R) :
    Continuous f ↔ ∀ A, IsOpen A → IsOpen (f ⁻¹' A) := continuous_def
abbrev OpenInverseImageCriterion := @definition_2_15

theorem p027_l16 (f : D → R) (x : D) : ContinuousAt f x ↔ Filter.Tendsto f (𝓝 x) (𝓝 (f x)) :=
  Iff.rfl
abbrev ContinuityAtPoint := @p027_l16

theorem theorem_2_16 (f : D → R) :
    Continuous f ↔ ∀ B : Set D, ∀ x ∈ closure B, f x ∈ closure (f '' B) := by
  rw [continuous_iff_image_closure_subset_closure_image]
  exact ⟨fun h B x hx => h B ⟨x,hx,rfl⟩, fun h B _ ⟨x,hx,e⟩ => e ▸ h B x hx⟩
abbrev ClosureCriterion := @theorem_2_16

theorem p028_l34 {f g : D → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (f + g) ∧ Continuous (f - g) ∧ Continuous (f * g) ∧
    ((∀ x, g x ≠ 0) → Continuous (f / g)) :=
  ⟨hf.add hg,hf.sub hg,hf.mul hg,fun h => hf.div hg h⟩
abbrev ArithmeticOfContinuousMaps := @p028_l34

theorem exercise_2_25 {f : D → R} {g : R → S} (hf : Continuous f) (hg : Continuous g) :
    Continuous (g ∘ f) := hg.comp hf
abbrev ContinuousComposition := @exercise_2_25

theorem definition_2_19 (f : D → R) :
    IsHomeomorph f ↔ Continuous f ∧ ∃ g, LeftInverse g f ∧ RightInverse g f ∧ Continuous g :=
  isHomeomorph_iff_exists_inverse
abbrev HomeomorphismCriterion := @definition_2_19

end

theorem theorem_2_17 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x : X) :
    ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃y⦄, dist y x < δ → dist (f y) (f x) < ε :=
  Metric.continuousAt_iff
abbrev EpsilonDeltaCriterion := @theorem_2_17

theorem theorem_2_20 {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] :
    Equivalence (fun i j => Nonempty (X i ≃ₜ X j)) := Chapter01.p010_l15 X
abbrev EquivalenceOfSpaces := @theorem_2_20

def definition_2_22 {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (P : ι → Prop) :=
  ∀ i j, (X i ≃ₜ X j) → P i → P j
abbrev InvariantProperty := @definition_2_22

theorem p031_l07 {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (P : ι → Prop) :
    definition_2_22 X P ↔ Chapter01.p011_l04 X P :=
  ⟨fun h i j e => ⟨h i j e,h j i e.symm⟩,fun h i j e => (h i j e).mp⟩
abbrev InvarianceInEitherDirection := @p031_l07

end
end Kinsey.TopologyOfSurfaces.Chapter02
