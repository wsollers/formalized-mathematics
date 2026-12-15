import Bartle.RealAnalysis.Chapter01.Graphs
import Mathlib.Data.Set.Restrict
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp

/-! §1.1. Horizontal fibers, transposition, composition and restricted domains. -/

namespace Bartle.RealAnalysis.Chapter01

open Function Set
variable {A B C : Type*} (f : A → B)

theorem definition_1_1_9_a : Injective f ↔ ∀ x y, x ≠ y → f x ≠ f y :=
  ⟨fun h _ _ => h.ne, fun h x y he => Classical.byContradiction fun hn => h x y hn he⟩

theorem definition_1_1_9_b : Surjective f ↔ range f = univ := range_eq_univ.symm

abbrev definition_1_1_9_c := Bijective f

theorem p020_l19 : Injective f ↔
    ∀ b x y, (x,b) ∈ graphOn f univ → (y,b) ∈ graphOn f univ → x = y := by
  simp only [mem_graphOn, mem_univ, true_and]
  exact ⟨fun h _ _ _ hx hy => h (hx.trans hy.symm), fun h _ _ he => h _ _ _ he rfl⟩

theorem p020_l29 : Surjective f ↔ ∀ b, ∃ x, (x,b) ∈ graphOn f univ := by
  simp [Surjective]

noncomputable abbrev frac (x : ℝ) := 2*x/(x-1)
noncomputable abbrev back (y : ℝ) := y/(y-2)

private theorem solve_frac {x y : ℝ} (hx : x ≠ 1) (hy : y ≠ 2) :
    frac x = y ↔ x = back y := by
  rw [frac, back, div_eq_iff (sub_ne_zero.mpr hx), eq_div_iff (sub_ne_zero.mpr hy)]
  constructor <;> intro h <;> nlinarith

private theorem frac_ne {x : ℝ} (hx : x ≠ 1) : frac x ≠ 2 := by
  intro h
  have := (div_eq_iff (sub_ne_zero.mpr hx)).mp h
  linarith

private theorem back_ne {y : ℝ} (hy : y ≠ 2) : back y ≠ 1 := by
  intro h
  have := (div_eq_iff (sub_ne_zero.mpr hy)).mp h
  linarith

theorem example_1_1_10 : BijOn frac {x | x ≠ 1} {y | y ≠ 2} := by
  refine ⟨fun _ hx => frac_ne hx, ?_, fun y hy => ⟨back y, back_ne hy, ?_⟩⟩
  · intro x hx z hz e
    exact ((solve_frac hx (frac_ne hz)).mp e).trans ((solve_frac hz (frac_ne hz)).mp rfl).symm
  · exact (solve_frac (back_ne hy) hy).mpr rfl

theorem p020_l54 :
    definition_1_1_6 (Prod.swap ⁻¹' graphOn f univ) ↔ Bijective f := by
  simp only [definition_1_1_6, mem_preimage, Prod.swap_prod_mk, mem_graphOn, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun x y e => (h (f y)).unique e rfl, fun y => (h y).exists⟩
  · intro h y
    obtain ⟨x,hx⟩ := h.2 y
    exact ⟨x,hx,fun z hz => h.1 (hz.trans hx.symm)⟩

theorem p020_l54_counterexample :
    let G := Prod.swap ⁻¹' graphOn (fun _ : Bool => false) univ
    (false,false) ∈ G ∧ (false,true) ∈ G ∧ (∀ x, (true,x) ∉ G) ∧ ¬definition_1_1_6 G := by
  dsimp only
  refine ⟨by simp, by simp, by simp, fun h => ?_⟩
  exact (by decide : false ≠ true) ((h false).unique (by simp) (by simp))

theorem definition_1_1_11 (hf : Bijective f) :
    graphOn (Equiv.ofBijective f hf).symm univ = Prod.swap ⁻¹' graphOn f univ := by
  let e := Equiv.ofBijective f hf
  ext ⟨b,a⟩
  simp only [mem_graphOn, mem_univ, true_and, mem_preimage, Prod.swap_prod_mk]
  change e.symm b = a ↔ e a = b
  constructor
  · rintro rfl; exact e.apply_symm_apply _
  · rintro rfl; exact e.symm_apply_apply _

theorem p021_l03 (e : A ≃ B) :
    range e.symm = univ ∧ range e = univ ∧ ∀ a b, b = e a ↔ a = e.symm b := by
  refine ⟨e.symm.surjective.range_eq, e.surjective.range_eq, fun a b => ?_⟩
  constructor <;> rintro rfl <;> simp

theorem p021_l08 : MapsTo back {y | y ≠ 2} {x | x ≠ 1} ∧
    InvOn back frac {x | x ≠ 1} {y | y ≠ 2} :=
  ⟨fun _ hy => back_ne hy, fun _ hx => ((solve_frac hx (frac_ne hx)).mp rfl).symm,
    fun _ hy => (solve_frac (back_ne hy) hy).mpr rfl⟩

theorem p021_l20 (e : A ≃ B) (H : Set B) : e ⁻¹' H = e.symm '' H := by
  ext x
  constructor
  · exact fun h => ⟨e x,h,e.symm_apply_apply x⟩
  · rintro ⟨y,h,rfl⟩
    simpa using h

theorem p021_l29 (D : Set B) : range f ⊆ D ↔ ∀ x, f x ∈ D := range_subset_iff

abbrev definition_1_1_12 (g : B → C) := g ∘ f

theorem figure_1_1_8 (g : B → C) :
    range (definition_1_1_12 f g) = g '' range f := range_comp g f

theorem example_1_1_13_a :
    let u := fun x : ℝ => 2*x
    let v := fun x : ℝ => 3*x^2-1
    (∀ x, (v ∘ u) x = 12*x^2-1) ∧ (∀ x, (u ∘ v) x = 6*x^2-2) ∧ v ∘ u ≠ u ∘ v := by
  dsimp only [comp_apply]
  refine ⟨fun x => by ring, fun x => by ring, fun h => ?_⟩
  have := congrFun h 0
  norm_num at this

theorem example_1_1_13_b :
    let u := fun x : ℝ => 1-x^2
    u ⁻¹' Ici 0 = Icc (-1) 1 ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, (Real.sqrt ∘ u) x = √(1-x^2)) ∧
    (∀ x ∈ Ici (0 : ℝ), (u ∘ Real.sqrt) x = 1-x) := by
  refine ⟨?_, fun _ _ => rfl, fun x hx => congrArg (fun t => 1-t) (Real.sq_sqrt hx)⟩
  ext x
  change 0 ≤ 1-x^2 ↔ -1 ≤ x ∧ x ≤ 1
  simpa only [sub_nonneg, one_pow] using (square_bounds (x := x) (by norm_num : (0 : ℝ) ≤ 1))

theorem theorem_1_1_14 (g : B → C) (H : Set C) :
    (g ∘ f) ⁻¹' H = f ⁻¹' (g ⁻¹' H) := rfl

abbrev p022_l36 (S : Set A) := S.restrict f

theorem p022_l41 :
    ¬Injective square ∧ BijOn square (Ici 0) (Ici 0) ∧
    graphOn Real.sqrt (Ici 0) = Prod.swap ⁻¹' graphOn square (Ici 0) := by
  have h : LeftInvOn Real.sqrt square (Ici 0) := fun _ hx => Real.sqrt_sq hx
  refine ⟨fun hi => (by norm_num : (-1 : ℝ) ≠ 1) (hi (by norm_num [square])),
    ⟨fun x _ => show 0 ≤ x^2 from sq_nonneg x,h.injOn,fun y hy => ⟨√y,Real.sqrt_nonneg _,Real.sq_sqrt hy⟩⟩, ?_⟩
  ext ⟨x,y⟩
  simp only [mem_graphOn, mem_preimage, Prod.swap_prod_mk, mem_Ici]
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt hx⟩
  · rintro ⟨hy,rfl⟩
    exact ⟨sq_nonneg _,Real.sqrt_sq hy⟩

open Real in
theorem p022_l52 :
    ¬Injective sin ∧ ¬Injective cos ∧
    BijOn sin (Icc (-(π/2)) (π/2)) (Icc (-1) 1) ∧
    InvOn arcsin sin (Icc (-(π/2)) (π/2)) (Icc (-1) 1) ∧
    BijOn cos (Icc 0 π) (Icc (-1) 1) ∧ InvOn arccos cos (Icc 0 π) (Icc (-1) 1) := by
  refine ⟨fun h => pi_pos.ne' (h (sin_pi.trans sin_zero.symm)), ?_,
    sinPartialEquiv.bijOn, ⟨fun _ hx => arcsin_sin' hx, fun _ hy => sin_arcsin' hy⟩,
    cosPartialEquiv.bijOn, ⟨fun _ hx => arccos_cos hx.1 hx.2, fun _ hy => cos_arccos hy.1 hy.2⟩⟩
  intro h
  have := h (cos_two_pi.trans cos_zero.symm)
  linarith [pi_pos]

abbrev Injection := @definition_1_1_9_a
abbrev Surjection := @definition_1_1_9_b
abbrev Bijection := @definition_1_1_9_c
abbrev FirstHorizontalTest := @p020_l19
abbrev SecondHorizontalTest := @p020_l29
abbrev FractionalBijection := @example_1_1_10
abbrev TransposeCriterion := @p020_l54
abbrev ConstantTranspose := @p020_l54_counterexample
abbrev InverseGraph := @definition_1_1_11
abbrev InverseCorrespondence := @p021_l03
abbrev FractionalInverse := @p021_l08
abbrev InverseDirectImage := @p021_l20
abbrev CompositionDomain := @p021_l29
abbrev Composite := @definition_1_1_12
abbrev CompositeRange := @figure_1_1_8
abbrev CompositionOrder := @example_1_1_13_a
abbrev SquareRootCompositions := @example_1_1_13_b
abbrev ReversePreimages := @theorem_1_1_14
abbrev DomainRestriction := @p022_l36
abbrev NonnegativeSquareInverse := @p022_l41
abbrev TrigonometricBranches := @p022_l52

end Bartle.RealAnalysis.Chapter01
