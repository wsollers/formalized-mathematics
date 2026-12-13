import Bruckner.ElementaryRealAnalysis.Chapter11.Maps
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! §11.5, PDF 688–690. The exponential map never hits the origin.
The angular seam is counted once on a half-open interval and twice on
a closed one. The two interpretations of “between” are distinguished below. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set
open scoped Real

private theorem planeExt {p q : Rn 2} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private def asComplex (p : Rn 2) : ℂ := ⟨p 0, p 1⟩

private theorem asComplex_injective : Function.Injective asComplex := by
  intro p q h
  exact planeExt (congrArg Complex.re h) (congrArg Complex.im h)

def p688_l43 (p : Rn 2) : Rn 2 :=
  !₂[Real.exp (p 0) * Real.cos (p 1), Real.exp (p 0) * Real.sin (p 1)]

abbrev ExponentialPolarMapping := p688_l43

private theorem expRadius (p : Rn 2) : ‖p688_l43 p‖ = Real.exp (p 0) :=
  (example_11_26 (Real.exp (p 0)) (p 1)).2.2.2 (Real.exp_pos _).le

theorem example_11_28 (x y : ℝ) :
    let q := p688_l43 !₂[x, y]
    q 0 = Real.exp x * Real.cos y ∧ q 1 = Real.exp x * Real.sin y ∧
    q 0 ^ 2 + q 1 ^ 2 = Real.exp (2 * x) ∧ q 1 * Real.cos y = q 0 * Real.sin y := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have h := EuclideanSpace.real_norm_sq_eq (p688_l43 !₂[x, y])
    rw [expRadius, Fin.sum_univ_two] at h
    rw [← h, two_mul, Real.exp_add, sq] <;> rfl
  · change Real.exp x * Real.sin y * Real.cos y = Real.exp x * Real.cos y * Real.sin y
    ring

abbrev ExponentialPolarComponentIdentities := example_11_28

theorem p688_l45 (x : ℝ) :
    range (fun y : ℝ => p688_l43 !₂[x, y]) = Metric.sphere 0 (Real.exp x) := by
  ext p
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨y, rfl⟩
    exact expRadius !₂[x, y]
  · intro hp
    let z := asComplex p
    have hz : ‖z‖ = Real.exp x := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, ← hp, example_11_25, Fin.sum_univ_two] <;> rfl
    refine ⟨z.arg, planeExt ?_ ?_⟩
    · change Real.exp x * Real.cos z.arg = z.re
      rw [← hz, Complex.norm_mul_cos_arg]
    · change Real.exp x * Real.sin z.arg = z.im
      rw [← hz, Complex.norm_mul_sin_arg]

abbrev VerticalLineCoversExponentialCircle := p688_l45

theorem p688_l46 (x a : ℝ) :
    BijOn (fun y : ℝ => p688_l43 !₂[x, y]) (Ico a (a + 2 * π))
      (Metric.sphere 0 (Real.exp x)) ∧
    Function.Periodic (fun y : ℝ => p688_l43 !₂[x, y]) (2 * π) := by
  have hp : Function.Periodic (fun y : ℝ => p688_l43 !₂[x, y]) (2 * π) := by
    intro y
    change (!₂[Real.exp x * Real.cos (y + 2 * π), Real.exp x * Real.sin (y + 2 * π)] : Rn 2) =
      !₂[Real.exp x * Real.cos y, Real.exp x * Real.sin y]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨⟨?_, ?_, ?_⟩, hp⟩
  · intro y _
    exact mem_sphere_zero_iff_norm.mpr (expRadius !₂[x, y])
  · intro u hu v hv h
    have hc : Real.cos u = Real.cos v :=
      mul_left_cancel₀ (Real.exp_pos x).ne' (congrArg (fun p : Rn 2 => p 0) h)
    have hs : Real.sin u = Real.sin v :=
      mul_left_cancel₀ (Real.exp_pos x).ne' (congrArg (fun p : Rn 2 => p 1) h)
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨hv₁, hv₂⟩ := hv
    apply sub_eq_zero.mp
    apply (Real.cos_eq_one_iff_of_lt_of_lt (x := u - v) (by linarith) (by linarith)).mp
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  · intro p h
    rw [← p688_l45] at h
    obtain ⟨y, rfl⟩ := h
    obtain ⟨z, hz, he⟩ := hp.exists_mem_Ico Real.two_pi_pos y a
    exact ⟨z, hz, he.symm⟩

abbrev OneRevolutionOnAnyHalfOpenPeriod := p688_l46

theorem p688_l46_endpoints (x a : ℝ) :
    Continuous (fun y : ℝ => p688_l43 !₂[x, y]) ∧
    (fun y : ℝ => p688_l43 !₂[x, y]) '' Icc a (a + 2 * π) = Metric.sphere 0 (Real.exp x) ∧
    p688_l43 !₂[x, a + 2 * π] = p688_l43 !₂[x, a] ∧
    p688_l43 !₂[x, a] ∉ (fun y : ℝ => p688_l43 !₂[x, y]) '' Ioo a (a + 2 * π) := by
  obtain ⟨hb, hp⟩ := p688_l46 x a
  refine ⟨?_, (hp.image_Icc Real.two_pi_pos a).trans (p688_l45 x), hp a, ?_⟩
  · have hc : Continuous (fun y : ℝ => ![Real.exp x * Real.cos y, Real.exp x * Real.sin y]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const.mul Real.continuous_cos
      · exact continuous_const.mul Real.continuous_sin
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hc
  · rintro ⟨y, hy, he⟩
    have ha : a ∈ Ico a (a + 2 * π) := ⟨le_rfl, lt_add_of_pos_right _ Real.two_pi_pos⟩
    exact hy.1.ne' (hb.injOn ⟨hy.1.le, hy.2⟩ ha he)

abbrev ContinuousCircleTraversalAndSeamEndpoints := p688_l46_endpoints

theorem p688_l47 (x : ℝ) (q : Rn 2) (hq : q ∈ Metric.sphere 0 (Real.exp x)) :
    {y : ℝ | p688_l43 !₂[x, y] = q}.Infinite := by
  rw [← p688_l45] at hq
  obtain ⟨y, rfl⟩ := hq
  refine infinite_of_injective_forall_mem (f := fun j : ℤ => y + (j : ℝ) * (2 * π)) ?_ ?_
  · intro j k he
    exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' (add_left_cancel he))
  · intro j
    exact (p688_l46 x 0).2.int_mul j y

abbrev EachCirclePointIsVisitedInfinitelyOften := p688_l47

theorem p688_l48_corrected (y : ℝ) :
    range (fun x : ℝ => p688_l43 !₂[x, y]) =
      {q | ∃ r : ℝ, 0 < r ∧ q = !₂[r * Real.cos y, r * Real.sin y]} ∧
    (Real.cos y ≠ 0 → ∀ x : ℝ,
      p688_l43 !₂[x, y] 1 = Real.tan y * p688_l43 !₂[x, y] 0) ∧
    (Real.cos y = 0 → ∀ x : ℝ, p688_l43 !₂[x, y] 0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Real.exp x, Real.exp_pos x, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Real.log r, ?_⟩
      change (!₂[Real.exp (Real.log r) * Real.cos y, Real.exp (Real.log r) * Real.sin y] :
        Rn 2) = _
      rw [Real.exp_log hr]
  · intro h x
    change Real.exp x * Real.sin y = Real.tan y * (Real.exp x * Real.cos y)
    rw [← Real.tan_mul_cos h]
    ring
  · intro h x
    change Real.exp x * Real.cos y = 0
    rw [h, mul_zero]

abbrev HorizontalLinesGiveOpenRaysWithVerticalException := p688_l48_corrected

theorem p688_l48_vertical :
    p688_l43 !₂[0, π / 2] = !₂[0, 1] ∧
    ¬ ∃ m : ℝ, ∀ x : ℝ, p688_l43 !₂[x, π / 2] 1 = m * p688_l43 !₂[x, π / 2] 0 := by
  have h : p688_l43 !₂[0, π / 2] = !₂[0, 1] := by
    change (!₂[Real.exp 0 * Real.cos (π / 2), Real.exp 0 * Real.sin (π / 2)] : Rn 2) = _
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.exp_zero, one_mul, one_mul]
  refine ⟨h, ?_⟩
  rintro ⟨m, hm⟩
  have he := hm 0
  rw [h] at he
  change (1 : ℝ) = m * 0 at he
  exact one_ne_zero (he.trans (mul_zero m))

abbrev UpwardRayHasNoRealSlope := p688_l48_vertical

theorem p688_l48_origin (p : Rn 2) : p688_l43 p ≠ 0 := by
  apply norm_pos_iff.mp
  rw [expRadius]
  exact Real.exp_pos _

abbrev OriginIsNotOnAnyExponentialImageRay := p688_l48_origin

theorem p688_l50 :
    range (fun p : Rn 2 => (!₂[p 0, p 1, p688_l43 p 0, p688_l43 p 1] : Rn 4)) =
      {q | q 2 = Real.exp (q 0) * Real.cos (q 1) ∧ q 3 = Real.exp (q 0) * Real.sin (q 1)} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hu, hv⟩
    refine ⟨!₂[q 0, q 1], PiLp.ext ?_⟩
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact hu.symm
    · exact hv.symm

abbrev ExponentialPolarGraphInFourDimensions := p688_l50

theorem figure_11_3 (X Y : Set ℝ) :
    p688_l43 '' {p | p 0 ∈ X ∨ p 1 ∈ Y} =
      {q | (∃ x ∈ X, q ∈ Metric.sphere 0 (Real.exp x)) ∨
        (∃ y ∈ Y, ∃ r : ℝ, 0 < r ∧ q = !₂[r * Real.cos y, r * Real.sin y])} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with hx | hy
    · exact Or.inl ⟨p 0, hx, mem_sphere_zero_iff_norm.mpr (expRadius p)⟩
    · exact Or.inr ⟨p 1, hy, Real.exp (p 0), Real.exp_pos _, rfl⟩
  · rintro (⟨x, hx, h⟩ | ⟨y, hy, r, hr, he⟩)
    · rw [← p688_l45] at h
      obtain ⟨y, he⟩ := h
      exact ⟨!₂[x, y], Or.inl hx, he⟩
    · have h : q ∈ range (fun x : ℝ => p688_l43 !₂[x, y]) := by
        rw [(p688_l48_corrected y).1]
        exact ⟨r, hr, he⟩
      obtain ⟨x, he'⟩ := h
      exact ⟨!₂[x, y], Or.inr hy, he'⟩

abbrev RectangularGridBecomesCirclesAndRays := figure_11_3

/- Exercise 11.5.5 also asks for the line images. Their range, one-turn,
repeated-turn and ray assertions are p688_l45 through p688_l48_corrected. -/
theorem exercise_11_5_5 (S : Set (Rn 2)) (hS : {p : Rn 2 | p 1 ∈ Ico 0 (2 * π)} ⊆ S) :
    p688_l43 '' S = {0}ᶜ := by
  ext q
  change q ∈ p688_l43 '' S ↔ q ≠ 0
  constructor
  · rintro ⟨p, _, rfl⟩
    exact p688_l48_origin p
  · intro hq
    have hc : q ∈ Metric.sphere 0 (Real.exp (Real.log ‖q‖)) := by
      rw [mem_sphere_zero_iff_norm, Real.exp_log (norm_pos_iff.mpr hq)]
    obtain ⟨y, hy, he⟩ := (p688_l46 (Real.log ‖q‖) 0).1.surjOn hc
    rw [zero_add] at hy
    refine ⟨!₂[Real.log ‖q‖, y], ?_, he⟩
    apply hS
    exact hy

abbrev FullAngularStripCoversPuncturedPlane := exercise_11_5_5

theorem exercise_11_5_5_closed :
    p688_l43 '' {p : Rn 2 | p 1 ∈ Icc 0 (2 * π)} = {0}ᶜ :=
  exercise_11_5_5 _ fun _ h => ⟨h.1, h.2.le⟩

abbrev ClosedStripCoversPuncturedPlane := exercise_11_5_5_closed

theorem exercise_11_5_5_open :
    (!₂[1, 0] : Rn 2) ∈ ({0} : Set (Rn 2))ᶜ ∧
    (!₂[1, 0] : Rn 2) ∉ p688_l43 '' {p : Rn 2 | p 1 ∈ Ioo 0 (2 * π)} := by
  constructor
  · intro h
    exact one_ne_zero (α := ℝ) (congrArg (fun p : Rn 2 => p 0) (show (!₂[1, 0] : Rn 2) = 0 from h))
  · rintro ⟨p, hp, he⟩
    have hn := expRadius p
    rw [he, example_11_25, Fin.sum_univ_two] at hn
    change Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = Real.exp (p 0) at hn
    have hr : Real.exp (p 0) = 1 := hn.symm.trans (by norm_num)
    have h₀ : Real.exp (p 0) * Real.cos (p 1) = 1 :=
      congrArg (fun q : Rn 2 => q 0) he
    have h₁ : 0 < p 1 := hp.1
    have h₂ : p 1 < 2 * π := hp.2
    rw [hr, one_mul] at h₀
    exact h₁.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h₂).mp h₀)

abbrev StrictlyBetweenTheLinesMissesTheSeam := exercise_11_5_5_open

def p689_l16 (p : Rn 2) : Rn 2 := !₂[p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1]

abbrev PlaneSquaringMap := p689_l16

private theorem complexSquare (p : Rn 2) : asComplex (p689_l16 p) = asComplex p ^ 2 := by
  rw [sq]
  apply Complex.ext
  · change p 0 ^ 2 - p 1 ^ 2 = p 0 * p 0 - p 1 * p 1
    ring
  · change 2 * p 0 * p 1 = p 0 * p 1 + p 1 * p 0
    ring

theorem exercise_11_5_6 :
    Function.Surjective p689_l16 ∧ ∀ p q, p689_l16 p = p689_l16 q ↔ p = q ∨ p = -q := by
  constructor
  · intro q
    let z := asComplex q ^ ((2 : ℂ)⁻¹)
    refine ⟨!₂[z.re, z.im], asComplex_injective ?_⟩
    rw [complexSquare]
    change (Complex.mk z.re z.im) ^ 2 = asComplex q
    rw [Complex.eta]
    exact Complex.cpow_ofNat_inv_pow (asComplex q) 2
  · intro p q
    have hneg : -asComplex q = asComplex (-q) := Complex.ext rfl rfl
    calc
      p689_l16 p = p689_l16 q ↔ asComplex (p689_l16 p) = asComplex (p689_l16 q) :=
        asComplex_injective.eq_iff.symm
      _ ↔ p = q ∨ p = -q := by
        rw [complexSquare, complexSquare, sq_eq_sq_iff_eq_or_eq_neg, hneg,
          asComplex_injective.eq_iff, asComplex_injective.eq_iff]

abbrev SquaringCoversThePlaneWithAntipodalFibers := exercise_11_5_6

theorem p690_l04 (S U : Set (Rn 2)) :
    p689_l16 '' S = U ↔ S ⊆ p689_l16 ⁻¹' U ∧
      ∀ p, p689_l16 p ∈ U → p ∈ S ∨ -p ∈ S := by
  constructor
  · intro h
    constructor
    · exact image_subset_iff.mp h.subset
    · intro p hp
      rw [← h] at hp
      obtain ⟨q, hq, he⟩ := hp
      rcases (exercise_11_5_6.2 q p).mp he with rfl | he'
      · exact Or.inl hq
      · exact Or.inr (he' ▸ hq)
  · rintro ⟨hs, h⟩
    refine Subset.antisymm (image_subset_iff.mpr hs) ?_
    intro q hq
    obtain ⟨p, rfl⟩ := exercise_11_5_6.1 q
    rcases h p hq with hp | hp
    · exact ⟨p, hp, rfl⟩
    · exact ⟨-p, hp, (exercise_11_5_6.2 (-p) p).mpr (Or.inr rfl)⟩

abbrev AllOntoSubsetsSelectAtLeastOneOfEachRootPair := p690_l04

theorem exercise_11_5_6_a (c : ℝ) :
    p689_l16 '' {p | 2 * p 0 * p 1 = c} = {q | q 1 = c} ∧
    p689_l16 '' {p | p 0 ^ 2 - p 1 ^ 2 = c} = {q | q 0 = c} ∧
    p689_l16 ⁻¹' {q | q 1 = 0} = {p | p 0 = 0 ∨ p 1 = 0} ∧
    p689_l16 ⁻¹' {q | q 0 = 0} = {p | p 0 = p 1 ∨ p 0 = -p 1} := by
  refine ⟨image_preimage_eq {q : Rn 2 | q 1 = c} exercise_11_5_6.1,
    image_preimage_eq {q : Rn 2 | q 0 = c} exercise_11_5_6.1, ?_, ?_⟩
  · ext p
    change 2 * p 0 * p 1 = 0 ↔ p 0 = 0 ∨ p 1 = 0
    simp [mul_eq_zero]
  · ext p
    change p 0 ^ 2 - p 1 ^ 2 = 0 ↔ p 0 = p 1 ∨ p 0 = -p 1
    rw [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

abbrev HyperbolasAndDegeneratePairsCoverTheCoordinateLines := exercise_11_5_6_a

theorem exercise_11_5_6_b :
    p689_l16 '' {p | p 0 ^ 2 - p 1 ^ 2 ∈ Icc (1 : ℝ) 2 ∧ 2 * p 0 * p 1 ∈ Icc (4 : ℝ) 5} =
      {q | q 0 ∈ Icc (1 : ℝ) 2 ∧ q 1 ∈ Icc (4 : ℝ) 5} :=
  image_preimage_eq {q : Rn 2 | q 0 ∈ Icc (1 : ℝ) 2 ∧ q 1 ∈ Icc (4 : ℝ) 5}
    exercise_11_5_6.1

abbrev BetweenFourHyperbolasOntoTheClosedRectangle := exercise_11_5_6_b

end Bruckner.ElementaryRealAnalysis.Chapter11
