import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! Exercises 12.2.1–5 and 12.2.9. The two real coordinates have indices
`0, 1`. Equal iterated derivatives are witnessed by a common derivative
value, not by comparing two possibly undefined evaluations of `Partial`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

abbrev AllPlanarSecondsOn (f : Rn 2 → ℝ) (D : Set (Rn 2)) : Prop :=
  ∀ x ∈ D, ∀ i j, ∃ a, HasSecondPartialAt f i j x a

abbrev ContinuousPlanarPartialsOn (f : Rn 2 → ℝ) (D : Set (Rn 2)) : Prop :=
  ∀ i, ContinuousOn (Partial f i) D ∧ ∀ j, ContinuousOn (Partial (Partial f i) j) D

/-- Laplace's equation includes existence of the two pure second partials. -/
def p715_l36 (f : Rn 2 → ℝ) (D : Set (Rn 2)) : Prop :=
  ∀ x ∈ D, ∃ a, HasSecondPartialAt f 0 0 x a ∧ HasSecondPartialAt f 1 1 x (-a)

abbrev PlanarLaplaceOn := p715_l36

/-- The book requires continuity of *all* first and second partials on the region. -/
def p715_l35 (f : Rn 2 → ℝ) (D : Set (Rn 2)) : Prop :=
  AllPlanarSecondsOn f D ∧ ContinuousPlanarPartialsOn f D ∧ PlanarLaplaceOn f D

abbrev PlanarHarmonicOn := p715_l35

abbrev MixedOrdersAgree (f : Rn 2 → ℝ) : Prop :=
  ∀ x, ∃ a b, HasSecondPartialAt f 0 1 x a ∧ HasSecondPartialAt f 1 0 x a ∧
    HasSecondPartialAt (Partial f 0) 0 1 x b ∧
    HasSecondPartialAt (Partial f 0) 1 0 x b ∧
    HasSecondPartialAt (Partial f 1) 0 0 x b

/-- Equation (3): the two rows are `(a, -b)` and `(b, a)`. -/
def p716_l05 (u v : Rn 2 → ℝ) (D : Set (Rn 2)) : Prop :=
  ∀ x ∈ D, ∃ a b, HasPartialAt u 0 x a ∧ HasPartialAt u 1 x (-b) ∧
    HasPartialAt v 0 x b ∧ HasPartialAt v 1 x a

abbrev PlanarCauchyRiemannOn := p716_l05

namespace HarmonicCalculus

variable {f p q r s t : Rn 2 → ℝ}

structure Row (f p q : Rn 2 → ℝ) : Prop where
  dx : ∀ x, HasPartialAt f 0 x (p x)
  dy : ∀ x, HasPartialAt f 1 x (q x)

theorem Row.left (h : Row f p q) : Partial f 0 = p := funext fun x => p713_l18 (h.dx x)

theorem Row.right (h : Row f p q) : Partial f 1 = q := funext fun x => p713_l18 (h.dy x)

theorem Row.neg (h : Row f p q) : Row (-f) (-p) (-q) := by
  constructor
  · intro x
    have hx : HasDerivAt (fun a : ℝ => f (x + a • Axis 0)) (p x) 0 := h.dx x
    exact hx.neg
  · intro x
    have hx : HasDerivAt (fun a : ℝ => f (x + a • Axis 1)) (q x) 0 := h.dy x
    exact hx.neg

theorem Row.secondLeft (h : Row f p q) {x : Rn 2} {i : Fin 2} {a : ℝ}
    (hp : HasPartialAt p i x a) : HasSecondPartialAt f 0 i x a :=
  ⟨Eventually.of_forall fun y => ⟨_, h.dx y⟩, by rw [h.left]; exact hp⟩

theorem Row.secondRight (h : Row f p q) {x : Rn 2} {i : Fin 2} {a : ℝ}
    (hq : HasPartialAt q i x a) : HasSecondPartialAt f 1 i x a :=
  ⟨Eventually.of_forall fun y => ⟨_, h.dy y⟩, by rw [h.right]; exact hq⟩

theorem Row.seconds {w : Rn 2 → ℝ} (h : Row f p q) (hp : Row p r s) (hq : Row q t w) :
    AllPlanarSecondsOn f univ := by
  intro x _ i j
  fin_cases i <;> fin_cases j
  · exact ⟨_, h.secondLeft (hp.dx x)⟩
  · exact ⟨_, h.secondLeft (hp.dy x)⟩
  · exact ⟨_, h.secondRight (hq.dx x)⟩
  · exact ⟨_, h.secondRight (hq.dy x)⟩

theorem Row.continuousPartials (h : Row f p q) (hp : Row p r s) (hq : Row q s t)
    (cp : Continuous p) (cq : Continuous q) (cr : Continuous r) (cs : Continuous s)
    (ct : Continuous t) : ContinuousPlanarPartialsOn f univ := by
  intro i
  fin_cases i
  · change ContinuousOn (Partial f 0) univ ∧ ∀ j, ContinuousOn (Partial (Partial f 0) j) univ
    rw [h.left]
    refine ⟨cp.continuousOn, fun j => ?_⟩
    fin_cases j <;> dsimp only
    · change ContinuousOn (Partial p 0) univ
      rw [hp.left]
      exact cr.continuousOn
    · change ContinuousOn (Partial p 1) univ
      rw [hp.right]
      exact cs.continuousOn
  · change ContinuousOn (Partial f 1) univ ∧ ∀ j, ContinuousOn (Partial (Partial f 1) j) univ
    rw [h.right]
    refine ⟨cq.continuousOn, fun j => ?_⟩
    fin_cases j <;> dsimp only
    · change ContinuousOn (Partial q 0) univ
      rw [hq.left]
      exact cs.continuousOn
    · change ContinuousOn (Partial q 1) univ
      rw [hq.right]
      exact ct.continuousOn

theorem Row.mixed (h : Row f p q) (hp : Row p r s) (hq : Row q s t)
    {b : Rn 2 → ℝ} (hr : ∀ x, HasPartialAt r 1 x (b x))
    (hs : ∀ x, HasPartialAt s 0 x (b x)) : MixedOrdersAgree f := by
  intro x
  refine ⟨s x, b x, h.secondLeft (hp.dy x), h.secondRight (hq.dx x), ?_⟩
  rw [h.left, h.right]
  exact ⟨hp.secondLeft (hr x), hp.secondRight (hs x), hq.secondLeft (hs x)⟩

abbrev plane (x : Rn 2) : ℂ := ⟨x 0, x 1⟩

abbrev realPart (F : ℂ → ℂ) (x : Rn 2) : ℝ := (F (plane x)).re

abbrev imagPart (F : ℂ → ℂ) (x : Rn 2) : ℝ := (F (plane x)).im

theorem continuous_plane : Continuous plane := by
  unfold plane
  simp only [Complex.mk_eq_add_mul_I]
  have hc (i : Fin 2) : Continuous (fun x : Rn 2 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (Complex.continuous_ofReal.comp (hc 0)).add
    ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)

theorem coordinates {F : ℂ → ℂ} {x : Rn 2} {a b : ℂ}
    (hx : HasLineDerivAt ℝ F a (plane x) 1)
    (hy : HasLineDerivAt ℝ F b (plane x) Complex.I) :
    HasPartialAt (realPart F) 0 x a.re ∧ HasPartialAt (realPart F) 1 x b.re ∧
    HasPartialAt (imagPart F) 0 x a.im ∧ HasPartialAt (imagPart F) 1 x b.im := by
  have ex (t : ℝ) : plane (x + t • Axis 0) = plane x + t • (1 : ℂ) := by
    apply Complex.ext <;> simp [plane, p713_l08, Complex.real_smul]
  have ey (t : ℝ) : plane (x + t • Axis 1) = plane x + t • Complex.I := by
    apply Complex.ext <;> simp [plane, p713_l08, Complex.real_smul]
  have dx : HasDerivAt (fun t : ℝ => F (plane (x + t • Axis 0))) a 0 := by
    simp only [ex]
    exact hx
  have dy : HasDerivAt (fun t : ℝ => F (plane (x + t • Axis 1))) b 0 := by
    simp only [ey]
    exact hy
  exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 dx,
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 dy,
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 dx,
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 dy⟩

/-- The two complex-valued directional derivatives only. In particular,
no joint continuity is built into this hypothesis. -/
def AxisPair (F G : ℂ → ℂ) : Prop :=
  ∀ z, HasLineDerivAt ℝ F (G z) z 1 ∧ HasLineDerivAt ℝ F (Complex.I * G z) z Complex.I

variable {F G : ℂ → ℂ}

theorem axesAt {a z : ℂ} (h : HasDerivAt F a z) :
    HasLineDerivAt ℝ F a z 1 ∧ HasLineDerivAt ℝ F (Complex.I * a) z Complex.I := by
  have hd (d : ℂ) : HasLineDerivAt ℝ F (a * d) z d :=
    h.complexToReal_fderiv.hasLineDerivAt d
  exact ⟨by simpa only [mul_one] using hd 1, by rw [mul_comm]; exact hd _⟩

theorem axes (h : Differentiable ℂ F) : AxisPair F (deriv F) :=
  fun z => axesAt (h z).hasDerivAt

theorem AxisPair.rows (h : AxisPair F G) :
    Row (realPart F) (realPart G) (-imagPart G) ∧
    Row (imagPart F) (imagPart G) (realPart G) := by
  have e (x : Rn 2) := coordinates (x := x) (h (plane x)).1 (h (plane x)).2
  exact ⟨⟨fun x => (e x).1, fun x => by
    simpa only [Complex.I_mul_re, Pi.neg_apply, imagPart] using (e x).2.1⟩,
    ⟨fun x => (e x).2.2.1, fun x => by
      simpa only [Complex.I_mul_im, realPart] using (e x).2.2.2⟩⟩

theorem AxisPair.cr (h : AxisPair F G) :
    PlanarCauchyRiemannOn (realPart F) (imagPart F) univ :=
  fun x _ => ⟨realPart G x, imagPart G x, h.rows.1.dx x, h.rows.1.dy x,
    h.rows.2.dx x, h.rows.2.dy x⟩

theorem entireRealPart (h : Differentiable ℂ F) :
    PlanarHarmonicOn (realPart F) univ ∧ MixedOrdersAgree (realPart F) := by
  have hu := (axes h).rows.1
  have hp := (axes h.deriv).rows.1
  have hq := (axes h.deriv).rows.2.neg
  have h₁ := h.deriv.continuous.comp continuous_plane
  have h₂ := h.deriv.deriv.continuous.comp continuous_plane
  refine ⟨⟨hu.seconds hp hq, hu.continuousPartials hp hq
    (Complex.continuous_re.comp h₁) (Complex.continuous_im.comp h₁).neg
    (Complex.continuous_re.comp h₂) (Complex.continuous_im.comp h₂).neg
    (Complex.continuous_re.comp h₂).neg, ?_⟩, ?_⟩
  · exact fun x _ => ⟨_, hu.secondLeft (hp.dx x), hu.secondRight (hq.dy x)⟩
  · have h₃ := (axes h.deriv.deriv).rows
    exact hu.mixed hp hq h₃.1.dy h₃.2.neg.dx

theorem alongX {g : ℝ → ℝ → ℝ} {x : Rn 2} {a : ℝ} :
    HasPartialAt (fun y => g (y 0) (y 1)) 0 x a ↔
      HasDerivAt (fun t : ℝ => g (x 0 + t) (x 1)) a 0 := by
  simp [HasPartialAt, p713_l10, HasLineDerivAt, p713_l08]

theorem alongY {g : ℝ → ℝ → ℝ} {x : Rn 2} {a : ℝ} :
    HasPartialAt (fun y => g (y 0) (y 1)) 1 x a ↔
      HasDerivAt (fun t : ℝ => g (x 0) (x 1 + t)) a 0 := by
  simp [HasPartialAt, p713_l10, HasLineDerivAt, p713_l08]

end HarmonicCalculus

open HarmonicCalculus

theorem exercise_12_2_1 :
    let f := fun x : Rn 2 => x 0 * Real.sin (x 1)
    let z : Rn 2 := !₂[1, 2 * Real.pi]
    HasPartialAt f 0 z 0 ∧ HasPartialAt f 1 z 1 ∧
      HasSecondPartialAt f 0 1 z 1 ∧ HasSecondPartialAt f 1 0 z 1 := by
  have h : Row (fun x => x 0 * Real.sin (x 1)) (fun x => Real.sin (x 1))
      (fun x => x 0 * Real.cos (x 1)) := by
    constructor
    · intro x
      apply (alongX (g := fun a b => a * Real.sin b)).2
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).mul_const (Real.sin (x 1))
    · intro x
      apply (alongY (g := fun a b => a * Real.sin b)).2
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).sin.const_mul (x 0)
  have hp (x : Rn 2) : HasPartialAt (fun y => Real.sin (y 1)) 1 x (Real.cos (x 1)) := by
    apply (alongY (g := fun _ b => Real.sin b)).2
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).sin
  have hq (x : Rn 2) : HasPartialAt (fun y => y 0 * Real.cos (y 1)) 0 x (Real.cos (x 1)) := by
    apply (alongX (g := fun a b => a * Real.cos b)).2
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).mul_const (Real.cos (x 1))
  let z : Rn 2 := !₂[1, 2 * Real.pi]
  have hz : z 0 = 1 := rfl
  have hy : z 1 = 2 * Real.pi := rfl
  exact ⟨by simpa only [hy, Real.sin_two_pi] using h.dx z,
    by simpa only [hz, hy, Real.cos_two_pi, one_mul] using h.dy z,
    by simpa only [hy, Real.cos_two_pi] using h.secondLeft (hp z),
    by simpa only [hy, Real.cos_two_pi] using h.secondRight (hq z)⟩

abbrev FirstAndMixedPartialsOfXSineY := exercise_12_2_1

private theorem rotatedCube :
    HarmonicCalculus.realPart (fun z => Complex.I * z ^ 3) = (fun x => x 1 ^ 3 - 3 * x 0 ^ 2 * x 1) ∧
    HarmonicCalculus.imagPart (fun z => Complex.I * z ^ 3) = (fun x => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) := by
  constructor <;> funext x <;>
    simp [HarmonicCalculus.realPart, HarmonicCalculus.imagPart, plane, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

theorem exercise_12_2_2_a :
    PlanarLaplaceOn (fun x => x 1 ^ 3 - 3 * x 0 ^ 2 * x 1) univ := by
  rw [← rotatedCube.1]
  exact (entireRealPart (F := fun z => Complex.I * z ^ 3) (by fun_prop)).1.2.2

abbrev RotatedCubicSolvesLaplace := exercise_12_2_2_a

theorem exercise_12_2_2_b :
    PlanarLaplaceOn (fun x => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) univ := by
  have e : HarmonicCalculus.realPart (fun z => z ^ 3) = (fun x => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) := by
    funext x
    simp [HarmonicCalculus.realPart, plane, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring
  rw [← e]
  exact (entireRealPart (F := fun z => z ^ 3) (by fun_prop)).1.2.2

abbrev CubicSolvesLaplace := exercise_12_2_2_b

theorem exercise_12_2_2_c :
    PlanarCauchyRiemannOn (fun x => x 1 ^ 3 - 3 * x 0 ^ 2 * x 1)
      (fun x => x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) univ := by
  rw [← rotatedCube.1, ← rotatedCube.2]
  exact (axes (F := fun z => Complex.I * z ^ 3) (by fun_prop)).cr

abbrev RotatedCubicCauchyRiemann := exercise_12_2_2_c

theorem exercise_12_2_3_a :
    let f := fun x : Rn 2 => Real.exp (x 0) * Real.cos (x 1)
    PlanarHarmonicOn f univ ∧ MixedOrdersAgree f := by
  have e : HarmonicCalculus.realPart Complex.exp = (fun x => Real.exp (x 0) * Real.cos (x 1)) :=
    funext fun x => Complex.exp_re (plane x)
  rw [← e]
  exact entireRealPart Complex.differentiable_exp

abbrev ExponentialCosineHarmonicAndMixed := exercise_12_2_3_a

private theorem printedRows :
    Row (fun x => x 1 ^ 2 - 3 * x 0 ^ 2 * x 1)
      (fun x => -6 * x 0 * x 1) (fun x => 2 * x 1 - 3 * x 0 ^ 2) ∧
    Row (fun x => -6 * x 0 * x 1) (fun x => -6 * x 1) (fun x => -6 * x 0) ∧
    Row (fun x => 2 * x 1 - 3 * x 0 ^ 2) (fun x => -6 * x 0) (fun _ => 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x
    apply (alongX (g := fun a b => b ^ 2 - 3 * a ^ 2 * b)).2
    have hd := (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
    convert! (((hd.pow 2).const_mul 3).mul_const (x 1)).const_sub (x 1 ^ 2) using 1 <;>
      norm_num <;> ring <;> simp
  · intro x
    apply (alongY (g := fun a b => b ^ 2 - 3 * a ^ 2 * b)).2
    have hd := (hasDerivAt_id' (0 : ℝ)).const_add (x 1)
    convert! (hd.pow 2).sub (hd.const_mul (3 * x 0 ^ 2)) using 1 <;> norm_num <;> ring
  · intro x
    apply (alongX (g := fun a b => -6 * a * b)).2
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (-6)).mul_const (x 1)
  · intro x
    apply (alongY (g := fun a b => -6 * a * b)).2
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).const_mul (-6 * x 0)
  · intro x
    apply (alongX (g := fun a b => 2 * b - 3 * a ^ 2)).2
    have hd := (hasDerivAt_id' (0 : ℝ)).const_add (x 0)
    convert! ((hd.pow 2).const_mul 3).const_sub (2 * x 1) using 1 <;> norm_num <;> ring
  · intro x
    apply (alongY (g := fun a b => 2 * b - 3 * a ^ 2)).2
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).const_mul 2).sub_const (3 * x 0 ^ 2)

theorem exercise_12_2_3_b_regular :
    let f := fun x : Rn 2 => x 1 ^ 2 - 3 * x 0 ^ 2 * x 1
    AllPlanarSecondsOn f univ ∧ ContinuousPlanarPartialsOn f univ := by
  have hc (i : Fin 2) : Continuous (fun x : Rn 2 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine ⟨printedRows.1.seconds printedRows.2.1 printedRows.2.2,
    printedRows.1.continuousPartials printedRows.2.1 printedRows.2.2 ?_ ?_ ?_ ?_ continuous_const⟩
  · exact (continuous_const.mul (hc 0)).mul (hc 1)
  · exact (continuous_const.mul (hc 1)).sub (continuous_const.mul ((hc 0).pow 2))
  · exact continuous_const.mul (hc 1)
  · exact continuous_const.mul (hc 0)

abbrev PrintedPolynomialHasContinuousFirstAndSecondPartials := exercise_12_2_3_b_regular

/-- Both occurrences, on printed pages 693 and 701, have `y²`. -/
theorem exercise_12_2_3_b_counterexample :
    let f := fun x : Rn 2 => x 1 ^ 2 - 3 * x 0 ^ 2 * x 1
    (∀ x, HasSecondPartialAt f 0 0 x (-6 * x 1) ∧ HasSecondPartialAt f 1 1 x 2) ∧
      ¬ PlanarHarmonicOn f univ := by
  let f := fun x : Rn 2 => x 1 ^ 2 - 3 * x 0 ^ 2 * x 1
  have hh (x : Rn 2) : HasSecondPartialAt f 0 0 x (-6 * x 1) ∧
      HasSecondPartialAt f 1 1 x 2 :=
    ⟨printedRows.1.secondLeft (printedRows.2.1.dx x),
      printedRows.1.secondRight (printedRows.2.2.dy x)⟩
  refine ⟨hh, fun hbad => ?_⟩
  obtain ⟨a, ha, hb⟩ := hbad.2.2 0 (mem_univ _)
  have ea := (p714_l54 ha).symm.trans (p714_l54 (hh 0).1)
  have eb := (p714_l54 hb).symm.trans (p714_l54 (hh 0).2)
  change a = -6 * (0 : ℝ) at ea
  norm_num at ea
  norm_num [ea] at eb

abbrev PrintedSquareTermGivesNonzeroLaplacianAtOrigin := exercise_12_2_3_b_counterexample

theorem exercise_12_2_3_b_mixed :
    MixedOrdersAgree (fun x => x 1 ^ 2 - 3 * x 0 ^ 2 * x 1) := by
  apply printedRows.1.mixed printedRows.2.1 printedRows.2.2 (b := fun _ => -6)
  · intro x
    apply (alongY (g := fun _ b => -6 * b)).2
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).const_mul (-6)
  · intro x
    apply (alongX (g := fun a _ => -6 * a)).2
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).const_mul (-6)

abbrev PrintedPolynomialMixedPartialsAgree := exercise_12_2_3_b_mixed

/-- Correction: take the cubic of Exercise 12.2.2(a), not the square. -/
theorem exercise_12_2_3_b_corrected :
    let f := fun x : Rn 2 => x 1 ^ 3 - 3 * x 0 ^ 2 * x 1
    PlanarHarmonicOn f univ ∧ MixedOrdersAgree f := by
  rw [← rotatedCube.1]
  exact entireRealPart (F := fun z => Complex.I * z ^ 3) (by fun_prop)

abbrev CorrectedCubicHarmonicAndMixed := exercise_12_2_3_b_corrected

theorem exercise_12_2_3_c :
    let f := fun x : Rn 2 => x 0 ^ 2 - x 1 ^ 2 + 2 * x 1
    PlanarHarmonicOn f univ ∧ MixedOrdersAgree f := by
  have e : HarmonicCalculus.realPart (fun z => z ^ 2 - 2 * Complex.I * z) =
      (fun x => x 0 ^ 2 - x 1 ^ 2 + 2 * x 1) := by
    funext x
    simp [HarmonicCalculus.realPart, plane, sq, Complex.mul_re, Complex.mul_im] <;> ring
  rw [← e]
  exact entireRealPart (F := fun z => z ^ 2 - 2 * Complex.I * z) (by fun_prop)

abbrev QuadraticWithLinearTermHarmonicAndMixed := exercise_12_2_3_c

abbrev PlanarComplexFunction (u v : Rn 2 → ℝ) (z : ℂ) : ℂ :=
  ⟨u !₂[z.re, z.im], v !₂[z.re, z.im]⟩

theorem p716_l17 (u v : Rn 2 → ℝ) (z : ℂ) :
    z = (z.re : ℂ) + z.im * Complex.I ∧
    PlanarComplexFunction u v z =
      (u !₂[z.re, z.im] : ℂ) + v !₂[z.re, z.im] * Complex.I :=
  ⟨(Complex.re_add_im z).symm, Complex.mk_eq_add_mul_I _ _⟩

abbrev ComplexNotationForTwoComponents := p716_l17

theorem p716_l14_necessary {F : ℂ → ℂ} {N : Set ℂ} (h : AnalyticOnNhd ℂ F N) :
    PlanarCauchyRiemannOn (HarmonicCalculus.realPart F) (HarmonicCalculus.imagPart F) (plane ⁻¹' N) := by
  intro x hx
  have ha := axesAt (h (plane x) hx).differentiableAt.hasDerivAt
  have hp := coordinates (x := x) ha.1 ha.2
  simp only [Complex.I_mul_re, Complex.I_mul_im] at hp
  exact ⟨_, _, hp⟩

abbrev AnalyticFunctionsSatisfyBothCauchyRiemannEquations := @p716_l14_necessary

/-- This implication assumes real total differentiability on the open set.
For the converse with continuity instead, see `p716_l14_sufficient` in `Looman`. -/
theorem p716_l14_sufficient_real {F : ℂ → ℂ} {N : Set ℂ} (ho : IsOpen N)
    (hd : ∀ z ∈ N, DifferentiableAt ℝ F z)
    (hc : PlanarCauchyRiemannOn (HarmonicCalculus.realPart F) (HarmonicCalculus.imagPart F) (plane ⁻¹' N)) :
    AnalyticOnNhd ℂ F N := by
  refine DifferentiableOn.analyticOnNhd ?_ ho
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd z hz, ?_⟩
  let x : Rn 2 := !₂[z.re, z.im]
  obtain ⟨a, b, hu₁, hu₂, hv₁, hv₂⟩ := hc x hz
  have hp := coordinates (x := x) ((hd z hz).hasFDerivAt.hasLineDerivAt 1)
    ((hd z hz).hasFDerivAt.hasLineDerivAt Complex.I)
  rw [smul_eq_mul]
  apply Complex.ext
  · rw [Complex.I_mul_re, hp.2.1.unique hu₂, hp.2.2.1.unique hv₁]
  · rw [Complex.I_mul_im, hp.2.2.2.unique hv₂, hp.1.unique hu₁]

abbrev RealDifferentiabilityAndCauchyRiemannGiveAnalyticity := @p716_l14_sufficient_real

theorem exercise_12_2_4_a :
    AnalyticOnNhd ℂ (PlanarComplexFunction (fun x => x 0 ^ 2 - x 1 ^ 2)
      (fun x => 2 * x 0 * x 1)) univ := by
  have e : PlanarComplexFunction (fun x => x 0 ^ 2 - x 1 ^ 2)
      (fun x => 2 * x 0 * x 1) = (fun z => z ^ 2) := by
    funext z
    apply Complex.ext
    · change z.re ^ 2 - z.im ^ 2 = (z ^ 2).re
      rw [sq, sq, sq, Complex.mul_re]
    · change 2 * z.re * z.im = (z ^ 2).im
      rw [sq, Complex.mul_im]; ring
  rw [e]
  have hd : Differentiable ℂ (fun z : ℂ => z ^ 2) := by fun_prop
  exact fun z _ => hd.analyticAt z

abbrev ComplexSquareAnalyticOnWholePlane := exercise_12_2_4_a

theorem exercise_12_2_4_b :
    AnalyticOnNhd ℂ (PlanarComplexFunction (fun x => Real.exp (x 0) * Real.cos (x 1))
      (fun x => Real.exp (x 0) * Real.sin (x 1))) univ := by
  have e : PlanarComplexFunction (fun x => Real.exp (x 0) * Real.cos (x 1))
      (fun x => Real.exp (x 0) * Real.sin (x 1)) = Complex.exp := by
    funext z
    exact Complex.ext (Complex.exp_re z).symm (Complex.exp_im z).symm
  rw [e]
  exact analyticOnNhd_cexp

abbrev ComplexExponentialAnalyticOnWholePlane := exercise_12_2_4_b

theorem exercise_12_2_4_c :
    AnalyticOnNhd ℂ (PlanarComplexFunction (fun x => 3 * x 0 + x 1)
      (fun x => 3 * x 1 - x 0)) univ := by
  have e : PlanarComplexFunction (fun x => 3 * x 0 + x 1)
      (fun x => 3 * x 1 - x 0) = (fun z => (3 - Complex.I) * z) := by
    funext z
    apply Complex.ext
    · change 3 * z.re + z.im = ((3 - Complex.I) * z).re
      simp [Complex.mul_re] <;> ring
    · change 3 * z.im - z.re = ((3 - Complex.I) * z).im
      simp [Complex.mul_im, sub_eq_add_neg] <;> ring
  rw [e]
  have hd : Differentiable ℂ (fun z : ℂ => (3 - Complex.I) * z) := by fun_prop
  exact fun z _ => hd.analyticAt z

abbrev ComplexLinearFunctionAnalyticOnWholePlane := exercise_12_2_4_c

section

variable {u v : Rn 2 → ℝ} {D : Set (Rn 2)}

/-- The cancellation needs no continuity. Differentiating the equations uses
their validity in a neighborhood, not merely at the point. -/
theorem exercise_12_2_5_laplace (ho : IsOpen D) (hv : AllPlanarSecondsOn v D)
    (hm : ∀ x ∈ D, Partial (Partial v 0) 1 x = Partial (Partial v 1) 0 x)
    (hc : PlanarCauchyRiemannOn u v D) : PlanarLaplaceOn u D := by
  intro x hx
  obtain ⟨a, ha⟩ := hv x hx 1 0
  obtain ⟨b, hb⟩ := hv x hx 0 1
  have he : b = a := (p714_l54 hb).symm.trans ((hm x hx).trans (p714_l54 ha))
  subst b
  have h₁ : Partial u 0 =ᶠ[𝓝 x] Partial v 1 := by
    filter_upwards [ho.mem_nhds hx] with y hy
    obtain ⟨_, _, hu, _, _, hv'⟩ := hc y hy
    exact (p713_l18 hu).trans (p713_l18 hv').symm
  have h₂ : Partial u 1 =ᶠ[𝓝 x] -Partial v 0 := by
    filter_upwards [ho.mem_nhds hx] with y hy
    obtain ⟨_, _, _, hu, hv', _⟩ := hc y hy
    rw [p713_l18 hu, Pi.neg_apply, p713_l18 hv']
  have hn : HasPartialAt (-Partial v 0) 1 x (-a) := by
    have h : HasDerivAt (fun t : ℝ => Partial v 0 (x + t • Axis 1)) a 0 := hb.2
    exact h.neg
  refine ⟨a, ⟨?_, ha.2.congr_of_eventuallyEq h₁⟩, ⟨?_, hn.congr_of_eventuallyEq h₂⟩⟩
  · filter_upwards [ho.mem_nhds hx] with y hy
    obtain ⟨_, _, h, _⟩ := hc y hy
    exact ⟨_, h⟩
  · filter_upwards [ho.mem_nhds hx] with y hy
    obtain ⟨_, _, _, h, _⟩ := hc y hy
    exact ⟨_, h⟩

abbrev CauchyRiemannAndEqualMixedPartialsGiveLaplace := @exercise_12_2_5_laplace

/-- Correction: require the continuity in the definition of harmonicity.
`HarmonicCounterexample` shows why mere existence does not supply it. -/
theorem exercise_12_2_5_corrected (ho : IsOpen D) (hu : AllPlanarSecondsOn u D)
    (hv : AllPlanarSecondsOn v D)
    (hm : ∀ x ∈ D, Partial (Partial v 0) 1 x = Partial (Partial v 1) 0 x)
    (hc : PlanarCauchyRiemannOn u v D) (hcont : ContinuousPlanarPartialsOn u D) :
    PlanarHarmonicOn u D :=
  ⟨hu, hcont, exercise_12_2_5_laplace ho hv hm hc⟩

abbrev CauchyRiemannWithContinuousPartialsGivesHarmonicity := @exercise_12_2_5_corrected

end

theorem exercise_12_2_9_a :
    MixedOrdersAgree (fun x => Real.exp (x 0) * Real.cos (x 1)) :=
  exercise_12_2_3_a.2

abbrev ExponentialCosineMixedOrdersAgree := exercise_12_2_9_a

theorem exercise_12_2_9_b :
    MixedOrdersAgree (fun x => x 1 ^ 2 - 3 * x 0 ^ 2 * x 1) :=
  exercise_12_2_3_b_mixed

abbrev MixedOrdersAgreeEvenForPrintedNonharmonicPolynomial := exercise_12_2_9_b

theorem exercise_12_2_9_c :
    MixedOrdersAgree (fun x => x 0 ^ 2 - x 1 ^ 2 + 2 * x 1) :=
  exercise_12_2_3_c.2

abbrev QuadraticWithLinearTermMixedOrdersAgree := exercise_12_2_9_c

end Bruckner.ElementaryRealAnalysis.Chapter12
