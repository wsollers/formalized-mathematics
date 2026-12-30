import Zorich.MathematicalAnalysis2.Chapter10.ImplicitCoordinateContinuity
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionSmoothness

namespace Zorich.MathematicalAnalysis2.Chapter10
open Filter Topology Set Metric

variable {m n : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)
variable {p : E m × E n} {F : E m × E n → E n}
  {J : E m × E n → Matrix (Fin n) (Fin n) ℝ}

-- For positive order the total derivative exists and is continuous.
-- Identify its restriction to the second axis with the matrix J at p
-- by uniqueness of the scalar derivatives in the standard coordinates.
private theorem coordinateSmoothData {s : ℝ} (radius : 0 < s) (k : ℕ)
    (smooth : ContDiffOn ℝ (↑(k + 1) : WithTop ℕ∞) F (implicitRectangle p s s))
    (zero : F p = 0)
    (columns : ∀ i j, HasDerivAt (fun t : ℝ => implicitComponent F i
      (p.1, p.2 + t • EuclideanSpace.basisFun (Fin n) ℝ j)) (J p i j) 0)
    (nonsingular : (J p).det ≠ 0) :
    ImplicitHypotheses p s s F (fderiv ℝ F) := by
  have rectangle : IsOpen (implicitRectangle p s s) := isOpen_ball.prod isOpen_ball
  have center : p ∈ implicitRectangle p s s := ⟨mem_ball_self radius, mem_ball_self radius⟩
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen rectangle] at smooth
  have derivative (q : E m × E n) (hq : q ∈ implicitRectangle p s s) :
      definition_10_3_2 (implicitRectangle p s s) F q (textbookOperator (fderiv ℝ F q)) := by
    have tangent := (smooth.1 q hq).differentiableAt (rectangle.mem_nhds hq)
    exact ⟨rectangle.interior_eq.symm ▸ hq, fun h => F (q+h) - F q - fderiv ℝ F q h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp tangent.hasFDerivAt).mono nhdsWithin_le_nhds⟩
  have second := operatorDerivativeOfExpansion
    (secondPartialOfImplicitExpansion derivative (mem_ball_self radius) (mem_ball_self radius))
  have represents : euclideanOperatorMatrix (secondPartialOperator (fderiv ℝ F p)) = J p := by
    ext i j
    exact (scalarPartialFromDifferential second i j).unique (columns i j)
  exact ⟨radius, radius, zero,
    ((smooth.1 p center).differentiableAt (rectangle.mem_nhds center)).continuousAt,
    derivative, smooth.2.2.continuousOn.continuousAt (rectangle.mem_nhds center),
    (p119_l51 _).mpr (represents.symm ▸ nonsingular)⟩

-- PDF 120:45–48. Start with the function obtained in (10.104).
-- Work on a neighborhood contained in the domain of this same branch.
theorem p120_l45 {W : Set (E m × E n)} (domain : IsOpen W) (base : p ∈ W)
    (derivatives : ∀ᶠ q in 𝓝 p, ∀ i j, HasDerivAt (fun t : ℝ => implicitComponent F i
      (q.1, q.2 + t • EuclideanSpace.basisFun (Fin n) ℝ j)) (J q i j) 0)
    (entries : ∀ i j, ContinuousAt (fun q => J q i j) p)
    (nonsingular : (J p).det ≠ 0)
    {U : Set (E m)} {V : Set (E n)} {f : E m → E n}
    (first : U ∈ 𝓝 p.1) (maps : MapsTo f U V)
    (graph : ∀ x ∈ U, ∀ y ∈ V, (∀ i, implicitComponent F i (x,y) = 0) ↔
      ∀ i, y i = formula_10_104 f i x)
    (through : ∀ i, p.2 i = formula_10_104 f i p.1) (atCenter : ContinuousAt f p.1)
    (k : ℕ) (regular : formula_10_58 domain F ∈ p102_l59 ℝ domain k) :
    ∃ r > 0, ball p.1 r ⊆ U ∧
      formula_10_58 (U := ball p.1 r) isOpen_ball f ∈ p102_l59 ℝ isOpen_ball k := by
  have value : p.2 = f p.1 := PiLp.ext through
  have equation (x : E m) (hx : x ∈ U) (y : E n) (hy : y ∈ V) :
      F (x,y) = 0 ↔ y = f x := by
    constructor
    · intro zero
      apply PiLp.ext
      apply (graph x hx y hy).mp
      intro i
      unfold implicitComponent
      rw [zero]
      rfl
    · intro solution
      apply PiLp.ext
      exact (graph x hx y hy).mpr (by rw [solution]; intro i; rfl)
  have zeros (x : E m) (hx : x ∈ U) : F (x,f x) = 0 := (equation x hx _ (maps hx)).mpr rfl
  rw [memHigherDerivativeClass] at regular
  have smooth := smoothOfStages domain k ((continuousOrder_iff_stages domain k).mp regular)
  cases k with
  | zero =>
    let B := fun q => (operatorEntryHomeomorphism n n).symm (fun i j => J q i j)
    have represents (q : E m × E n) : euclideanOperatorMatrix (B q) = J q :=
      congrArg Matrix.of ((operatorEntryHomeomorphism n n).apply_symm_apply (fun i j => J q i j))
    have axes : scalarPartialsNear p F B := by
      filter_upwards [derivatives] with q hq
      rw [represents]
      exact hq
    have columns : ContinuousAt B p := by
      rw [p119_l49]
      simpa only [represents] using entries
    have invertible : B p ∈ invertibleOperators ℝ (E n) (E n) := by
      rw [p119_l51, represents]
      exact nonsingular
    obtain ⟨r, radius, subset, continuous⟩ := coordinateContinuityOnSmallBall domain base
      smooth.continuousOn axes columns invertible first zeros value atCenter
    refine ⟨r, radius, subset, (memHigherDerivativeClass isOpen_ball f 0).mpr
      ((continuousOrder_iff_stages isOpen_ball 0).mpr (stagesOfSmooth isOpen_ball 0 ?_))⟩
    rwa [Nat.cast_zero, contDiffOn_zero]
  | succ k =>
    -- Inscribe a rectangle W′ in W and restrict both neighborhoods.
    obtain ⟨s, radius, inside⟩ := Metric.mem_nhds_iff.mp (domain.mem_nhds base)
    have subset : implicitRectangle p s s ⊆ W := by
      intro q hq
      apply inside
      rw [mem_ball, Prod.dist_eq]
      exact max_lt hq.1 hq.2
    have zero : F p = 0 := by
      change F (p.1,p.2) = 0
      rw [value]
      exact zeros _ (mem_of_mem_nhds first)
    have data := coordinateSmoothData radius k (smooth.mono subset) zero
      derivatives.self_of_nhds nonsingular
    let U' := (U ∩ ball p.1 s) ∩ f ⁻¹' ball p.2 s
    let V' := V ∩ ball p.2 s
    have into : Tendsto f (𝓝 p.1) (𝓝 p.2) := by rw [value]; exact atCenter
    have near : U' ∈ 𝓝 p.1 := inter_mem (inter_mem first (ball_mem_nhds _ radius))
      (into (ball_mem_nhds _ radius))
    have restricts : MapsTo f U' V' := fun _ hx => ⟨maps hx.1.1, hx.2⟩
    have box : U' ×ˢ V' ⊆ implicitRectangle p s s := fun _ hq => ⟨hq.1.1.2, hq.2.2⟩
    have rectangle : IsOpen (implicitRectangle p s s) := isOpen_ball.prod isOpen_ball
    have order := (continuousOrder_iff_stages rectangle (k+1)).mpr
      (stagesOfSmooth rectangle (k+1) (smooth.mono subset))
    obtain ⟨r, positive, within, result⟩ := proposition_10_7 data near restricts box
      (fun x hx y hy => equation x hx.1.1 y hy.1) value atCenter (k+1)
      ((memHigherDerivativeClass rectangle F (k+1)).mpr order)
    exact ⟨r, positive, fun _ hx => (within hx).1.1, result⟩

abbrev CoordinateImplicitFunctionPreservesSmoothness := @p120_l45

end Zorich.MathematicalAnalysis2.Chapter10
