import Zorich.MathematicalAnalysis1.Chapter08.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module intervalIntegral
open scoped ContDiff
variable {m n k p : ℕ}

-- 532:14-20 Stationarity of a C² scalar function and nonsingularity of its Hessian at the point.
def definition_8_6_4 (f : Point m → ℝ) (x : Point m) := ContDiffAt ℝ 2 f x ∧ fderiv ℝ f x=0 ∧ (p515_l51 f x).det≠0

-- 532:21-39 The stationary coordinate expansion also follows from germwise Fréchet C² regularity.
theorem p532_l21 (f : Point m → ℝ) (x : Point m) (h : ContDiffAt ℝ 2 f x) (d : fderiv ℝ f x=0) :
    secondModel f x (fun u => ∑ i, ∑ j, p515_l51 f x j i*u i*u j) := by
  obtain ⟨G,b,o,hx⟩ := _root_.mem_nhds_iff.mp (h.eventually (by simp))
  apply p484_l27 o hx (smoothWords (n:=2) o (fun _ u => by simpa using b u))
  intro i;unfold partialAt definition_8_2_2
  rw [((h.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt _).lineDeriv,d];rfl

-- 532:40-58 With the critical value separated, use the first k slots for negative squares and all remaining ones for positive squares.
def p532_l40 (k : ℕ) (x : Point m) := ∑ i, if i.val<k then -(x i)^2 else (x i)^2

-- 533:19-54 FTC along each radius gives the explicit Hadamard coefficients; the coefficient at zero is the partial there.
theorem p533_l19 (f : Point m → ℝ) (x : Point m) (z : f 0=0) (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (t • x)) :
    let g := fun i (y : Point m) => ∫ t in (0:ℝ)..1, fderiv ℝ f (t • y) (p447_l32 i)
    f x = ∑ i, x i*g i x ∧ ∀ i, g i 0=partialAt f i 0 := by
  intro g
  have c (i) : ContinuousOn (fun t : ℝ => x i * fderiv ℝ f (t • x) (p447_l32 i)) (Icc 0 1) := by
    intro t ht; exact (continuousAt_const.mul (((h t ht).continuousAt_fderiv one_ne_zero).comp_of_eq
      (show ContinuousAt (fun s : ℝ => s • x) t from continuousAt_id.smul continuousAt_const) rfl |>.clm_apply continuousAt_const)).continuousWithinAt
  have D (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (fun s : ℝ => f (s • x))
      (∑ i, x i * fderiv ℝ f (t • x) (p447_l32 i)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    convert! ((h t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const x) using 1
    simp only [one_smul]
    let L := fderiv ℝ f (t • x)
    change (∑ i, x i * L (p447_l32 i)) = L x
    calc
      _ = L (∑ i, x i • p447_l32 i) := by simp
      _ = L x := congrArg L (p447_l39 x)
  have k := integral_eq_sub_of_hasDerivAt D ((continuousOn_finsetSum _ (fun i _ => c i)).intervalIntegrable_of_Icc zero_le_one)
  rw [integral_finsetSum (fun i _ => (c i).intervalIntegrable_of_Icc zero_le_one)] at k
  refine ⟨by simpa [g,integral_const_mul,z] using k.symm,fun i => ?_⟩
  have a := ((h 0 (left_mem_Icc.mpr zero_le_one)).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt (p447_l32 i)
  simpa [g,partialAt,definition_8_2_2] using a.lineDeriv.symm

section ParameterIntegral
open MeasureTheory
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {point : E}

private theorem segmentIntegrable {F : E × ℝ → G}
    (continuousSegment : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt F (point, t)) :
    IntervalIntegrable (fun t => F (point, t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact fun t inside => ((continuousSegment t inside).comp
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

-- At order zero there is no derivative to dominate. Compactness instead
-- gives the same modulus of continuity in the parameter along the segment.
private theorem continuousAverage (F : E × ℝ → G)
    (regular : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 0 F (point, t)) :
    ContinuousAt (fun x => ∫ t in (0 : ℝ)..1, F (x, t)) point := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  have uniform : ∀ᶠ x in 𝓝 point, ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousAt F (x, t) ∧ ‖F (x, t) - F (point, t)‖ < ε / 2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t inside
    have continuousHere := (regular t inside).continuousAt
    have fixedParameter : ContinuousAt (fun z : E × ℝ => (point, z.2)) (point, t) :=
      continuousAt_const.prodMk continuousAt_snd
    have difference : ContinuousAt (fun z : E × ℝ => ‖F z - F (point, z.2)‖) (point, t) :=
      (continuousHere.sub (continuousHere.comp_of_eq fixedParameter rfl)).norm
    exact ((regular t inside).eventually (by simp) |>.mono fun _ nearby => nearby.continuousAt).and
      (difference.eventually (gt_mem_nhds (by simpa using half_pos positive)))
  filter_upwards [uniform] with x bounds
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (segmentIntegrable (F := F) (point := x)
    (fun t ht => (bounds t ht).1)) (segmentIntegrable (F := F) (point := point)
      (fun t ht => (regular t ht).continuousAt))]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans_lt
  · simpa using half_lt_self positive
  rw [uIoc_of_le zero_le_one]
  exact fun t inside => (bounds t (Ioc_subset_Icc_self inside)).2.le

private def parameterDerivative (F : E × ℝ → G) (z : E × ℝ) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem averageDerivative (F : E × ℝ → G)
    (regular : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 F (point, t)) :
    ∀ᶠ x in 𝓝 point, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F (y, t))
      (∫ t in (0 : ℝ)..1, parameterDerivative F (x, t)) x := by
  have continuousDerivative (z : E × ℝ) (smooth : ContDiffAt ℝ 1 F z) :
      ContinuousAt (parameterDerivative F) z :=
    (smooth.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have slice : ContinuousOn (fun t => parameterDerivative F (point, t)) (Icc 0 1) :=
    fun t inside => ((continuousDerivative _ (regular t inside)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨bound, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn slice
  let tube := {x | ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 F (x, t) ∧
    ‖parameterDerivative F (x, t)‖ < bound + 1}
  have neighborhood : tube ∈ 𝓝 point := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t inside
    have strict : ‖parameterDerivative F (point, t)‖ < bound + 1 :=
      (bounded t inside).trans_lt (by linarith)
    exact ((regular t inside).eventually (by simp)).and
      ((continuousDerivative _ (regular t inside)).norm.eventually (gt_mem_nhds strict))
  have integrable (x) (inside : x ∈ tube) : IntervalIntegrable (fun t => F (x, t)) volume 0 1 :=
    segmentIntegrable (F := F) (point := x) fun t ht => (inside t ht).1.continuousAt
  filter_upwards [eventually_eventually_nhds.mpr neighborhood] with x near
  have inside : x ∈ tube := near.self_of_nhds
  have integrableDerivative : IntervalIntegrable (fun t => parameterDerivative F (x, t)) volume 0 1 :=
    segmentIntegrable (F := parameterDerivative F) (point := x) fun t ht =>
      continuousDerivative _ (inside t ht).1
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y, t)) (F' := fun y t => parameterDerivative F (y, t))
    (bound := fun _ => bound + 1) (show tube ∈ 𝓝 x from near) ?_ (integrable x inside)
    ?_ ?_ intervalIntegrable_const ?_
  · rw [uIoc_of_le zero_le_one]
    exact near.mono fun y hy => (integrable y hy).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact integrableDerivative.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t ht y hy => (hy t (Ioc_subset_Icc_self ht)).2.le
  rw [uIoc_of_le zero_le_one]
  refine Eventually.of_forall fun t ht y hy => ?_
  exact ((hy t (Ioc_subset_Icc_self ht)).1.differentiableAt one_ne_zero).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y))

theorem segmentAverageRegularity (order : ℕ) (F : E × ℝ → G)
    (regular : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ order F (point, t)) :
    ContDiffAt ℝ order (fun x => ∫ t in (0 : ℝ)..1, F (x, t)) point := by
  induction order generalizing G with
  | zero =>
    simp only [Nat.cast_zero] at regular ⊢
    have nearby : ∀ᶠ x in 𝓝 point, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 0 F (x, t) :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t inside =>
        (regular t inside).eventually (by simp)
    obtain ⟨U, neighborhood, onTube⟩ := eventually_iff_exists_mem.mp nearby
    exact contDiffAt_zero.mpr ⟨U, neighborhood,
      fun x inside => (continuousAverage F (onTube x inside)).continuousWithinAt⟩
  | succ order inductionHypothesis =>
    simp only [Nat.cast_succ] at regular ⊢
    rw [contDiffAt_succ_iff_hasFDerivAt]
    have derivative := averageDerivative F (point := point) fun t inside =>
      (regular t inside).of_le (by simp)
    refine ⟨_, eventually_iff_exists_mem.mp derivative, inductionHypothesis (parameterDerivative F) ?_⟩
    exact fun t inside => (regular t inside).fderiv_right_succ.clm_comp contDiffAt_const

end ParameterIntegral

-- 532:59-533:18 Hadamard's lemma, writing p = order + 1. The radial
-- coefficient has exactly the regularity left after one differentiation.
theorem p532_l59 (order : ℕ) (U : Set (Point m)) (convex : Convex ℝ U) (origin : 0 ∈ U)
    (f : Point m → ℝ) (vanishes : f 0 = 0)
    (smooth : ∀ x ∈ U, ContDiffAt ℝ ((order : ℕ∞ω) + 1) f x) :
    ∃ coefficients : Fin m → Point m → ℝ,
      (∀ i, ContDiffOn ℝ order (coefficients i) U ∧ coefficients i 0 = partialAt f i 0) ∧
      ∀ x ∈ U, f x = ∑ i, x i * coefficients i x := by
  let coefficients := fun i (x : Point m) => ∫ t in (0 : ℝ)..1, fderiv ℝ f (t • x) (p447_l32 i)
  have radialIdentity (x) (inside : x ∈ U) := p533_l19 f x vanishes fun t ht =>
    (smooth _ (convex.smul_mem_of_zero_mem origin inside ht)).of_le (by simp)
  refine ⟨coefficients, fun i => ⟨?_, (radialIdentity 0 origin).2 i⟩,
    fun x inside => (radialIdentity x inside).1⟩
  intro x inside
  apply ContDiffAt.contDiffWithinAt
  apply segmentAverageRegularity order
    (fun z : Point m × ℝ => fderiv ℝ f (z.2 • z.1) (p447_l32 i))
  intro t ht
  have derivative := (smooth _ (convex.smul_mem_of_zero_mem origin inside ht)).fderiv_right_succ
  exact (derivative.comp (x, t) (contDiffAt_snd.smul contDiffAt_fst)).clm_apply contDiffAt_const

-- 533:77-534:16 Apply radial factorization twice and substitute the second family of coefficients.
theorem p533_l77 (x g : Fin m → ℝ) (H : Fin m → Fin m → ℝ) (h : ∀ i, g i=∑ j, x j*H i j) :
    (∑ i, x i*g i)=∑ i, ∑ j, x i*x j*H i j := by simp_rw [h,Finset.mul_sum,mul_assoc]

-- 534:17-18 Averaging coefficient entries with their transpose preserves the quadratic value.
theorem p534_l17 (x : Fin m → ℝ) (H : Fin m → Fin m → ℝ) :
    (∑ i, ∑ j, x i*x j*((H i j+H j i)/2))=∑ i, ∑ j, x i*x j*H i j := by
  have e : (∑ i, ∑ j, x i*x j*H j i)=∑ i, ∑ j, x i*x j*H i j := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]; rw [e];ring

-- 534:19-23 The square with coefficient one has second derivative two.
theorem p534_l19_obstruction : deriv (deriv (fun x : ℝ => x^2)) 0=2 ∧ (2:ℝ)≠1 := by
  have e : deriv (fun x : ℝ => x^2) = fun x => 2*x := by funext x; simpa using ((hasDerivAt_id' x).pow 2).deriv
  rw [e]; exact ⟨by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).deriv,by norm_num⟩

-- 534:19-23 The second derivative of a monomial ax² is twice its quadratic coefficient.
theorem p534_l19_corrected (a : ℝ) : deriv (deriv (fun x : ℝ => a*x^2)) 0 / 2=a := by
  have e : deriv (fun x : ℝ => a*x^2)=fun x => a*(2*x) := by funext x; simpa using (((hasDerivAt_id' x).pow 2).const_mul a).deriv
  rw [e,(((hasDerivAt_id' (0:ℝ)).const_mul 2).const_mul a).deriv]; ring

-- 534:24-59 Nonsingularity survives a change of basis by congruence, so a residual pivot can be chosen after diagonalization.
theorem p534_l24 (A P : Matrix (Fin m) (Fin m) ℝ) (a : A.det≠0) (b : P.det≠0) : (P.transpose*A*P).det≠0 := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]; exact mul_ne_zero (mul_ne_zero b a) b

-- 534:60-535:5 One-coordinate update with t the current coordinate, b the off-diagonal contraction and a the nonzero diagonal coefficient.
def p534_l60 (a b t : ℝ) := √|a| * (t+b/a)

-- 535:6-56 Separating the pivot terms produces one signed square and the exact residual correction.
theorem p535_l06 (a b t : ℝ) (h : a≠0) : a*t^2+2*t*b = (if 0<a then 1 else -1)*(p534_l60 a b t)^2-b^2/a := by
  rw [p534_l60,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  rcases lt_or_gt_of_ne h with l|l
  · rw [if_neg (not_lt_of_ge l.le),abs_of_neg l]; field_simp; ring
  · rw [if_pos l,abs_of_pos l]; field_simp; ring

section MorseCoordinates
open MeasureTheory

private abbrev MorseForm (m : ℕ) := Point m →L[ℝ] Point m →L[ℝ] ℝ

private theorem alongRadii {P : Point m → Prop} (near : ∀ᶠ z in 𝓝 0, P z) :
    ∀ᶠ z in 𝓝 (0 : Point m), ∀ t ∈ Icc (0 : ℝ) 1, P (t • z) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have continuous : ContinuousAt (fun q : Point m × ℝ => q.2 • q.1) (0, t) :=
    continuousAt_snd.smul continuousAt_fst
  exact continuous.eventually (by simpa using near)

-- The radial identity of Hadamard's lemma also holds with values in the
-- dual space. We use it a second time, now on the differential itself.
private theorem radialIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Point m → E} {a : Point m} (smooth : ContDiffAt ℝ 1 f a) :
    ∀ᶠ z in 𝓝 (0 : Point m), f (a + z) - f a =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • z) z := by
  have near : ∀ᶠ z in 𝓝 (0 : Point m), ContDiffAt ℝ 1 f (a + z) :=
    (show ContinuousAt (fun z => a + z) 0 from continuousAt_const.add continuousAt_id).eventually
      (by simpa using smooth.eventually (by simp))
  filter_upwards [alongRadii near] with z hz
  have continuous : ContinuousOn (fun t : ℝ => fderiv ℝ f (a + t • z) z) (Icc 0 1) := by
    intro t ht
    have path : ContinuousAt (fun s : ℝ => a + s • z) t :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact (((hz t ht).continuousAt_fderiv one_ne_zero).comp_of_eq path rfl |>.clm_apply
      continuousAt_const).continuousWithinAt
  have derivative (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (a + s • z)) (fderiv ℝ f (a + t • z) z) t := by
    rw [uIcc_of_le zero_le_one] at ht
    simpa using! ((hz t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const z).const_add a)
  simpa using (integral_eq_sub_of_hasDerivAt derivative
    (continuous.intervalIntegrable_of_Icc zero_le_one)).symm

private theorem morseSmul {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {f : E → ℝ} {g : E → V}
    (scalar : ContDiffAt ℝ 1 f x) (vector : ContDiffAt ℝ 1 g x) :
    ContDiffAt ℝ 1 (fun z => f z • g z) x := scalar.smul vector

private theorem linearPostcomposition {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {f : E → V}
    (smooth : ContDiffAt ℝ 1 f x) (L : V → V) (bounded : IsBoundedLinearMap ℝ L) :
    ContDiffAt ℝ 1 (fun z => L (f z)) x :=
  bounded.contDiff.contDiffAt.comp x smooth

private theorem averageLinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : E) : (∫ t in (0 : ℝ)..1, t • v) = (2 : ℝ)⁻¹ • v := by
  rw [intervalIntegral.integral_smul_const (fun t : ℝ => t)]
  norm_num [integral_id]

set_option maxHeartbeats 600000 in
private theorem morseCoefficients {f : Point m → ℝ} {a : Point m}
    (smooth : ContDiffAt ℝ 3 f a) (critical : definition_8_6_4 f a) :
    ∃ B : Point m → MorseForm m, ContDiffAt ℝ 1 B 0 ∧
      (∀ z u v, B z u v = B z v u) ∧
      (∀ v, (∀ w, B 0 v w = 0) → v = 0) ∧
      ∀ᶠ z in 𝓝 0, f (a + z) - f a = B z z z := by
  obtain ⟨twice, stationary, nonsingular⟩ := critical
  let D := fderiv ℝ (fderiv ℝ f)
  let innerAverage := fun z : Point m => ∫ s in (0 : ℝ)..1, D (a + s • z)
  let H := fun z : Point m => ∫ t in (0 : ℝ)..1, t • innerAverage (t • z)
  let B := fun z => (2 : ℝ)⁻¹ • (H z + (H z).flip)
  have differential : ContDiffAt ℝ 2 (fderiv ℝ f) a := smooth.fderiv_right (by norm_num)
  have twiceSmooth : ContDiffAt ℝ 1 D a := differential.fderiv_right (by norm_num)
  have innerSmooth : ContDiffAt ℝ 1 innerAverage 0 := by
    apply segmentAverageRegularity 1 (fun q : Point m × ℝ => D (a + q.2 • q.1))
    intro t _
    have atPoint : ContDiffAt ℝ 1 D (a + t • (0 : Point m)) := by simpa using twiceSmooth
    exact atPoint.comp (0, t) (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_fst))
  have outerSmooth : ContDiffAt ℝ 1 H 0 := by
    apply segmentAverageRegularity 1 (fun q : Point m × ℝ => q.2 • innerAverage (q.2 • q.1))
    intro t _
    have atPoint : ContDiffAt ℝ 1 innerAverage (t • (0 : Point m)) := by simpa using innerSmooth
    exact morseSmul contDiffAt_snd (atPoint.comp (0, t) (contDiffAt_snd.smul contDiffAt_fst))
  have atZero (v w) : B 0 v w = (2 : ℝ)⁻¹ * D a v w := by
    have half : H 0 = (2 : ℝ)⁻¹ • D a := by
      have value : innerAverage 0 = D a := by simp [innerAverage]
      simp only [H, smul_zero, value]
      exact averageLinear (D a)
    have symmetry : D a w v = D a v w := twice.isSymmSndFDerivAt (by simp) w v
    simp [B, half, symmetry]
    ring
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · have flipped : ContDiffAt ℝ 1 (fun z => (H z).flip) 0 := by
      apply linearPostcomposition outerSmooth (fun L => L.flip)
      refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, 1, zero_lt_one, fun L => ?_⟩
      simp
    exact morseSmul (contDiffAt_const (c := (2 : ℝ)⁻¹)) (outerSmooth.add flipped)
  · intro z u v
    simp [B, add_comm]
  · intro v zero
    by_contra nonzero
    apply nonsingular
    apply (singularHessian_iff twice).mpr
    refine ⟨v, nonzero, fun w => ?_⟩
    have value := zero w
    rw [atZero] at value
    exact (mul_eq_zero.mp value).resolve_left (by norm_num)
  · have innerIdentity : ∀ᶠ z in 𝓝 (0 : Point m), fderiv ℝ f (a + z) = innerAverage z z := by
      have near : ∀ᶠ z in 𝓝 (0 : Point m), ContDiffAt ℝ 1 D (a + z) :=
        (show ContinuousAt (fun z => a + z) 0 from continuousAt_const.add continuousAt_id).eventually
          (by simpa using twiceSmooth.eventually (by simp))
      filter_upwards [radialIntegral (f := fderiv ℝ f) (differential.of_le (by norm_num)), alongRadii near]
        with z identity hz
      have integrable := segmentIntegrable (F := fun y : Point m × ℝ => D (a + y.2 • y.1))
          (point := z) (by
        intro s hs
        exact (hz s hs).continuousAt.comp_of_eq
          (continuousAt_const.add (continuousAt_snd.smul continuousAt_fst)) rfl)
      rw [stationary, sub_zero] at identity
      unfold innerAverage
      rw [ContinuousLinearMap.intervalIntegral_apply integrable]
      exact identity
    filter_upwards [radialIntegral (twice.of_le (by norm_num)), alongRadii innerIdentity,
      alongRadii (innerSmooth.eventually (by simp))] with z identity along regular
    have continuous : ContinuousOn (fun t : ℝ => t • innerAverage (t • z)) (Icc 0 1) := by
      intro t ht
      have path : ContinuousAt (fun s : ℝ => s • z) t := continuousAt_id.smul continuousAt_const
      exact (continuousAt_id.smul ((regular t ht).continuousAt.comp_of_eq path rfl)).continuousWithinAt
    have applied : ContinuousOn (fun t : ℝ => (t • innerAverage (t • z)) z) (Icc 0 1) :=
      continuous.clm_apply continuousOn_const
    have same : B z z z = H z z z := by simp [B]; ring
    rw [identity, same]
    unfold H
    rw [ContinuousLinearMap.intervalIntegral_apply (continuous.intervalIntegrable_of_Icc zero_le_one),
      ContinuousLinearMap.intervalIntegral_apply (applied.intervalIntegrable_of_Icc zero_le_one)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [along t ht, map_smul]
    rfl

-- Choose the initial linear coordinates so the constant form is diagonal.
-- Ordering these entries puts the negative squares first.
private theorem morseBasis (B : MorseForm m) (symmetric : ∀ u v, B u v = B v u)
    (regular : ∀ v, (∀ w, B v w = 0) → v = 0) :
    ∃ (basis : Module.Basis (Fin m) ℝ (Point m)) (k : ℕ), k ≤ m ∧
      (∀ i j, i ≠ j → B (basis i) (basis j) = 0) ∧
      (∀ i, B (basis i) (basis i) ≠ 0) ∧
      ∀ i, B (basis i) (basis i) < 0 ↔ i.val < k := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨original, orthogonal⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := B.toBilinForm) ⟨fun u v => symmetric u v⟩
  let index := finCongr (p447_l36 (m := m))
  let diagonal := fun i : Fin m => B (original (index.symm i)) (original (index.symm i))
  let order := Tuple.sort diagonal
  let change := index.trans order.symm
  let basis := original.reindex change
  have value (i) : basis i = original (change.symm i) := by simp [basis]
  have offDiagonal (i j) (different : i ≠ j) : B (basis i) (basis j) = 0 := by
    rw [value, value]
    exact orthogonal (change.symm.injective.ne different)
  have nonzero (i) : B (basis i) (basis i) ≠ 0 := by
    intro zero
    apply basis.ne_zero i
    apply regular
    have annihilates : (B (basis i)).toLinearMap = 0 := by
      apply basis.ext
      intro j
      by_cases same : i = j
      · subst j
        exact zero
      exact offDiagonal i j same
    exact fun w => DFunLike.congr_fun annihilates w
  let d := fun i => B (basis i) (basis i)
  have sorted : Monotone d := by
    intro i j le
    change B (basis i) (basis i) ≤ B (basis j) (basis j)
    rw [value, value]
    exact Tuple.monotone_sort diagonal le
  let positive := Finset.univ.filter fun i => 0 ≤ d i
  by_cases some : positive.Nonempty
  · let first := positive.min' some
    have nonnegative : 0 ≤ d first := (Finset.mem_filter.mp (positive.min'_mem some)).2
    refine ⟨basis, first.val, first.isLt.le, offDiagonal, nonzero, fun i => ?_⟩
    constructor
    · intro negative
      exact show i < first from lt_of_not_ge fun le =>
        (not_lt_of_ge (nonnegative.trans (sorted le))) negative
    · intro before
      apply lt_of_not_ge
      intro nonnegativeAtI
      have le : first ≤ i := positive.min'_le i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, nonnegativeAtI⟩)
      exact (not_lt_of_ge le) before
  · refine ⟨basis, m, le_rfl, offDiagonal, nonzero, fun i => iff_of_true ?_ i.isLt⟩
    exact lt_of_not_ge fun hi => some ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private def morseRemainder (B : Point m → MorseForm m) (e z : Point m) : MorseForm m :=
  B z - (B z e e)⁻¹ • (B z e).smulRight (B z e)

private def morseRow (B : Point m → MorseForm m) (e z : Point m) : Point m →L[ℝ] ℝ :=
  (√|B z e e|)⁻¹ • B z e

private theorem remainderValue (B : Point m → MorseForm m) (e z u v : Point m) :
    morseRemainder B e z u v = B z u v - (B z e e)⁻¹ * (B z e u * B z e v) := rfl

private theorem pivotSmooth {B : Point m → MorseForm m} {e : Point m}
    (smooth : ContDiffAt ℝ 1 B 0) (pivot : B 0 e e ≠ 0) :
    ContDiffAt ℝ 1 (morseRemainder B e) 0 ∧ ContDiffAt ℝ 1 (morseRow B e) 0 := by
  have row := smooth.clm_apply (contDiffAt_const (c := e))
  have diagonal := row.clm_apply (contDiffAt_const (c := e))
  have root := (diagonal.abs pivot).sqrt (abs_ne_zero.mpr pivot)
  have positive : √|B 0 e e| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr pivot)).ne'
  exact ⟨smooth.sub (morseSmul (diagonal.inv pivot) (row.smulRight row)),
    morseSmul (root.inv positive) row⟩

-- In (8.134) the numerator of the completed square is the whole pivot
-- row applied to the displacement. Divide it by the square root of the
-- absolute diagonal entry. Formula (8.135) leaves a symmetric residual.
private theorem pivotIdentity (B : Point m → MorseForm m) (e z v : Point m)
    (pivot : B z e e ≠ 0) :
    B z v v = (if B z e e < 0 then -(morseRow B e z v)^2 else (morseRow B e z v)^2) +
      morseRemainder B e z v v := by
  have row : morseRow B e z v = (√|B z e e|)⁻¹ * B z e v := rfl
  rw [remainderValue, row, mul_pow, inv_pow, Real.sq_sqrt (abs_nonneg _)]
  rcases lt_or_gt_of_ne pivot with negative | positive
  · rw [if_pos negative, abs_of_neg negative, inv_neg]
    ring
  · rw [if_neg positive.not_gt, abs_of_pos positive]
    ring

-- Keep the original displacement as the parameter of every coefficient.
-- Each step removes one basis vector from the residual form. At the
-- center the other rows are unchanged, so every later pivot is nonzero.
set_option maxHeartbeats 600000 in
private theorem completeMorseSquares (basis : Module.Basis (Fin m) ℝ (Point m)) (k : ℕ)
    (active : Finset (Fin m)) (B : Point m → MorseForm m)
    (smooth : ContDiffAt ℝ 1 B 0)
    (symmetric : ∀ z u v, B z u v = B z v u)
    (gone : ∀ᶠ z in 𝓝 0, ∀ i ∉ active, ∀ v, B z (basis i) v = 0)
    (diagonal : ∀ i ∈ active, ∀ j, i ≠ j → B 0 (basis i) (basis j) = 0)
    (nonzero : ∀ i ∈ active, B 0 (basis i) (basis i) ≠ 0)
    (sign : ∀ i ∈ active, B 0 (basis i) (basis i) < 0 ↔ i.val < k) :
    ∃ rows : Fin m → Point m → Point m →L[ℝ] ℝ,
      (∀ i ∈ active, ContDiffAt ℝ 1 (rows i) 0 ∧
        ∀ v, rows i 0 v = 0 ↔ B 0 (basis i) v = 0) ∧
      ∀ᶠ z in 𝓝 0, ∀ v, B z v v =
        ∑ i ∈ active, if i.val < k then -(rows i z v)^2 else (rows i z v)^2 := by
  induction active using Finset.induction_on generalizing B with
  | empty =>
    refine ⟨0, by simp, ?_⟩
    filter_upwards [gone] with z hz
    intro v
    rw [Finset.sum_empty]
    have zero : (B z v).toLinearMap = 0 := by
      apply basis.ext
      intro i
      exact (symmetric z v (basis i)).trans (hz i (Finset.notMem_empty _) v)
    exact DFunLike.congr_fun zero v
  | @insert j active fresh ih =>
    let e := basis j
    let R := morseRemainder B e
    have pivot : B 0 e e ≠ 0 := nonzero j (Finset.mem_insert_self _ _)
    have pivotSign : B 0 e e < 0 ↔ j.val < k := sign j (Finset.mem_insert_self _ _)
    have nearby : ∀ᶠ z in 𝓝 0, B z e e ≠ 0 ∧ (B z e e < 0 ↔ j.val < k) := by
      have continuous : ContinuousAt (fun z => B z e e) 0 :=
        (smooth.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
      rcases lt_or_gt_of_ne pivot with negative | positive
      · filter_upwards [continuous.eventually (gt_mem_nhds negative)] with z hz
        exact ⟨ne_of_lt hz, iff_of_true hz (pivotSign.mp negative)⟩
      · filter_upwards [continuous.eventually (lt_mem_nhds positive)] with z hz
        exact ⟨ne_of_gt hz, iff_of_false (not_lt_of_ge (le_of_lt hz))
          (mt pivotSign.mpr positive.not_gt)⟩
    have residualSymmetry (z u v) : R z u v = R z v u := by
      rw [remainderValue, remainderValue, symmetric z u v, mul_comm (B z e u)]
    have residualGone : ∀ᶠ z in 𝓝 0, ∀ i ∉ active, ∀ v, R z (basis i) v = 0 := by
      filter_upwards [gone, nearby] with z vanished hz
      intro i hi v
      rw [remainderValue]
      by_cases equal : i = j
      · subst i
        change B z e v - (B z e e)⁻¹ * (B z e e * B z e v) = 0
        rw [← mul_assoc, inv_mul_cancel₀ hz.1, one_mul, sub_self]
      have missing := vanished i (by simp [equal, hi])
      rw [missing, symmetric z e (basis i), missing, zero_mul, mul_zero, sub_zero]
    have distinct (i) (hi : i ∈ active) : i ≠ j := fun equal => fresh (equal ▸ hi)
    have unchanged (i) (hi : i ∈ active) (v) : R 0 (basis i) v = B 0 (basis i) v := by
      have zero : B 0 e (basis i) = 0 :=
        diagonal j (Finset.mem_insert_self _ _) i (distinct i hi).symm
      rw [remainderValue, zero, zero_mul, mul_zero, sub_zero]
    obtain ⟨residualSmooth, rowSmooth⟩ := pivotSmooth smooth pivot
    obtain ⟨rows, regular, sum⟩ := ih R residualSmooth residualSymmetry residualGone
      (fun i hi l h => (unchanged i hi _).trans (diagonal i (Finset.mem_insert_of_mem hi) l h))
      (fun i hi => by rw [unchanged i hi]; exact nonzero i (Finset.mem_insert_of_mem hi))
      (fun i hi => by rw [unchanged i hi]; exact sign i (Finset.mem_insert_of_mem hi))
    let allRows := fun i => if i = j then morseRow B e else rows i
    have oldRow (i) (hi : i ∈ active) : allRows i = rows i := if_neg (distinct i hi)
    have newRow : allRows j = morseRow B e := if_pos rfl
    refine ⟨allRows, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | old
      · rw [newRow]
        refine ⟨rowSmooth, fun v => ?_⟩
        change (√|B 0 e e|)⁻¹ * B 0 e v = 0 ↔ B 0 e v = 0
        exact mul_eq_zero_iff_left (inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr pivot)).ne')
      · rw [oldRow i old]
        exact ⟨(regular i old).1, fun v => (regular i old).2 v |>.trans
          (by rw [unchanged i old])⟩
    · filter_upwards [nearby, sum] with z hz representation
      intro v
      rw [Finset.sum_insert fresh, newRow, pivotIdentity B e z v hz.1, if_congr hz.2 rfl rfl,
        show morseRemainder B e z v v = _ from representation v]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [oldRow i hi]

-- The differential of each new coordinate at the origin is just its
-- row there. Terms from differentiating the coefficients multiply zero.
private theorem morseChart {B : Point m → MorseForm m}
    (smooth : ContDiffAt ℝ 1 B 0)
    (symmetric : ∀ z u v, B z u v = B z v u)
    (regular : ∀ v, (∀ w, B 0 v w = 0) → v = 0) :
    ∃ (k : ℕ) (chart : Point m → Point m), k ≤ m ∧ chart 0 = 0 ∧
      ContDiffAt ℝ 1 chart 0 ∧ (fderiv ℝ chart 0).IsInvertible ∧
      ∀ᶠ z in 𝓝 0, B z z z = p532_l40 k (chart z) := by
  obtain ⟨basis, k, bound, diagonal, nonzero, sign⟩ := morseBasis (B 0) (symmetric 0) regular
  obtain ⟨rows, rowData, sum⟩ := completeMorseSquares basis k Finset.univ B smooth symmetric
    (by simp) (fun i _ => diagonal i) (fun i _ => nonzero i) (fun i _ => sign i)
  have data (i) := rowData i (Finset.mem_univ _)
  let chart := fun z => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => rows i z z)
  have centered : chart 0 = 0 := by
    ext i
    exact map_zero (rows i 0)
  have chartSmooth : ContDiffAt ℝ 1 chart 0 :=
    contDiffAt_euclidean.mpr fun i => (data i).1.clm_apply contDiffAt_id
  refine ⟨k, chart, bound, centered, chartSmooth, ?_, ?_⟩
  · let A := fderiv ℝ chart 0
    have component (i : Fin m) (v : Point m) : A v i = rows i 0 v := by
      let P : Point m →L[ℝ] ℝ := EuclideanSpace.proj i
      have projected := P.hasFDerivAt.comp 0 (chartSmooth.differentiableAt one_ne_zero).hasFDerivAt
      have applied := ((data i).1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_id (𝕜 := ℝ) (0 : Point m))
      simpa [P, A] using DFunLike.congr_fun (projected.unique applied) v
    have kernel (v) (zero : A v = 0) : v = 0 := by
      apply regular
      have vanishes : (B 0 v).toLinearMap = 0 := by
        apply basis.ext
        intro i
        change B 0 v (basis i) = 0
        rw [symmetric, ← (data i).2 v, ← component, zero]
        rfl
      exact fun w => DFunLike.congr_fun vanishes w
    have injective : Function.Injective A := by
      intro u v same
      exact sub_eq_zero.mp (kernel (u - v) (by rw [map_sub, same, sub_self]))
    have bijective : Function.Bijective A :=
      ⟨injective, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp injective⟩
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap bijective).toContinuousLinearEquiv, rfl⟩
  · filter_upwards [sum] with z representation
    exact representation z

end MorseCoordinates

-- 533:62–535:56 Morse's lemma. Use the signed coordinates on the
-- translated neighborhood, invert them, then restore the base point.
theorem p533_l62 {G : Set (Point m)} {f : Point m → ℝ} {a : Point m}
    (openG : IsOpen G) (member : a ∈ G) (smooth : ContDiffOn ℝ 3 f G)
    (critical : definition_8_6_4 f a) :
    ∃ (k : ℕ) (V U : Set (Point m)) (g back : Point m → Point m),
      k ≤ m ∧ 0 ∈ V ∧ a ∈ U ∧ U ⊆ G ∧ definition_8_6_1 1 V U g back ∧
      g 0 = a ∧ ∀ y ∈ V, f (g y) = f a + p532_l40 k y := by
  obtain ⟨B, coefficientSmooth, symmetric, regular, expansion⟩ :=
    morseCoefficients (smooth.contDiffAt (openG.mem_nhds member)) critical
  obtain ⟨k, chart, bound, centered, chartSmooth, invertible, squares⟩ :=
    morseChart coefficientSmooth symmetric regular
  let region := {z | a + z ∈ G ∧ f (a + z) = f a + p532_l40 k (chart z)}
  have nearby : region ∈ 𝓝 (0 : Point m) := by
    have translate : ContinuousAt (fun z => a + z) 0 := continuousAt_const.add continuousAt_id
    have inside : ∀ᶠ z in 𝓝 (0 : Point m), a + z ∈ G :=
      translate.eventually (openG.mem_nhds (by simpa using member))
    filter_upwards [inside, expansion, squares] with z hz expand square
    exact ⟨hz, by rw [← square, ← expand, add_sub_cancel]⟩
  obtain ⟨W, V, inverse, zero, image, subset, equivalence, _⟩ :=
    theorem_8_6_1 nearby chartSmooth one_ne_zero invertible
  obtain ⟨openW, openV, intoV, intoW, left, right, forwardSmooth, inverseSmooth⟩ := equivalence
  let U := {x | x - a ∈ W}
  let g := fun y => a + inverse y
  let back := fun x => chart (x - a)
  have openU : IsOpen U := openW.preimage (continuous_id.sub continuous_const)
  have base : a ∈ U := by simpa [U] using zero
  have within : U ⊆ G := by
    intro x hx
    simpa using (subset (show x - a ∈ W from hx)).1
  have translateBack (y) : g y - a = inverse y := add_sub_cancel_left _ _
  refine ⟨k, V, U, g, back, bound, centered ▸ image, base, within, ?_, ?_, ?_⟩
  · refine ⟨openV, openU, ?_, ?_, ?_, ?_, contDiffOn_const.add inverseSmooth, ?_⟩
    · intro y hy
      change g y - a ∈ W
      rw [translateBack]
      exact intoW hy
    · exact fun _ hx => intoV hx
    · intro y hy
      change chart (g y - a) = y
      rw [translateBack, right hy]
    · intro x hx
      change a + inverse (chart (x - a)) = x
      rw [left hx, add_sub_cancel]
    · exact forwardSmooth.comp (contDiffOn_id.sub contDiffOn_const) (fun _ hx => hx)
  · have inverseZero := left zero
    rw [centered] at inverseZero
    exact congrArg (a + ·) inverseZero |>.trans (add_zero a)
  · intro y hy
    have value := (subset (intoW hy)).2
    rw [right hy] at value
    exact value

-- 535:59-60 The change of variables is (8.117); the cited (8.118) is its determinant.
theorem exercise_8_6_1 (radius : ℝ) (angles : Fin m → ℝ) :
    (fderiv ℝ (polarCoordinates m) (Fin.cons radius angles)).det =
      radius ^ m * ∏ j : Fin m, Real.sin (angles j) ^ (m - (j.val + 1)) := by
  simpa only [Fin.cons_zero, Fin.cons_succ] using (p522_l11 m (Fin.cons radius angles)).1

-- 535:61-67 A regular scalar level is a coordinate hyperplane after centering the value, with the kernel coordinates as remaining slots.
theorem exercise_8_6_2_a (f : Point m → ℝ) (x : Point m) (h : ContDiffAt ℝ 1 f x) (u : (fderiv ℝ f x).range=⊤) :
    ∃ e : OpenPartialHomeomorph (Point m) (ℝ × (fderiv ℝ f x).ker), x ∈ e.source ∧
      ∀ z, f z=f x ↔ (e z).1-f x=0 := by
  have d := h.hasStrictFDerivAt one_ne_zero
  exact ⟨d.implicitToOpenPartialHomeomorph f (fderiv ℝ f x) u,d.mem_implicitToOpenPartialHomeomorph_source u,fun z => by rw [d.implicitToOpenPartialHomeomorph_fst u,sub_eq_zero]⟩

-- Keep the kernel coordinates fixed and replace the transverse coordinate
-- by φ. This version of (a) has identity derivative at the center.
private theorem divideAtRegularZero (order : ℕ) {D : Set (Point m)} (domain : IsOpen D)
    {φ ψ : Point m → ℝ} (smoothψ : ContDiffOn ℝ (↑order + 1) ψ D)
    (vanishes : ∀ y ∈ D, φ y = 0 → ψ y = 0) {x : Point m} (inside : x ∈ D)
    (smoothφ : ContDiffAt ℝ (↑order + 1) φ x) (zero : φ x = 0)
    (regular : (fderiv ℝ φ x).range = ⊤) :
    ∃ quotient : Point m → ℝ, ContDiffAt ℝ order quotient x ∧
      ∀ᶠ y in 𝓝 x, ψ y = quotient y * φ y := by
  let L := fderiv ℝ φ x
  obtain ⟨normal, normalValue⟩ := LinearMap.range_eq_top.mp regular 1
  change L normal = 1 at normalValue
  let chart := fun y => y + (φ y - L y) • normal
  have coordinate (y) : L (chart y) = φ y := by
    simp only [chart, map_add, map_smul, normalValue, smul_eq_mul, mul_one]
    ring
  have chartSmooth : ContDiffAt ℝ (↑order + 1) chart x :=
    contDiffAt_id.add ((smoothφ.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have invertible : (fderiv ℝ chart x).IsInvertible := by
    have differential : HasFDerivAt φ L x := (smoothφ.differentiableAt (by simp)).hasFDerivAt
    have chartDerivative : HasFDerivAt chart
        (ContinuousLinearMap.id ℝ (Point m) + (L - L).smulRight normal) x :=
      (hasFDerivAt_id x).add ((differential.sub L.hasFDerivAt).smul_const normal)
    refine ⟨ContinuousLinearEquiv.refl ℝ (Point m), ?_⟩
    rw [chartDerivative.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp
  obtain ⟨U, V, inverse, center, imageCenter, within, chartData, _⟩ :=
    theorem_8_6_1 (f := chart) (p := order + 1) (domain.mem_nhds inside)
      (by simpa only [Nat.cast_succ] using chartSmooth) (by simp) invertible
  obtain ⟨openU, openV, _, intoU, leftInverse, rightInverse, _, inverseSmooth⟩ := chartData
  let transformed := ψ ∘ inverse
  have transformedSmooth (z) (inChart : z ∈ V) : ContDiffAt ℝ (↑order + 1) transformed z := by
    have smoothInverse := inverseSmooth.contDiffAt (openV.mem_nhds inChart)
    rw [Nat.cast_succ] at smoothInverse
    exact (smoothψ.contDiffAt (domain.mem_nhds (within (intoU inChart)))).comp z smoothInverse
  let projection := fun y => chart y - φ y • normal
  let segment := fun z : Point m × ℝ => chord (projection z.1) (φ z.1 • normal) z.2
  have segmentCenter (t) : segment (x, t) = chart x := by simp [segment, chord, projection, zero]
  have segmentSmooth (t) : ContDiffAt ℝ (↑order + 1) segment (x, t) := by
    have transverse : ContDiffAt ℝ (↑order + 1) (fun y => φ y • normal) x :=
      smoothφ.smul contDiffAt_const
    exact ((chartSmooth.sub transverse).comp (x, t) contDiffAt_fst).add
      (contDiffAt_snd.smul (transverse.comp (x, t) contDiffAt_fst))
  let integrand := fun z => fderiv ℝ transformed (segment z) normal
  let quotient := fun y => ∫ t in (0 : ℝ)..1, integrand (y, t)
  have tube : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, segment (y, t) ∈ V := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    exact (segmentSmooth t).continuousAt.eventually
      (openV.eventually_mem (by rw [segmentCenter]; exact imageCenter))
  refine ⟨quotient, segmentAverageRegularity order integrand ?_, ?_⟩
  · intro t _
    have smooth := transformedSmooth (segment (x, t)) (by rw [segmentCenter]; exact imageCenter)
    exact (smooth.fderiv_right_succ.comp (x, t)
      ((segmentSmooth t).of_le (by simp))).clm_apply contDiffAt_const
  filter_upwards [openU.eventually_mem center, tube] with y inSource along
  have onLevel : projection y ∈ V := by
    simpa [segment, chord] using along 0 (left_mem_Icc.mpr zero_le_one)
  have startsAtZero : transformed (projection y) = 0 := by
    apply vanishes _ (within (intoU onLevel))
    rw [← coordinate, rightInverse onLevel]
    simp [projection, map_sub, map_smul, coordinate, normalValue, smul_eq_mul]
  have alongDerivative (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s => transformed (segment (y, s))) (φ y * integrand (y, t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have derivative := ((transformedSmooth _ (along t ht)).differentiableAt (by simp)).hasFDerivAt
    simpa only [integrand, segment, map_smul, smul_eq_mul, Function.comp_def] using
      derivative.comp_hasDerivAt t (chord_deriv (projection y) (φ y • normal) t)
  have continuous : ContinuousOn (fun t => φ y * integrand (y, t)) (Icc 0 1) := by
    intro t ht
    have path : ContinuousAt (fun s => segment (y, s)) t :=
      (chord_deriv (projection y) (φ y • normal) t).continuousAt
    have derivativeAlongPath : ContinuousAt (fun s => fderiv ℝ transformed (segment (y, s))) t :=
      ((transformedSmooth _ (along t ht)).continuousAt_fderiv (by simp)).comp_of_eq path rfl
    exact (continuousAt_const.mul (derivativeAlongPath.clm_apply continuousAt_const)).continuousWithinAt
  have identity := integral_eq_sub_of_hasDerivAt alongDerivative
    (continuous.intervalIntegrable_of_Icc zero_le_one)
  have endpoint : segment (y, 1) = chart y := by simp [segment, chord, projection]
  have start : segment (y, 0) = projection y := by simp [segment, chord]
  rw [integral_const_mul, endpoint, start, startsAtZero, sub_zero, mul_comm] at identity
  simpa only [quotient, transformed, Function.comp_apply, leftInverse inSource] using identity.symm

-- If two continuous factors disagree, φ vanishes on a whole neighborhood.
-- This contradicts regularity, even when the factors themselves are only C⁰.
private theorem regularFactorUnique {φ ψ first second : Point m → ℝ} {x : Point m}
    (regular : (fderiv ℝ φ x).range = ⊤) (firstContinuous : ContinuousAt first x)
    (secondContinuous : ContinuousAt second x)
    (firstFactor : ∀ᶠ y in 𝓝 x, ψ y = first y * φ y)
    (secondFactor : ∀ᶠ y in 𝓝 x, ψ y = second y * φ y) : first x = second x := by
  by_contra different
  have locallyZero : φ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [firstFactor, secondFactor, (firstContinuous.sub secondContinuous).eventually_ne
      (sub_ne_zero.mpr different)] with y left right unequal
    exact (mul_eq_zero.mp (show (first y - second y) * φ y = 0 by
      rw [sub_mul, ← left, ← right, sub_self])).resolve_left unequal
  obtain ⟨v, mapsToOne⟩ := LinearMap.range_eq_top.mp regular 1
  change fderiv ℝ φ x v = 1 at mapsToOne
  rw [((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq locallyZero).fderiv] at mapsToOne
  exact zero_ne_one mapsToOne

-- 535:68-70 Write k = order + 1. Glue the ordinary quotient to its
-- transverse integral extensions; regularity is needed only at the zeros.
theorem exercise_8_6_2_b (order : ℕ) {D : Set (Point m)} (domain : IsOpen D)
    (φ ψ : Point m → ℝ) (smoothφ : ContDiffOn ℝ (↑order + 1) φ D)
    (smoothψ : ContDiffOn ℝ (↑order + 1) ψ D) (vanishes : ∀ x ∈ D, φ x = 0 → ψ x = 0)
    (regular : ∀ x ∈ D, φ x = 0 → (fderiv ℝ φ x).range = ⊤) :
    ∃ θ : Point m → ℝ, ContDiffOn ℝ order θ D ∧ ∀ x ∈ D, ψ x = θ x * φ x := by
  have localFactors (x) (inside : x ∈ D) : ∃ quotient : Point m → ℝ,
      ContDiffAt ℝ order quotient x ∧ ∀ᶠ y in 𝓝 x, ψ y = quotient y * φ y := by
    have smooth := smoothφ.contDiffAt (domain.mem_nhds inside)
    by_cases zero : φ x = 0
    · exact divideAtRegularZero order domain smoothψ vanishes inside smooth zero (regular x inside zero)
    refine ⟨ψ / φ, ((smoothψ.contDiffAt (domain.mem_nhds inside)).div smooth zero).of_le
      (by simp), ?_⟩
    filter_upwards [smooth.continuousAt.eventually_ne zero] with y nonzero
    exact (div_mul_cancel₀ (ψ y) nonzero).symm
  choose! quotient smooth factor using localFactors
  refine ⟨fun x => quotient x x, ?_, fun x inside => (factor x inside).self_of_nhds⟩
  intro x inside
  apply ContDiffAt.contDiffWithinAt
  apply (smooth x inside).congr_of_eventuallyEq
  filter_upwards [domain.eventually_mem inside, (smooth x inside).eventually (by simp),
    eventually_eventually_nhds.mpr (factor x inside)] with y inDomain nearby agrees
  by_cases zero : φ y = 0
  · exact regularFactorUnique (regular y inDomain zero) (smooth y inDomain).continuousAt
      nearby.continuousAt (factor y inDomain) agrees
  exact mul_right_cancel₀ zero ((factor y inDomain).self_of_nhds.symm.trans agrees.self_of_nhds)

-- 535:71-536:5 The real Cauchy–Riemann matrix has determinant a²+b², zero exactly for the zero differential.
theorem exercise_8_6_3_a (a b : ℝ) : Matrix.det !![a,b;-b,a]=0 ↔ a=0 ∧ b=0 := by
  rw [Matrix.det_fin_two]; simp; constructor
  · intro h; constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
  rintro ⟨rfl,rfl⟩; norm_num

-- 536:6-7 For nonzero CR differential the local inverse differential is again of CR shape.
theorem exercise_8_6_3_b (a b : ℝ) (h : a≠0 ∨ b≠0) : let d := a^2+b^2
    !![a,b;-b,a]*!![a/d,-b/d;b/d,a/d] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro d; have t : d ≠ 0 := by unfold d; rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> unfold d <;> ring

-- 536:8-11 The system of all coordinate projections is the identity.
theorem exercise_8_6_4_a (x : Point m) : definition_8_6_2 id x := ⟨Eventually.of_forall fun _ => continuousAt_id,fun _ _ h => h⟩

-- 536:12-13 The relation y−f(x) vanishes on the augmented map but not on any full neighborhood.
theorem exercise_8_6_4_b (f : Point m → ℝ) (x : Point m) (c : Continuous f) : p528_l28 (fun u => (u,f u)) x := by
  intro h
  have k := h.2 (fun z => z.2-f z.1) (Eventually.of_forall fun _ => (continuous_snd.sub (c.comp continuous_fst)).continuousAt) (Eventually.of_forall fun _ => sub_self _)
  obtain ⟨δ,d,e⟩ := Metric.eventually_nhds_iff.mp k
  have q := e (y := (x,f x+δ/2)) (by simp [Prod.dist_eq,Real.dist_eq,abs_of_pos d,d] <;> linarith)
  dsimp at q;linarith

-- 536:20-29 Any function factors through square regular coordinates by composing with the local inverse.
theorem exercise_8_6_4_d (f : Point m → Point m) (x : Point m) (h : ContDiffAt ℝ 1 f x) (i : (fderiv ℝ f x).IsInvertible) (q : Point m → ℝ) :
    ∃ F : Point m → ℝ, ∀ᶠ z in 𝓝 x, q z=F (f z) := by
  obtain ⟨A,B,g,a,b,_,⟨o,_,_,_,s,_⟩,_⟩ := theorem_8_6_1 univ_mem h one_ne_zero i
  exact ⟨q ∘ g,(o.eventually_mem a).mono fun z hz => congrArg q (s hz).symm⟩

-- 536:30-34 The augmented derivative at zero projects onto the horizontal line, yet the second output does not factor through the first.
theorem exercise_8_6_4_e_obstruction : HasFDerivAt (fun p : ℝ × ℝ => (p.1,p.2^2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) (0,0) ∧
    ¬∃ g : ℝ → ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), p.2^2=g p.1 := by
  have a := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),(0:ℝ)))).pow 2
  have b : HasFDerivAt (fun p : ℝ × ℝ => p.2^2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0,0) := by simpa using a
  refine ⟨hasFDerivAt_fst.prodMk b,?_⟩
  rintro ⟨g,h⟩; have z := h.self_of_nhds
  obtain ⟨r,hr,e⟩ := Metric.eventually_nhds_iff.mp h
  have q := e (y := (0,r/2)) (by simp [Prod.dist_eq,Real.dist_eq,abs_of_pos hr,hr] <;> linarith)
  dsimp at z q; nlinarith

-- 536:35-42 After completion, independence of the extra variables follows only with the neighborhood rank condition.
abbrev hint_8_6_4_e := @remark_8_6_2

-- 536:30–42. The k independent functions need full rank only at x.
-- For the augmented list the corrected rank condition holds nearby.
theorem exercise_8_6_4_e_corrected (f : Point m → Point k) (q : Point m → ℝ)
    (x : Point m) (smooth : ContDiffAt ℝ 1 f x) (extra : ContDiffAt ℝ 1 q x)
    (full : p523_l10 f x = k) (rank : ∀ᶠ y in 𝓝 x, p523_l10 (fun z => (f z,q z)) y = k) :
    ∃ g : Point k → ℝ, ContDiffAt ℝ 1 g (f x) ∧ ∀ᶠ y in 𝓝 x, q y = g (f y) := by
  have nearby := ((smooth.prodMk extra).eventually (by simp)).and rank
  refine localFactorThroughCoordinates (p := 1) nearby (by simp) ?_ full ?_
  · exact fun _ h => h.1.contDiffWithinAt
  exact fun _ h => h.2

-- 536:43-44 Choose preimages of a basis of the initial range. Their differential images remain independent nearby.
theorem exercise_8_6_5 (f : Point m → Point n) (x : Point m) (h : ContDiffAt ℝ 1 f x) :
    ∀ᶠ y in 𝓝 x, p523_l10 f x ≤ p523_l10 f y := by
  let A := fderiv ℝ f x
  let b := Module.finBasis ℝ A.range
  choose u hu using fun i => (b i).property
  have e : LinearIndependent ℝ (fun i => A (u i)) := by
    have hval (i) : A (u i) = (b i).val := hu i
    simp_rw [hval]; exact b.linearIndependent.map' A.range.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have c : ContinuousAt (fun y i => fderiv ℝ f y (u i)) x := continuousAt_pi.mpr fun _ =>
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [c.eventually e.eventually] with y hy
  let v := fun i => (⟨fderiv ℝ f y (u i),u i,rfl⟩ : (fderiv ℝ f y).range)
  have j : LinearIndependent ℝ v := LinearIndependent.of_comp (fderiv ℝ f y).range.subtype hy
  simpa [p523_l10,A] using j.fintype_card_le_finrank

-- The coefficient of the square at the critical point is half the second
-- derivative. In one variable the quotient rule for limits suffices.
private def squareCoefficient (f : ℝ → ℝ) (a : ℝ) :=
  Function.update (fun x => (f x - f a) / (x - a)^2) a (deriv (deriv f) a / 2)

private theorem squareCoefficientContinuous (f : ℝ → ℝ) (a : ℝ)
    (smooth : ContDiffAt ℝ 3 f a) (stationary : deriv f a = 0) :
    ContinuousAt (squareCoefficient f a) a := by
  have second : DifferentiableAt ℝ (deriv f) a :=
    (smooth.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  apply continuousAt_update_same.mpr
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := deriv f) (g' := fun x => 2 * (x - a))
  · filter_upwards [(smooth.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds] with x regular
    exact (regular.differentiableAt (by norm_num)).hasDerivAt.sub_const _
  · filter_upwards with x
    simpa using (((hasDerivAt_id' x).sub_const a).fun_pow 2)
  · filter_upwards [self_mem_nhdsWithin] with x distinct
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr distinct)
  · simpa using (smooth.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub_const (f a)
  · simpa using (((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).mono_left nhdsWithin_le_nhds).sub_const a).pow 2
  · apply ((hasDerivAt_iff_tendsto_slope.mp second.hasDerivAt).div_const 2).congr'
    filter_upwards with x
    rw [slope_def_field, stationary, sub_zero, div_div, mul_comm (x - a)]

private theorem scalarMorseCoordinate (f : ℝ → ℝ) (a sign : ℝ)
    (smooth : ContDiffAt ℝ 3 f a) (stationary : deriv f a = 0)
    (positive : 0 < sign * (deriv (deriv f) a / 2)) :
    ∃ coordinate : ℝ → ℝ, coordinate a = 0 ∧ ContDiffAt ℝ 1 coordinate a ∧
      deriv coordinate a ≠ 0 ∧ ∀ᶠ x in 𝓝 a, coordinate x ^ 2 = sign * (f x - f a) := by
  let coefficient := squareCoefficient f a
  let scale := fun x => Real.sqrt (sign * coefficient x)
  let coordinate := fun x => (x - a) * scale x
  have atCenter : coefficient a = deriv (deriv f) a / 2 := by simp [coefficient, squareCoefficient]
  have continuousCoefficient : ContinuousAt coefficient a := squareCoefficientContinuous f a smooth stationary
  have scalePositive : 0 < sign * coefficient a := by rwa [atCenter]
  have scaleContinuous : ContinuousAt scale a := (continuousAt_const.mul continuousCoefficient).sqrt
  have coordinateDerivative : HasDerivAt coordinate (scale a) a := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (scaleContinuous.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with x distinct
    have nonzero := sub_ne_zero.mpr (show x ≠ a from distinct)
    simp [slope_def_field, coordinate, nonzero]
  have centerScale : scale a ≠ 0 := (Real.sqrt_pos.2 scalePositive).ne'
  obtain ⟨U, within, openU, center⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (smooth.eventually (by norm_num))
      ((continuousAt_const.mul continuousCoefficient).eventually (lt_mem_nhds scalePositive)))
  have signedPositive (x) (inside : x ∈ U) : 0 < sign * coefficient x := (within inside).2
  have regular (x) (inside : x ∈ U) : ContDiffAt ℝ 3 f x := (within inside).1
  have away (x : ℝ) (distinct : x ≠ a) : coefficient =ᶠ[𝓝 x] fun y => (f y - f a) / (y - a)^2 := by
    filter_upwards [isOpen_ne.mem_nhds distinct] with y different
    exact Function.update_of_ne different _ _
  have scaleDifferentiable (x) (inside : x ∈ U) (distinct : x ≠ a) : DifferentiableAt ℝ scale x := by
    have quotient : DifferentiableAt ℝ coefficient x :=
      ((((regular x inside).differentiableAt (by norm_num)).sub_const (f a)).div
        ((differentiableAt_id.sub_const a).pow 2) (pow_ne_zero _ (sub_ne_zero.mpr distinct))).congr_of_eventuallyEq
          (away x distinct)
    exact (quotient.const_mul sign).sqrt (signedPositive x inside).ne'
  have square (x) (inside : x ∈ U) : coordinate x ^ 2 = sign * (f x - f a) := by
    have scaleSquare : scale x ^ 2 = sign * coefficient x := Real.sq_sqrt (signedPositive x inside).le
    rw [show coordinate x = (x - a) * scale x from rfl, mul_pow, scaleSquare]
    by_cases distinct : x = a
    · simp [distinct]
    rw [(away x distinct).self_of_nhds]
    field_simp [sub_ne_zero.mpr distinct]
  have differentiable (x) (inside : x ∈ U) : DifferentiableAt ℝ coordinate x := by
    by_cases distinct : x = a
    · subst x; exact coordinateDerivative.differentiableAt
    exact (differentiableAt_id.sub_const a).mul (scaleDifferentiable x inside distinct)
  -- Differentiate the square off the center. Cancelling x-a gives a
  -- continuous expression in the divided difference of f' even at a.
  have derivativeFormula (x) (inside : x ∈ U) :
      deriv coordinate x = sign * dslope (deriv f) a x / (2 * scale x) := by
    have nonzeroScale : scale x ≠ 0 := (Real.sqrt_pos.2 (signedPositive x inside)).ne'
    apply (eq_div_iff (mul_ne_zero two_ne_zero nonzeroScale)).mpr
    by_cases distinct : x = a
    · subst x
      rw [coordinateDerivative.deriv, dslope_same]
      have scaleSquare : scale a ^ 2 = sign * (deriv (deriv f) a / 2) := by
        rw [← atCenter]
        exact Real.sq_sqrt scalePositive.le
      nlinarith
    have squareRule : HasDerivAt (fun y => coordinate y ^ 2) (sign * deriv f x) x :=
      (((regular x inside).differentiableAt (by norm_num)).hasDerivAt.sub_const
        (f a) |>.const_mul sign).congr_of_eventuallyEq
          (Eventually.mono (openU.mem_nhds inside) fun y membership => square y membership)
    have equality := ((differentiable x inside).hasDerivAt.fun_pow 2).unique squareRule
    norm_num only [coordinate, Nat.cast_ofNat, Nat.reduceSub, pow_one] at equality
    rw [dslope_of_ne _ distinct, slope_def_field, stationary, sub_zero]
    field_simp [sub_ne_zero.mpr distinct]
    linear_combination equality
  have continuousDerivative : ContinuousOn (deriv coordinate) U := by
    have continuousScale : ContinuousOn scale U := by
      intro x inside
      by_cases distinct : x = a
      · subst x; exact scaleContinuous.continuousWithinAt
      exact (scaleDifferentiable x inside distinct).continuousAt.continuousWithinAt
    have continuousSlope : ContinuousOn (dslope (deriv f) a) U := by
      intro x inside
      have derivativeRegular := ((regular x inside).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
      by_cases distinct : x = a
      · subst x; exact (continuousAt_dslope_same.mpr derivativeRegular).continuousWithinAt
      exact ((continuousAt_dslope_of_ne distinct).mpr derivativeRegular.continuousAt).continuousWithinAt
    exact ((continuousOn_const.mul continuousSlope).div (continuousOn_const.mul continuousScale)
      (fun x inside => mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (signedPositive x inside)).ne')).congr
        derivativeFormula
  have smoothCoordinate : ContDiffOn ℝ 1 coordinate U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen openU]
    exact ⟨fun x inside => (differentiable x inside).differentiableWithinAt,
      by simp, contDiffOn_zero.mpr continuousDerivative⟩
  exact ⟨coordinate, by simp [coordinate], smoothCoordinate.contDiffAt (openU.mem_nhds center),
    coordinateDerivative.deriv.symm ▸ centerScale, Eventually.mono (openU.mem_nhds center)
      fun x membership => square x membership⟩

-- 536:45 Direct one-dimensional Morse reduction, with the critical value retained.
theorem exercise_8_6_6_a (f : ℝ → ℝ) (a : ℝ) (smooth : ContDiffAt ℝ 3 f a)
    (stationary : deriv f a = 0) (nondegenerate : deriv (deriv f) a ≠ 0) :
    ∃ U V inverse coordinate, a ∈ U ∧ (0 : ℝ) ∈ V ∧ definition_8_6_1 1 V U inverse coordinate ∧
      inverse 0 = a ∧ ∀ y ∈ V, f (inverse y) = f a + if 0 < deriv (deriv f) a then y^2 else -(y^2) := by
  let sign : ℝ := if 0 < deriv (deriv f) a then 1 else -1
  have positive : 0 < sign * (deriv (deriv f) a / 2) := by
    rcases lt_or_gt_of_ne nondegenerate with negative | positive
    · rw [show sign = -1 from if_neg negative.not_gt]; linarith
    · rw [show sign = 1 from if_pos positive]; linarith
  obtain ⟨coordinate, origin, regular, nonzero, square⟩ :=
    scalarMorseCoordinate f a sign smooth stationary positive
  obtain ⟨U, V, inverse, source, target, within, chart, _⟩ := theorem_8_6_1 (p := 1)
    square regular one_ne_zero (scalarUnit _ nonzero)
  obtain ⟨openU, openV, forward, backward, left, right, smoothForward, smoothBackward⟩ := chart
  refine ⟨U, V, inverse, coordinate, source, origin ▸ target,
    ⟨openV, openU, backward, forward, right, left, smoothBackward, smoothForward⟩,
    by rw [← origin, left source], ?_⟩
  intro y inside
  have identity : coordinate (inverse y) ^ 2 = sign * (f (inverse y) - f a) := within (backward inside)
  rw [right inside] at identity
  by_cases minimum : 0 < deriv (deriv f) a <;> simp [sign, minimum] at identity ⊢ <;> linarith

-- 536:48-48 The cubic has vanishing second derivative at zero.
theorem exercise_8_6_6_b_i : deriv (deriv (fun x : ℝ => x^3)) 0=0 := by
  have e : deriv (fun x : ℝ => x^3) = fun x => 3*x^2 := by funext x;simpa using ((hasDerivAt_id' x).pow 3).deriv
  rw [e]; simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul 3).deriv

private lemma phaseLimit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (a+n*(2*Real.pi))⁻¹) atTop (𝓝[≠] 0) := by
  have h : Tendsto (fun n : ℕ => a+n*(2*Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  exact tendsto_nhdsWithin_iff.mpr ⟨h.inv_tendsto_atTop,Eventually.of_forall fun n =>
    inv_ne_zero (show a+n*(2*Real.pi)≠0 by positivity)⟩

-- 536:49-50 Distinct limits along reciprocal phases contradict differentiability of the zero extension.
theorem exercise_8_6_6_b_ii : ¬ DifferentiableAt ℝ (fun x : ℝ => x*Real.sin x⁻¹) 0 := by
  intro d
  have k (a : ℝ) (ha : 0 < a) : deriv (fun x : ℝ => x*Real.sin x⁻¹) 0 = Real.sin a := by
    apply tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.mp d.hasDerivAt).comp (phaseLimit a ha))
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    have h : a+n*(2*Real.pi) ≠ 0 := by positivity
    simp [Function.comp_apply,slope_def_field,Real.sin_add_nat_mul_two_pi,h]; field_simp
  have u := (k (Real.pi/2) (by positivity)).symm.trans (k (2*Real.pi-Real.pi/2) (by linarith [Real.pi_pos]))
  norm_num [Real.sin_sub] at u

-- 536:51-52 All reciprocal full turns are minima. Their stationary derivatives force any second derivative at zero to vanish.
theorem exercise_8_6_6_b_iii : let f := fun x : ℝ => Real.exp (-(x⁻¹)^2)*(Real.sin x⁻¹)^2
    deriv f 0 = 0 ∧ ∀ a : ℝ, HasDerivAt (deriv f) a 0 → a = 0 := by
  intro f
  have k (x : ℝ) (h : Real.sin x⁻¹ = 0) : deriv f x = 0 := by
    apply IsLocalMin.deriv_eq_zero
    filter_upwards with y
    change f x ≤ f y
    simp only [f,h,zero_pow (by decide : 2 ≠ 0),mul_zero]; positivity
  have z := k 0 (by simp)
  refine ⟨z,fun a d => ?_⟩
  apply tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.mp d).comp (phaseLimit (2*Real.pi) (by positivity)))
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have r := k (2*Real.pi+n*(2*Real.pi))⁻¹ (by simp [Real.sin_add_nat_mul_two_pi])
  simp [Function.comp_apply,slope_def_field,z,r]

-- 536:53-53 The monkey saddle Hessian [[6x,−6y],[−6y,−6x]] vanishes at the origin.
theorem exercise_8_6_6_b_iv : let H := fun x y : ℝ => !![6*x,-6*y;-6*y,-6*x]
    H 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by intro H; ext i j; fin_cases i <;> fin_cases j <;> simp [H]

-- 536:54-54 The ridge x² has a null y direction and Hessian determinant zero.
theorem exercise_8_6_6_b_v : Matrix.det !![(2:ℝ),0;0,0] = 0 := by norm_num [Matrix.det_fin_two]

-- 536:55-56 A C² function with invertible gradient differential has an isolated critical point.
theorem exercise_8_6_6_c (f : Point m → ℝ) (x : Point m) (h : ContDiffAt ℝ 2 f x) (u : (fderiv ℝ (gradient f) x).IsInvertible)
    (z : gradient f x=0) : ∀ᶠ y in 𝓝 x, gradient f y=0 → y=x := by
  obtain ⟨g,a,_⟩ := exercise_8_5_2_b f x h u
  filter_upwards [a] with y hy k; rw [← hy,k,← z,a.self_of_nhds]

-- 536:57-537:5 For any two diagonalizations of the same Hessian quadratic form the negative counts coincide by inertia.
theorem exercise_8_6_6_d (Q : QuadraticForm ℝ (Point m)) (a b : Fin m → ℝ)
    (u : Q.Equivalent (QuadraticMap.weightedSumSquares ℝ a)) (v : Q.Equivalent (QuadraticMap.weightedSumSquares ℝ b)) :
    {i | a i < 0}.ncard={i | b i < 0}.ncard :=
  (QuadraticForm.sigNeg_of_equiv_weightedSumSquares u).symm.trans (QuadraticForm.sigNeg_of_equiv_weightedSumSquares v)

abbrev NondegenerateCritical := @definition_8_6_4
abbrev CriticalTaylorExpansion := @p532_l21
abbrev MorseNormalForm := @p532_l40
abbrev RadialFactors := @p533_l19
abbrev HadamardFactorization := @p532_l59
abbrev DoubleFactor := @p533_l77
abbrev SymmetricFactor := @p534_l17
abbrev SquareHessianMismatch := @p534_l19_obstruction
abbrev HalfHessian := @p534_l19_corrected
abbrev HessianCongruence := @p534_l24
abbrev MorsePivot := @p534_l60
abbrev MorseLemma := @p533_l62
abbrev CompletePivotSquare := @p535_l06
abbrev PolarDeterminantExercise := @exercise_8_6_1
abbrev LevelCoordinate := @exercise_8_6_2_a
abbrev RegularDivision := @exercise_8_6_2_b
abbrev CauchyRiemannZero := @exercise_8_6_3_a
abbrev CauchyRiemannInverse := @exercise_8_6_3_b
abbrev CoordinateIndependence := @exercise_8_6_4_a
abbrev AppendedDependence := @exercise_8_6_4_b
abbrev CoordinateExpression := @exercise_8_6_4_d
abbrev PointRankFailure := @exercise_8_6_4_e_obstruction
abbrev FactorThroughIndependentFunctions := @exercise_8_6_4_e_corrected
abbrev FibreHint := @hint_8_6_4_e
abbrev RankLowerSemicontinuity := @exercise_8_6_5
abbrev OneDimensionalMorse := @exercise_8_6_6_a
abbrev CubicDegeneracy := @exercise_8_6_6_b_i
abbrev ReciprocalPhaseFailure := @exercise_8_6_6_b_ii
abbrev DampedSineDegeneracy := @exercise_8_6_6_b_iii
abbrev MonkeySaddleDegenerate := @exercise_8_6_6_b_iv
abbrev RidgeDegeneracy := @exercise_8_6_6_b_v
abbrev IsolatedCritical := @exercise_8_6_6_c
abbrev MorseIndex := @exercise_8_6_6_d

end
end Zorich.MathematicalAnalysis1.Chapter08
