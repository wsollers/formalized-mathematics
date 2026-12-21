import Zorich.MathematicalAnalysis1.Chapter08.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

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
abbrev DoubleFactor := @p533_l77
abbrev SymmetricFactor := @p534_l17
abbrev SquareHessianMismatch := @p534_l19_obstruction
abbrev HalfHessian := @p534_l19_corrected
abbrev HessianCongruence := @p534_l24
abbrev MorsePivot := @p534_l60
abbrev CompletePivotSquare := @p535_l06
abbrev PolarDeterminantExercise := @exercise_8_6_1
abbrev LevelCoordinate := @exercise_8_6_2_a
abbrev CauchyRiemannZero := @exercise_8_6_3_a
abbrev CauchyRiemannInverse := @exercise_8_6_3_b
abbrev CoordinateIndependence := @exercise_8_6_4_a
abbrev AppendedDependence := @exercise_8_6_4_b
abbrev CoordinateExpression := @exercise_8_6_4_d
abbrev PointRankFailure := @exercise_8_6_4_e_obstruction
abbrev FibreHint := @hint_8_6_4_e
abbrev RankLowerSemicontinuity := @exercise_8_6_5
abbrev CubicDegeneracy := @exercise_8_6_6_b_i
abbrev ReciprocalPhaseFailure := @exercise_8_6_6_b_ii
abbrev DampedSineDegeneracy := @exercise_8_6_6_b_iii
abbrev MonkeySaddleDegenerate := @exercise_8_6_6_b_iv
abbrev RidgeDegeneracy := @exercise_8_6_6_b_v
abbrev IsolatedCritical := @exercise_8_6_6_c
abbrev MorseIndex := @exercise_8_6_6_d

end
end Zorich.MathematicalAnalysis1.Chapter08
