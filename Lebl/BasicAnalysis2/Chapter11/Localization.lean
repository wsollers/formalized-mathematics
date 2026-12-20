import Lebl.BasicAnalysis2.Chapter11.Fourier

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set MeasureTheory Metric
open scoped Real Topology

def p200_l71 (N : ℕ) (x : ℝ) := ∑ n ∈ frequencies N, Mode n x
abbrev Dirichlet := p200_l71 -- 200:71-76 The symmetric kernel contains exactly the frequencies from minus N to N.
theorem peakStep (n : ℕ) : frequencies (n+1) =
    insert (-(n:ℤ)-1) (insert ((n:ℤ)+1) (frequencies n)) := by
  ext; simp [frequencies] <;> omega
theorem p200_l83 (N : ℕ) (x : ℝ) :
    (phase x-1)*Dirichlet N x = Mode ((N:ℤ)+1) x-Mode (-(N:ℤ)) x := by
  have k (m : ℤ) : phase x * Mode m x = Mode (m+1) x := by
    simp [Mode,p192_l17,add_mul,phaseAdd]; ring
  induction N with
  | zero => simp [Dirichlet,p200_l71,frequencies,Mode,p192_l17,phase]
  | succ n ih =>
    unfold Dirichlet p200_l71 at *
    rw [peakStep,Finset.sum_insert (by simp [frequencies] <;> omega),
      Finset.sum_insert (by simp [frequencies] <;> omega),mul_add,mul_add,ih,sub_mul,sub_mul,k,k]
    push_cast; rw [sub_add_cancel,neg_add,← sub_eq_add_neg]; ring
abbrev KernelTelescoping := p200_l83 -- 200:81-86 Multiplying by the one-step difference leaves only the two edge modes.

theorem p200_l77 (N : ℕ) (x : ℝ) (h : Real.sin (x/2) ≠ 0) :
    Dirichlet N x = ↑(Real.sin (((N:ℝ)+1/2)*x)/Real.sin (x/2)) := by
  have pair (u : ℝ) : phase u-phase (-u) = 2*Complex.I*(Real.sin u:ℂ) := by
    unfold phase; rw [Complex.exp_mul_I,Complex.exp_mul_I]; simp; ring
  have k := congrArg (fun v => phase (-(x/2))*v) (p200_l83 N x)
  change phase _*((phase x-1)*Dirichlet N x) = _ at k
  rw [← mul_assoc,mul_sub,← phaseAdd,mul_one,show -(x/2)+x = x/2 by ring,pair,
    mul_sub,Mode,p192_l17,p192_l17,← phaseAdd,← phaseAdd] at k
  push_cast at k
  rw [show -(x/2)+((N:ℝ)+1)*x = ((N:ℝ)+1/2)*x by ring,
    show -(x/2)+(-(N:ℝ))*x = -(((N:ℝ)+1/2)*x) by ring,pair] at k
  rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr h)]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero)
  convert k using 1 <;> push_cast <;> ring
abbrev SineQuotient := p200_l77 -- 200:77-86 The apparent poles disappear when the kernel is written as a finite sum.

theorem p201_l58 (N : ℕ) : Continuous (Dirichlet N) ∧ Function.Periodic (Dirichlet N) Turn ∧
    Dirichlet N 0 = 2*N+1 := by
  refine ⟨by unfold Dirichlet p200_l71 Mode p192_l17 phase; fun_prop,fun x =>
    Finset.sum_congr rfl fun i _ => p192_l52 i x,?_⟩
  induction N with
  | zero => simp [Dirichlet,p200_l71,frequencies,Mode,p192_l17,phase]
  | succ n ih =>
    unfold Dirichlet p200_l71 at *
    rw [peakStep,Finset.sum_insert (by simp [frequencies] <;> omega),
      Finset.sum_insert (by simp [frequencies] <;> omega),ih]
    simp [Mode,p192_l17,phase]; ring
abbrev KernelCenter := p201_l58 -- 201:57-63 Continuous periodic kernels with central height growing linearly.

theorem p201_l59 (N : ℕ) {t : ℝ} (h : Real.sin (t/2) ≠ 0) :
    ‖Dirichlet N t‖ ≤ 1/|Real.sin (t/2)| := by
  rw [p200_l77 N t h,Complex.norm_real,Real.norm_eq_abs,abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
abbrev OffCenterKernelBound := @p201_l59 -- 201:58-61 The oscillating numerator gives a frequency-independent envelope off the central congruence class.

theorem p192_l56 (n : ℤ) : (∫ x in -π..π, Mode n x) = if n = 0 then (Turn:ℂ) else 0 := by
  by_cases h : n = 0
  · simp [h,Mode,p192_l17,phase,Turn]; ring
  rw [if_neg h]
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun x _ => (p192_l36 n x).1)
    (Continuous.intervalIntegrable (by unfold Mode p192_l17 phase; fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul,show Mode n π = Mode n (-π) by
    simpa [show -π+Turn = π by unfold Turn; ring] using p192_l52 n (-π),sub_self] at k
  exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h))
abbrev FullPeriodIntegral := p192_l56 -- 192:54-65 The mean vanishes precisely off the constant mode.
theorem p202_l28 (N : ℕ) :
    (1/Turn:ℝ) • (∫ t in -π..π, Dirichlet N t) = (1:ℂ) := by
  unfold Dirichlet p200_l71
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    Continuous.intervalIntegrable (by unfold Mode p192_l17 phase; fun_prop) _ _)]
  simp [p192_l56,frequencies,Complex.real_smul,Turn,Real.pi_ne_zero]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
abbrev KernelMass := p202_l28 -- 202:26-32 The normalized Dirichlet kernel has mass one.

def truncation (f : ℝ → ℂ) (N : ℕ) := SymmetricSum (Spectrum f) N
variable {f : ℝ → ℂ} {x : ℝ}
theorem p201_l03 (h : IntervalIntegrable f volume (-π) π) (N : ℕ) (x : ℝ) :
    truncation f N x = (1/Turn:ℝ) • ∫ t in -π..π, f t*Dirichlet N (x-t) := by
  have v (n : ℤ) (t : ℝ) : Mode n (x-t) = Mode (-n) t*Mode n x := by
    simp [Mode,p192_l17,phase,sub_eq_add_neg,add_mul,mul_add,Complex.exp_add,mul_comm]
  unfold truncation SymmetricSum p194_l15 FormalFourierTerm p193_l77 Dirichlet p200_l71
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    h.mul_continuousOn (by unfold Mode p192_l17 phase; fun_prop)),Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [p194_l25,smul_mul_assoc,← intervalIntegral.integral_mul_const]
  simp_rw [v]
  congr 1; apply intervalIntegral.integral_congr; intro t _; ring
abbrev DirichletConvolution := @p201_l03 -- 201:3-28 A finite interchange expresses the partial sum as convolution.

theorem p201_l29 (h : IntervalIntegrable f volume (-π) π) (p : Function.Periodic f Turn)
    (N : ℕ) (x : ℝ) : truncation f N x = (1/Turn:ℝ) • ∫ t in -π..π, f (x-t)*Dirichlet N t := by
  let G := fun t => f (x-t)*Dirichlet N t
  have q : Function.Periodic G Turn := by
    intro t
    unfold G; rw [(p201_l58 N).2.1,← p (x-(t+Turn)),show x-(t+Turn)+Turn = x-t by ring]
  have e := q.intervalIntegral_add_eq (x-π) (-π)
  rw [show x-π+Turn = x- -π by unfold Turn; ring,show -π+Turn = π by unfold Turn; ring] at e
  rw [p201_l03 h]
  simpa [G] using congrArg (fun v : ℂ => (1/Turn:ℝ) • v)
    ((intervalIntegral.integral_comp_sub_left (a := -π) (b := π) G x).trans e)
abbrev ShiftedConvolution := @p201_l29 -- 201:29-40 Changing variables and moving the integration window preserves the period average.

def p202_l18 (f : ℝ → ℂ) (s : Set ℝ) :=
  ContinuousOn f s ∧ ∃ nodes : Finset ℝ, ∀ x ∈ s, ∀ y ∈ s, x < y →
    Disjoint (Ioo x y) (↑nodes : Set ℝ) → ContDiffOn ℝ 1 f (Icc x y)
abbrev ContinuousPiecewiseSmooth := p202_l18 -- 202:17-20 On an interval, finitely many cuts suffice and the pieces are C¹ up to their endpoints.
def AtMostLinear (f : ℝ → ℂ) (x : ℝ) :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝 0, ‖f (x+t)-f x‖ ≤ M*|t|
def quotientAt (f : ℝ → ℂ) (x t : ℝ) := (f t-f x)/(phase (x-t)-1)
def AngularData (f : ℝ → ℂ) := Function.Periodic f Turn ∧
  IntervalIntegrable f volume (-π) π ∧ ∃ B : ℝ, ∀ t, ‖f t‖ ≤ B

theorem p194_l31 (p : Function.Periodic f Turn) (h : CRI f (-π) π) :
    AngularData f ∧ MemLp f 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨l,L,u⟩ := h.1.2.1
  obtain ⟨m,M,v⟩ := h.2.2.1
  let B := (|l|+|L|)+(|m|+|M|)
  have b (t : ℝ) : ‖f t‖ ≤ B := by
    obtain ⟨n,e,_⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < Turn by unfold Turn; positivity) t (-π)
    rw [show -π+Turn = π by unfold Turn; ring] at e
    have k := Ioc_subset_Icc_self e
    rw [← p.zsmul n t]
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    apply add_le_add
    · exact abs_le.mpr ⟨by linarith [(u _ k).1,neg_le_abs l,abs_nonneg L],
        by linarith [(u _ k).2,le_abs_self L,abs_nonneg l]⟩
    exact abs_le.mpr ⟨by linarith [(v _ k).1,neg_le_abs m,abs_nonneg M],
        by linarith [(v _ k).2,le_abs_self M,abs_nonneg m]⟩
  have i := (p142_l53 h).1
  exact ⟨⟨p,i,B,b⟩,(memLp_top_of_bound i.1.aestronglyMeasurable B
    (Eventually.of_forall b)).mono_exponent (by simp)⟩
abbrev ProperPeriodicData := @p194_l31 -- 194:22-39 A proper period supplies a global bound, ordinary interval integration and the square-integrable class.

private theorem shiftPhase {y : ℝ} (h : phase y = 1) (p : Function.Periodic f Turn) :
    Function.Periodic f y := by
  obtain ⟨n,e⟩ := Complex.exp_eq_one_iff.mp h
  have k : y = n • Turn := by
    have t := congrArg Complex.im e
    simpa [Turn,zsmul_eq_mul] using t
  rw [k]; exact p.zsmul n

theorem p202_l62 (h : AngularData f) (l : AtMostLinear f x) :
    MemLp (quotientAt f x) 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨p,it,B,b⟩ := h
  obtain ⟨M,m,k⟩ := l
  have t := hasDerivAt_iff_tendsto_slope_zero.mp (p167_l30 0)
  have u : ∀ᶠ y in 𝓝 0, |y| ≤ 2*‖phase y-1‖ := by
    have s := t.norm.eventually (lt_mem_nhds (show (1:ℝ)/2 < ‖Complex.I*phase 0‖ by
      norm_num [phase]))
    rw [eventually_nhdsWithin_iff] at s
    filter_upwards [s] with y hs
    by_cases r : y = 0
    · simp [r]
    have hy := hs r
    simp only [zero_add,norm_smul,norm_inv,Real.norm_eq_abs,show phase 0 = 1 by simp [phase]] at hy
    rw [inv_mul_eq_div,lt_div_iff₀ (abs_pos.mpr r)] at hy
    linarith
  have loc (a : ℝ) : ∃ C : ℝ, ∀ᶠ w in 𝓝 a, ‖quotientAt f x w‖ ≤ C := by
    by_cases z : phase (x-a) = 1
    · refine ⟨2*M,?_⟩
      have r := shiftPhase z p
      have q := shiftPhase z (show Function.Periodic phase Turn by
        intro s; rw [phaseAdd,p166_l44.2.2,mul_one])
      have e : Tendsto (fun w => w-a) (𝓝 a) (𝓝 0) := by simpa using (tendsto_id (α := ℝ) (x := 𝓝 a)).sub_const a
      filter_upwards [e.eventually k,(show Tendsto (fun w => a-w) (𝓝 a) (𝓝 0) by
        simpa using e.neg).eventually u] with w hw hu
      rw [show x+(w-a) = w+(x-a) by ring,r w,abs_sub_comm] at hw
      rw [← q (a-w),show a-w+(x-a) = x-w by ring] at hu
      rw [quotientAt,norm_div]
      by_cases d : phase (x-w)-1 = 0
      · simp [d,m.le]
      rw [div_le_iff₀ (norm_pos_iff.mpr d)]
      nlinarith
    have v : ContinuousAt (fun w => ‖phase (x-w)-1‖) a := by unfold phase; fun_prop
    let d := ‖phase (x-a)-1‖/2
    have dp : 0 < d := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr z))
    refine ⟨(B+B)/d,?_⟩
    filter_upwards [v.eventually (lt_mem_nhds (show d < ‖phase (x-a)-1‖ from
      half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr z))))] with w hw
    rw [quotientAt,norm_div]
    exact div_le_div₀ (add_nonneg ((norm_nonneg _).trans (b x)) ((norm_nonneg _).trans (b x)))
      ((norm_sub_le ..).trans (add_le_add (b w) (b x))) dp hw.le
  choose C hC using loc
  let V := fun a => interior {w | ‖quotientAt f x w‖ ≤ C a}
  obtain ⟨S,hS⟩ := (show IsCompact (Icc (-π) π) from isCompact_Icc).elim_finite_subcover V
    (fun _ => isOpen_interior) (fun w _ => mem_iUnion.mpr ⟨w,mem_interior_iff_mem_nhds.mpr (hC w)⟩)
  obtain ⟨D,hD⟩ := (S.finite_toSet.image C).bddAbove
  have ae := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by linarith [Real.pi_pos] : -π ≤ π)).mp it).aestronglyMeasurable
  have m : AEStronglyMeasurable (quotientAt f x) (volume.restrict (Ioc (-π) π)) := by
    exact ((ae.aemeasurable.sub aemeasurable_const).div
      (show Continuous (fun t => phase (x-t)-1) by unfold phase; fun_prop).aemeasurable).aestronglyMeasurable
  apply (memLp_top_of_bound m D ?_).mono_exponent (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  obtain ⟨a,ha,hv⟩ := mem_iUnion₂.mp (hS (Ioc_subset_Icc_self hw))
  exact (show ‖quotientAt f x w‖ ≤ C a from interior_subset (s := {t | ‖quotientAt f x t‖ ≤ C a}) hv).trans (hD ⟨a,ha,rfl⟩)
abbrev ChordQuotientBound := @p202_l62 -- 202:62-203:4 The local linear estimate controls the complex chord quotient even at translated seam points.

theorem p202_l33 (h : AngularData f) (l : AtMostLinear f x) (N : ℕ) :
    truncation f N x-f x =
      FormalFourierTerm (Spectrum (quotientAt f x)) ((N:ℤ)+1) x -
      FormalFourierTerm (Spectrum (quotientAt f x)) (-(N:ℤ)) x := by
  let q := quotientAt f x
  have it : IntervalIntegrable q volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
      ((p202_l62 h l).integrable (by norm_num))
  have mode (n : ℤ) : FormalFourierTerm (Spectrum q) n x =
      (1/Turn:ℝ) • ∫ t in -π..π, q t*Mode n (x-t) := by
    rw [FormalFourierTerm,p193_l77,p194_l25,smul_mul_assoc,← intervalIntegral.integral_mul_const]
    congr 1; apply intervalIntegral.integral_congr; intro t _
    simp [Mode,p192_l17,phase,sub_eq_add_neg,add_mul,mul_add,Complex.exp_add]; ring
  have k : Continuous (fun t => Dirichlet N (x-t)) := (p201_l58 N).1.comp (by fun_prop)
  have c : (1/Turn:ℝ) • ∫ t in -π..π, f x*Dirichlet N (x-t) = f x := by
    rw [← p201_l03 (f := fun _ => f x) intervalIntegrable_const,
      p201_l29 intervalIntegrable_const (fun _ => rfl),intervalIntegral.integral_const_mul,
      ← mul_smul_comm,p202_l28,mul_one]
  rw [mode,mode,← smul_sub,← intervalIntegral.integral_sub
    (it.mul_continuousOn (by unfold Mode p192_l17 phase; fun_prop))
    (it.mul_continuousOn (by unfold Mode p192_l17 phase; fun_prop)),p201_l03 h.2.1]
  conv_lhs => rhs; rw [← c]
  rw [← smul_sub,← intervalIntegral.integral_sub (h.2.1.mul_continuousOn k.continuousOn)
    (intervalIntegrable_const.mul_continuousOn k.continuousOn)]
  congr 1; apply intervalIntegral.integral_congr; intro t _
  dsimp only
  rw [← sub_mul,← mul_sub,← p200_l83,← mul_assoc]
  by_cases z : phase (x-t) = 1
  · have e := shiftPhase z h.1 t
    rw [add_sub_cancel] at e
    simp [e,z]
  rw [show q t = (f t-f x)/(phase (x-t)-1) from rfl,div_mul_cancel₀ _ (sub_ne_zero.mpr z)]
abbrev EdgeModeError := @p202_l33 -- 202:33-203:43 After subtracting the center, only two Fourier coefficients of the chord quotient remain.

theorem theorem_11_8_10 (h : AngularData f) (l : AtMostLinear f x) :
    Tendsto (fun N => truncation f N x) atTop (𝓝 (f x)) := by
  have k := (p204_l44 (p202_l62 h l)).summable.tendsto_cofinite_zero.sqrt
  have t (s : ℕ → ℤ) (hs : Function.Injective s) :
      Tendsto (fun n => FormalFourierTerm (Spectrum (quotientAt f x)) (s n) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [FormalFourierTerm,p193_l77,norm_mul,modeNorm,mul_one]
    simpa [Nat.cofinite_eq_atTop,Function.comp_def] using k.comp hs.tendsto_cofinite
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [p202_l33 h l]
  simpa using (t (fun n => (n:ℤ)+1) (by intro i j h; dsimp at h; omega)).sub
    (t (fun n => -(n:ℤ)) (by intro i j h; dsimp at h; omega))
abbrev LocalFourierConvergence := @theorem_11_8_10 -- 202:6-16 An anchored local Lipschitz estimate suffices by the two edge modes and square summability.

theorem p201_l63 (h : AngularData f) (l : AtMostLinear f x) :
    (∀ n : ℤ, (∫ t : ℝ, Mode (-n) t ∂Measure.dirac 0) = 1) ∧
    Tendsto (fun N => (1/Turn:ℝ) • ∫ t in -π..π, f (x-t)*Dirichlet N t)
      atTop (𝓝 (∫ t : ℝ, f (x-t) ∂Measure.dirac 0)) := by
  refine ⟨fun n => by simp [Mode,p192_l17,phase],?_⟩
  simpa only [p201_l29 h.2.1 h.1,integral_dirac,sub_zero] using theorem_11_8_10 h l
abbrev DeltaAction := @p201_l63 -- 201:62-74 A point mass has unit mode moments; the normalized kernels converge in action on locally Lipschitz test data, not as pointwise densities.

theorem exercise_11_8_2 (h : AngularData f) {a b : ℝ} (d : ContDiffOn ℝ 1 f (Ioo a b))
    (hx : x ∈ Ioo a b) : Tendsto (fun N => truncation f N x) atTop (𝓝 (f x)) := by
  apply theorem_11_8_10 h
  have v := (d.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have k := hasDerivAt_iff_tendsto_slope_zero.mp v.hasDerivAt
  refine ⟨‖deriv f x‖+1,by positivity,?_⟩
  have w := k.norm.eventually (gt_mem_nhds (lt_add_one _))
  rw [eventually_nhdsWithin_iff] at w
  filter_upwards [w] with t ht
  by_cases e : t = 0
  · simp [e]
  have j := ht e
  rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_eq_div,div_lt_iff₀ (abs_pos.mpr e)] at j
  exact j.le
abbrev SmoothNeighborhood := @exercise_11_8_2 -- 206:3-6 A derivative at the point already bounds all nearby difference quotients.

theorem corollary_11_8_12 (h : AngularData f) (z : ∀ᶠ y in 𝓝 x, f y = 0) :
    Tendsto (fun N => truncation f N x) atTop (𝓝 0) := by
  have k : AtMostLinear f x := by
    refine ⟨1,zero_lt_one,?_⟩
    have t : Tendsto (fun r => x+r) (𝓝 0) (𝓝 x) := by simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_add x)
    filter_upwards [t.eventually z] with r hr
    simp [hr,z.self_of_nhds]
  simpa [z.self_of_nhds] using theorem_11_8_10 h k
abbrev LocalZero := @corollary_11_8_12 -- 203:46-48 A function vanishing near the point contributes a sequence tending to zero.
theorem p203_l49 {g : ℝ → ℂ} (h : AngularData f) (k : AngularData g) (e : f =ᶠ[𝓝 x] g) (c : ℂ) :
    Tendsto (fun N => truncation f N x) atTop (𝓝 c) ↔ Tendsto (fun N => truncation g N x) atTop (𝓝 c) := by
  obtain ⟨p,i,A,a⟩ := h
  obtain ⟨q,j,B,b⟩ := k
  have w : AngularData (f-g) := ⟨p.sub q,i.sub j,A+B,fun t => (norm_sub_le ..).trans (add_le_add (a t) (b t))⟩
  have t := corollary_11_8_12 (x := x) w (e.mono fun y hy => sub_eq_zero.mpr hy)
  have d (N) : truncation (f-g) N x = truncation f N x - truncation g N x := by
    have u : Continuous (fun y => Dirichlet N (x-y)) := (p201_l58 N).1.comp (by fun_prop)
    rw [p201_l03 w.2.1,p201_l03 i,p201_l03 j,← smul_sub,
      ← intervalIntegral.integral_sub (i.mul_continuousOn u.continuousOn) (j.mul_continuousOn u.continuousOn)]
    simp_rw [Pi.sub_apply,sub_mul]
  simp_rw [d] at t
  exact ⟨fun l => by simpa using l.sub t,fun l => by simpa using t.add l⟩
abbrev SameGermSameLimit := @p203_l49 -- 203:49-63 Equality near the point gives equivalence for every proposed limit.

end Lebl.BasicAnalysis2.Chapter11
