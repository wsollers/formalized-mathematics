import Lebl.BasicAnalysis2.Chapter11.Localization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter MeasureTheory Set AddCircle Complex
open scoped Real Topology

private theorem modeContinuous (n : ℤ) : Continuous (Mode n) := by
  unfold Mode p192_l17 phase; fun_prop

private theorem split (f l r : ℝ → ℂ) (cl : Continuous l) (cr : Continuous r)
    (hl : EqOn f l (Ioo (-π) 0)) (hr : EqOn f r (Ioo 0 π)) (n : ℤ) :
    Spectrum f n = (1/Turn:ℝ) • ((∫ x in -π..0, Mode (-n) x*l x) +
      ∫ x in 0..π, Mode (-n) x*r x) := by
  have k := modeContinuous (-n)
  have a : -π ≤ 0 := by linarith [Real.pi_pos]
  have b := Real.pi_pos.le
  have p : EqOn (fun x => Mode (-n) x*f x) (fun x => Mode (-n) x*l x) (Ioo (-π) 0) :=
    fun t ht => by dsimp only; rw [hl ht]
  have q : EqOn (fun x => Mode (-n) x*f x) (fun x => Mode (-n) x*r x) (Ioo 0 π) :=
    fun t ht => by dsimp only; rw [hr ht]
  rw [p194_l25,← intervalIntegral.integral_add_adjacent_intervals
    (((k.mul cl).intervalIntegrable (-π) 0).congr_uIoo (by rw [uIoo_of_le a]; exact p.symm))
    (((k.mul cr).intervalIntegrable 0 π).congr_uIoo (by rw [uIoo_of_le b]; exact q.symm)),
    intervalIntegral.integral_congr_Ioo_of_le a p,intervalIntegral.integral_congr_Ioo_of_le b q]

theorem modeArea {n : ℤ} (h : n ≠ 0) (a b : ℝ) :
    (∫ x in a..b, Mode (-n) x) = (Mode (-n) b-Mode (-n) a)/(I*(-n:ℂ)) := by
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => (p192_l36 (-n) x).1)
    ((continuous_const.mul (modeContinuous (-n))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,Int.cast_neg] at k
  rw [← k,mul_div_cancel_left₀ _ (mul_ne_zero I_ne_zero (by exact_mod_cast neg_ne_zero.mpr h))]

theorem antipodes (n : ℤ) :
    Mode (-n) π = (-1:ℂ)^n ∧ Mode (-n) (-π) = (-1:ℂ)^n := by
  have q := p192_l52 (-n) (-π)
  rw [show -π+Turn = π by unfold Turn; ring] at q
  have h : Mode (-n) π = (-1:ℂ)^n := by
    rw [(p192_l23 ..).1,p166_l44.2.1,zpow_neg,← inv_zpow]; simp
  exact ⟨h,q.symm.trans h⟩

theorem example_11_8_3 (f : ℝ → ℂ) (l : ∀ t ∈ Ioo (-π) 0, f t = -1)
    (r : ∀ t ∈ Ioo 0 π, f t = 1) (n : ℤ) :
    Spectrum f n = I*((-1:ℂ)^n-1)/(π*n) := by
  rw [split f (fun _ => -1) (fun _ => 1) continuous_const continuous_const l r,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
  by_cases e : n = 0
  · simp [e,Mode,p192_l17,phase,Complex.real_smul] <;> ring
  rw [modeArea e,modeArea e,(antipodes n).1,(antipodes n).2,
    show Mode (-n) 0 = 1 by simp [Mode,p192_l17,phase],Complex.real_smul]
  unfold Turn; push_cast
  field_simp [I_ne_zero,Real.pi_ne_zero,show (n:ℂ) ≠ 0 by exact_mod_cast e]
  ring_nf; simp [I_sq] <;> ring
abbrev SquareWaveCoefficients := example_11_8_3 -- 194:40-56 Opposite constant halves give only odd frequencies, with zero average included by total division.

private theorem moment {n : ℤ} (e : n ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Mode (-n) t*t) =
      (Mode (-n) b*b-Mode (-n) a*a-(∫ t in a..b, Mode (-n) t))/(I*(-n:ℂ)) := by
  let v := fun t => Mode (-n) t*(t:ℂ)
  have d (t) : HasDerivAt v (I*(-n:ℂ)*v t+Mode (-n) t) t := by
    simpa [v,mul_assoc] using! ((p192_l36 (-n) t).1.mul (hasDerivAt_id' t).ofReal_comp)
  have k : Continuous v := (modeContinuous _).mul continuous_ofReal
  have w := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (((continuous_const.mul k).add (modeContinuous _)).intervalIntegrable a b)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (u := fun t => I*(-n:ℂ)*v t) (by fun_prop) _ _)
    ((modeContinuous _).intervalIntegrable _ _),intervalIntegral.integral_const_mul] at w
  rw [eq_div_iff (mul_ne_zero I_ne_zero (by exact_mod_cast neg_ne_zero.mpr e)),mul_comm]
  exact eq_sub_of_add_eq w

theorem p195_l03 (n : ℤ) : Spectrum (fun x => (↑|x|:ℂ)) n =
    if n = 0 then (π:ℂ)/2 else ((-1:ℂ)^n-1)/(π*(n:ℂ)^2) := by
  rw [split _ (fun t => -(t:ℂ)) (fun t => (t:ℂ)) continuous_ofReal.neg continuous_ofReal
    (fun t ht => by simp [abs_of_neg ht.2]) (fun t ht => by simp [abs_of_pos ht.1])]
  simp_rw [mul_neg,intervalIntegral.integral_neg]
  by_cases e : n = 0
  · simp [e,Mode,p192_l17,phase,intervalIntegral.integral_ofReal (f := fun x => x),integral_id,Complex.real_smul,Turn]
    field_simp; ring
  rw [if_neg e,moment e,moment e,modeArea e,modeArea e,(antipodes n).1,(antipodes n).2,
    show Mode (-n) 0 = 1 by simp [Mode,p192_l17,phase],Complex.real_smul]
  unfold Turn; push_cast
  field_simp [I_ne_zero,Real.pi_ne_zero,show (n:ℂ) ≠ 0 by exact_mod_cast e]
  ring_nf; simp [I_sq] <;> ring
abbrev AbsoluteWaveCoefficients := p195_l03 -- 195:3-19 The angular absolute value has mean pi over two and quadratic rather than linear reciprocal decay.

theorem p195_l66 (f : ℝ → ℂ) (l : ∀ t ∈ Ioo (-π) 0, f t = -1)
    (r : ∀ t ∈ Ioo 0 π, f t = 1) (n : ℤ) (h : n ≠ 0) :
    ‖Spectrum f n‖ = ‖(-1:ℂ)^n-1‖/(π*|(n:ℝ)|) ∧
    ‖Spectrum (fun x => (↑|x|:ℂ)) n‖ = ‖(-1:ℂ)^n-1‖/(π*|(n:ℝ)|^2) := by
  rw [example_11_8_3 f l r,p195_l03,if_neg h]
  simp [norm_div,norm_mul,norm_pow,Complex.norm_intCast,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
abbrev ParityWeightedRates := p195_l66 -- 195:66-69 The common parity factor multiplies reciprocal frequency for the step and reciprocal square for the absolute-value trace.

theorem p195_l57 (c : ℤ → ℂ) (N : ℕ) (x : ℝ) :
    SymmetricSum c N x = c 0 + ∑ j ∈ Finset.range N,
      (FormalFourierTerm c ((j:ℤ)+1) x + FormalFourierTerm c (-((j:ℤ)+1)) x) := by
  induction N with
  | zero => simp [SymmetricSum,p194_l15,frequencies,FormalFourierTerm,p193_l77,Mode,p192_l17,phase]
  | succ n ih =>
    unfold SymmetricSum p194_l15 at *
    rw [peakStep,Finset.sum_insert (by simp [frequencies] <;> omega),
      Finset.sum_insert (by simp [frequencies] <;> omega),ih,Finset.sum_range_succ,
      show -(n:ℤ)-1 = -((n:ℤ)+1) by ring]
    abel
abbrev PairOppositeModes := p195_l57 -- 194:57-195:60 Pair opposite frequencies before taking the symmetric limit.

theorem p192_l11 (a b : ℂ) (n : ℤ) (x : ℝ) :
    a*Mode n x+b*Mode (-n) x =
      (a+b)*Real.cos (n*x)+I*(a-b)*Real.sin (n*x) ∧
    a*Real.cos (n*x)+b*Real.sin (n*x) =
      ((a-I*b)/2)*Mode n x+((a+I*b)/2)*Mode (-n) x := by
  simp only [Mode,p192_l17,Int.cast_neg,phase,Complex.exp_mul_I,ofReal_mul,ofReal_neg,ofReal_intCast,ofReal_cos,ofReal_sin]
  simp only [neg_mul,Complex.cos_neg,Complex.sin_neg]
  constructor
  · ring
  linear_combination b*sin ((n:ℂ)*x)*I_sq
abbrev CircularAndExponentialForms := p192_l11 -- 192:11-22 Euler's identity gives both changes of coefficients between a sine-cosine pair and two opposite modes.

theorem p194_l57 (x : ℝ) (n : ℤ) :
    let c := fun k : ℤ => I*((-1:ℂ)^k-1)/(π*k)
    FormalFourierTerm c n x + FormalFourierTerm c (-n) x =
      2*(1-(-1:ℂ)^n)/(π*n)*Real.sin (n*x) := by
  dsimp only [FormalFourierTerm,p193_l77]
  rw [(p192_l11 _ _ _ _).1]
  simp [zpow_neg,← inv_zpow]
  ring_nf; simp [I_sq] <;> ring
abbrev SinePair := p194_l57 -- 194:57-68 Each pair for the step combines into a real sine with an odd-index factor.
theorem p195_l20 (x : ℝ) (n : ℤ) :
    let c := fun k : ℤ => ((-1:ℂ)^k-1)/(π*(k:ℂ)^2)
    FormalFourierTerm c n x + FormalFourierTerm c (-n) x =
      2*((-1:ℂ)^n-1)/(π*(n:ℂ)^2)*Real.cos (n*x) := by
  dsimp only [FormalFourierTerm,p193_l77]
  rw [(p192_l11 _ _ _ _).1]
  simp [zpow_neg,← inv_zpow]
  ring <;> simp
abbrev CosinePair := p195_l20 -- 195:20-32 Each noncentral absolute-value pair combines into a cosine.

theorem p195_l59 (f : ℝ → ℂ) (l : ∀ t ∈ Ioo (-π) 0, f t = -1)
    (r : ∀ t ∈ Ioo 0 π, f t = 1) (e : f 0 = 1) :
    (∀ N, truncation f N 0 = 0) ∧ ¬ Tendsto (fun N => truncation f N 0) atTop (𝓝 (f 0)) := by
  have j (N : ℕ) : truncation f N 0 = 0 := by
    rw [truncation,p195_l57,funext (example_11_8_3 f l r)]
    simp_rw [p194_l57]
    simp
  exact ⟨j,fun t => zero_ne_one ((tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun N => (j N).symm)) t).trans e)⟩
abbrev StepAtJump := p195_l59 -- 195:57-61 At the jump the symmetric sums vanish identically despite the assigned value one.

theorem p203_l63 :
    ∃ f : ℝ → ℂ, AngularData f ∧ (f =ᶠ[𝓝 (π/2)] fun _ => 1) ∧
      Tendsto (fun N => truncation f N (π/2)) atTop (𝓝 1) ∧
      (∀ N, truncation (fun _ => 1) N (π/2) = 1) ∧
      ¬ ∀ᶠ N in atTop, truncation f N (π/2) = 1 := by
  let f := fun x : ℝ => if 0 ≤ Real.sin x then (1:ℂ) else -1
  have l (t : ℝ) (h : t ∈ Ioo (-π) 0) : f t = -1 :=
    if_neg (Real.sin_neg_of_neg_of_neg_pi_lt h.2 h.1).not_ge
  have r (t : ℝ) (h : t ∈ Ioo 0 π) : f t = 1 :=
    if_pos (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).le
  have a : AngularData f := by
    refine ⟨fun t => by simp [f,Turn,Real.sin_add_two_pi],?_,1,fun t => by unfold f; split <;> simp⟩
    have i : IntervalIntegrable f volume (-π) 0 :=
      (intervalIntegrable_const (c := (-1:ℂ))).congr_uIoo (by
        rw [uIoo_of_le (by linarith [Real.pi_pos])]; exact fun t ht => (l t ht).symm)
    exact i.trans ((intervalIntegrable_const (c := (1:ℂ))).congr_uIoo (by
      rw [uIoo_of_le Real.pi_pos.le]; exact fun t ht => (r t ht).symm))
  have germ : f =ᶠ[𝓝 (π/2)] fun _ => 1 :=
    (eventually_mem_set.mpr (Ioo_mem_nhds (by linarith [Real.pi_pos] : 0 < π/2)
      (by linarith [Real.pi_pos] : π/2 < π))).mono r
  have u : AngularData (fun _ => 1) :=
    ⟨fun _ => rfl,intervalIntegrable_const,1,fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le⟩
  have j (N) : truncation (fun _ => 1) N (π/2) = 1 := by
    rw [p201_l29 u.2.1 u.1]
    simpa using p202_l28 N
  refine ⟨f,a,germ,(p203_l49 a u germ 1).mpr (by simp_rw [j]; exact tendsto_const_nhds),j,?_⟩
  intro e
  obtain ⟨k,b⟩ := eventually_atTop.1 e
  have d := (b (2*k+1) (by omega)).trans (b (2*k) (by omega)).symm
  rw [truncation,truncation,p195_l57,p195_l57,funext (example_11_8_3 f l r),
    Finset.sum_range_succ,add_right_inj,add_eq_left,p194_l57] at d
  have o : (-1:ℂ)^((↑(2*k:ℕ):ℤ)+1) = -1 := by
    rw [← Nat.cast_succ,zpow_natCast]; exact (show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow
  have s : (((↑(2*k:ℕ):ℤ)+1:ℤ):ℝ)*(π/2) = π/2+k*π := by push_cast; ring
  rw [o,s,Real.sin_add_nat_mul_pi,Real.sin_pi_div_two] at d
  have v : (((↑(2*k:ℕ):ℤ)+1:ℤ):ℂ) ≠ 0 := by exact_mod_cast (by omega : (↑(2*k:ℕ):ℤ)+1 ≠ 0)
  exact (mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) v))
    (ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero))) d
abbrev RateDependsOnRemoteData := p203_l63 -- 203:62-63 The square wave and one agree near a quarter turn; only one is reproduced after finitely many modes.

theorem p195_l62 {f g : ℝ → ℂ} (s : Set ℝ) (k : s.Countable)
    (e : EqOn f g (Icc (-π) π \ s)) : Spectrum f = Spectrum g := by
  funext n
  rw [p194_l25,p194_l25]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [k.ae_notMem volume] with t ht i
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at i
  rw [e ⟨Ioc_subset_Icc_self i,ht⟩]
abbrev CountableChangesInvisible := @p195_l62 -- 195:61-62 Changing countably many assigned values does not affect the integral coefficients.

theorem p195_l71 (f : ℝ → ℂ) (p : Function.Periodic f Turn)
    (r : ∀ t ∈ Ioc (-π) π, f t = t) :
    ¬ ContinuousAt f (-π) ∧ ¬ ContinuousAt f π := by
  have u : -π < π := by linarith [Real.pi_pos]
  have e : f (-π) = π := by
    rw [← p (-π),show -π+Turn = π by unfold Turn; ring,r π ⟨u,le_rfl⟩]
  have k : ¬ ContinuousAt f (-π) := by
    intro c
    have v : Tendsto f (𝓝[>] (-π)) (𝓝 ((-π:ℝ):ℂ)) := by
      refine (continuous_ofReal.continuousWithinAt.tendsto).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT u] with t ht using (r t ht).symm
    have b := tendsto_nhds_unique (c.continuousWithinAt (s := Ioi (-π))) v
    rw [e] at b
    exact u.ne (Complex.ofReal_injective b.symm)
  refine ⟨k,fun c => k ?_⟩
  have w : ContinuousAt f (-π+Turn) := by rwa [show -π+Turn = π by unfold Turn; ring]
  simpa [Function.comp_def,show ∀ t, f (t+Turn) = f t from p] using w.comp (f := fun t => t+Turn) (x := -π) (continuousAt_id.add_const Turn)
abbrev RampEndpointJump := p195_l71 -- 195:70-72 Periodicity identifies the endpoints but the right limit at the left endpoint retains the opposite value.

theorem exercise_11_8_8 : HasSum (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) (π^2/6) := by
  have p : 0 < Turn := by unfold Turn; positivity
  let f := fun t : ℝ => (t:ℂ)
  have m : MemLp f 2 (volume.restrict (Ioc 0 Turn)) := by
    apply (memLp_top_of_bound continuous_ofReal.aestronglyMeasurable Turn ?_).mono_exponent (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa [abs_of_pos ht.1] using ht.2
  let c := fourierCoeffOn p f
  have zero : c 0 = (π:ℂ) := by
    unfold c f
    rw [fourierCoeffOn_eq_integral]
    simp [Complex.real_smul,Turn,intervalIntegral.integral_ofReal (f := fun x => x),integral_id]
    field_simp <;> ring
  have nonzero (n : ℤ) (e : n ≠ 0) : ‖c n‖^2 = 1/(n:ℝ)^2 := by
    have k : fourierCoeffOn p (fun _ => (1:ℂ)) n = 0 := by
      rw [fourierCoeffOn_eq_integral]
      simp only [fourier_coe_apply,sub_zero,smul_eq_mul,mul_one]
      have q (x : ℝ) : Complex.exp (2 * π * I * (-n:ℤ) * x / Turn) = Mode (-n) x :=
        fourier_coe_apply.symm.trans (p192_l23 _ _).2
      simp_rw [q]
      rw [modeArea e,show Mode (-n) Turn = Mode (-n) 0 by simpa using p192_l52 (-n) 0,
        sub_self,zero_div,smul_zero]
    unfold c
    rw [fourierCoeffOn_of_hasDerivAt p e (fun t _ => (hasDerivAt_id' t).ofReal_comp)
      intervalIntegrable_const,Complex.ofReal_one,k]
    simp [f,Turn,norm_div,norm_mul,abs_of_pos Real.pi_pos,div_pow,sq_abs]
    field_simp; ring_nf; simp [sq_abs]
  have h := hasSum_sq_fourierCoeffOn p m
  let q := fun n : ℤ => ‖c n‖^2
  have ev : Function.Even q := by
    intro n
    by_cases e : n = 0
    · simp [e]
    simp [q,nonzero n e,nonzero (-n) (neg_ne_zero.mpr e)]
  have a := h.tsum_eq
  change ∑' n, q n = _ at a
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat ev h.summable,
    show q 0 = π^2 by simp [q,zero,sq_abs],
    show (fun n : ℕ+ => q (n:ℤ)) = fun n => (1:ℝ)/(n.val:ℝ)^2 by
      funext n; simpa using nonzero (n:ℤ) (by exact_mod_cast n.ne_zero),
    tsum_pnat_eq_tsum_of_eq_zero (f := fun n => (1:ℝ)/(n:ℝ)^2) (by simp)] at a
  simp only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_pow,smul_eq_mul] at a
  unfold Turn at a
  norm_num at a
  field_simp at a
  have u := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  suffices (∑' n : ℕ, (1:ℝ)/(n:ℝ)^2) = π^2/6 by rw [← this]; exact u.hasSum
  apply mul_left_cancel₀ Real.pi_ne_zero
  nlinarith [Real.pi_pos]
abbrev BaselFromRamp := exercise_11_8_8 -- 206:64-71 Parseval on the ramp over a full positive period separates the mean square from the two equal reciprocal-square tails.

end Lebl.BasicAnalysis2.Chapter11
