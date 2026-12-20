import Lebl.BasicAnalysis2.Chapter11.Localization
import Lebl.BasicAnalysis2.Chapter11.Peaks
import Lebl.BasicAnalysis2.Chapter11.Projection
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set Metric MeasureTheory AddCircle
open scoped Topology Real ContDiff ComplexConjugate InnerProductSpace
local instance : Fact (0 < Turn) := ⟨by unfold Turn; positivity⟩

theorem p177_l62 (γ : ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun i => phase (s i)) atTop (𝓝 (phase γ)) := by
  have d : DenseRange (fun n : ℤ => n • ((1:ℝ) : Torus)) :=
    denseRange_zsmul_coe_iff.mpr (by
      simpa [Turn,one_div] using (irrational_pi.natCast_mul (by decide : (2:ℕ) ≠ 0)).inv)
  have h : MapClusterPt (γ : Torus) atTop (fun n : ℕ => n • ((1:ℝ) : Torus)) :=
    ((mapClusterPt_atTop_nsmul_tfae (γ : Torus) ((1:ℝ) : Torus)).out 0 3).mpr (d _)
  obtain ⟨s,hs,t⟩ := h.tendsto_subseq
  refine ⟨s,hs,?_⟩
  have e (x : ℝ) : fourier 1 (x : Torus) = phase x := by
    rw [(p192_l23 1 x).2]; simp [Mode,p192_l17]
  simpa [Function.comp_def,← AddCircle.coe_nsmul,nsmul_eq_mul,e] using
    ((fourier 1 : C(Torus,ℂ)).continuous.continuousAt.tendsto.comp t)
abbrev DenseIntegerAngles := p177_l62 -- 177:62-64 Irrationality of the turn gives a subsequence approaching any prescribed phase.

def rotating (γ : ℝ) (t : Segment) := phase (Turn*t.val+γ)
theorem exercise_11_6_10 (γ : ℝ) : UniformEquicontinuous (fun n : ℕ => rotating n) ∧
    CommonBound (fun n : ℕ => rotating n) ∧
    ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoUniformly (fun i => rotating (s i)) (rotating γ) atTop := by
  refine ⟨(p173_l42 _).mpr ?_,⟨1,fun i t => (phaseNorm _).le⟩,?_⟩
  · have u : UniformContinuous (fun t : Segment => phase (Turn*t.val)) :=
      CompactSpace.uniformContinuous_of_continuous (by unfold phase; fun_prop)
    intro ε e
    obtain ⟨δ,d,b⟩ := Metric.uniformContinuous_iff.mp u ε e
    refine ⟨δ,d,fun x y w n => ?_⟩
    simpa [rotating,phaseAdd,← sub_mul,norm_mul,phaseNorm,dist_eq_norm] using b w
  obtain ⟨s,hs,t⟩ := p177_l62 γ
  refine ⟨s,hs,Metric.tendstoUniformly_iff.mpr fun ε e => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp t ε e] with i hi x
  rw [dist_comm]
  simpa [rotating,phaseAdd,← mul_sub,norm_mul,phaseNorm,dist_eq_norm] using hi
abbrev PrescribedUniformPhase := exercise_11_6_10 -- 177:57-61 Multiplication by the common unit wave preserves every phase error.

variable {x δ : ℝ} {f g h : ℝ → ℂ}
private theorem twoSides (d : 0 < δ)
    (l : ContDiffOn ℝ 1 g (Icc (x-δ) x)) (r : ContDiffOn ℝ 1 h (Icc x (x+δ))) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 δ,
      ‖g (x-t)-g x‖ ≤ M*t ∧ ‖h (x+t)-h x‖ ≤ M*t := by
  obtain ⟨A,a⟩ := l.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  obtain ⟨B,b⟩ := r.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  refine ⟨A+B+1,by positivity,fun t ht => ?_⟩
  rcases ht with ⟨p,q⟩
  have u := a.dist_le_mul _ (show x-t ∈ Icc (x-δ) x from ⟨by linarith,by linarith⟩)
    _ (show x ∈ Icc (x-δ) x from ⟨by linarith,le_rfl⟩)
  have v := b.dist_le_mul _ (show x+t ∈ Icc x (x+δ) from ⟨by linarith,by linarith⟩)
    _ (show x ∈ Icc x (x+δ) from ⟨le_rfl,by linarith⟩)
  rw [dist_eq_norm,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg p] at u
  rw [dist_eq_norm,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg p] at v
  exact ⟨u.trans (mul_le_mul_of_nonneg_right (by linarith [B.coe_nonneg]) p),
    v.trans (mul_le_mul_of_nonneg_right (by linarith [A.coe_nonneg]) p)⟩

theorem corollary_11_8_11 (a : AngularData f) (d : 0 < δ)
    (w : ContinuousPiecewiseSmooth f (Icc (x-δ) (x+δ))) :
    Tendsto (fun N => truncation f N x) atTop (𝓝 (f x)) := by
  classical
  obtain ⟨_,S,j⟩ := w
  have o := ((S.erase x).finite_toSet.isClosed.isOpen_compl).mem_nhds
    (show x ∈ (↑(S.erase x) : Set ℝ)ᶜ by simp)
  obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp o
  let b := min δ (r/2)
  have m : 0 < b := by unfold b; positivity
  have e : b ≤ δ := min_le_left ..
  have z : b < r := (min_le_right ..).trans_lt (half_lt_self p)
  have l (t : ℝ) (ht : t ∈ Ioo (x-b) (x+b)) (n : t ≠ x) (v : t ∈ S) : False :=
    k (show t ∈ ball x r by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;>
      linarith [ht.1,ht.2]) (Finset.mem_erase.mpr ⟨n,v⟩)
  have c : x ∈ Icc (x-δ) (x+δ) := ⟨by linarith,by linarith⟩
  obtain ⟨M,hM,bound⟩ := twoSides m
    (j (x-b) ⟨by linarith,by linarith⟩ x c (by linarith)
      (Set.disjoint_left.mpr fun t ht => l t ⟨ht.1,by linarith [ht.2]⟩ ht.2.ne))
    (j x c (x+b) ⟨by linarith,by linarith⟩ (by linarith)
      (Set.disjoint_left.mpr fun t ht => l t ⟨by linarith [ht.1],ht.2⟩ ht.1.ne'))
  refine theorem_11_8_10 a ⟨M,hM,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) m] with t ht
  have s := bound |t| ⟨abs_nonneg _,by simpa [mem_closedBall,Real.dist_eq] using ht⟩
  rcases le_total t 0 with v|v
  · simpa [abs_of_nonpos v,sub_neg_eq_add] using s.1
  simpa [abs_of_nonneg v] using s.2
abbrev SmoothBetweenCuts := @corollary_11_8_11 -- 202:21-25 Exclude cuts other than the center and bound slopes separately on the two remaining pieces.
abbrev exercise_11_8_3 := @corollary_11_8_11
abbrev PiecewiseConvergenceProof := @exercise_11_8_3 -- 206:7-10 The two one-sided estimates give the same anchored modulus as on a smooth neighborhood.

private theorem liftPeriod (p : Function.Periodic f Turn) (h : CRI f (-π) π) :
    ∃ F : PeriodL2, F =ᵐ[haarAddCircle] liftIoc Turn (-π) f ∧ fourierCoeff F = Spectrum f := by
  have b : -π+Turn = π := by unfold Turn; ring
  have m : MemLp f 2 (volume.restrict (Ioc (-π) (-π+Turn))) := by
    rw [b]; exact (p194_l31 p h).2
  have l := m.memLp_liftIoc.haarAddCircle
  refine ⟨l.toLp _,l.coeFn_toLp,?_⟩
  rw [fourierCoeff_congr_ae l.coeFn_toLp]
  funext n
  rw [p200_l05,p194_l25]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
  rw [liftIoc_coe_apply (by rwa [b])]

private theorem periodIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Torus → E) (v : ℝ → E) (h : ∀ t ∈ Ioc (-π) π, u t = v t) :
    (∫ z, u z ∂haarAddCircle) = (1/Turn:ℝ) • ∫ t in -π..π, v t := by
  rw [integral_haarAddCircle,one_div,← AddCircle.intervalIntegral_preimage Turn (-π),
    show -π+Turn = π by unfold Turn; ring]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
  exact h t ht

private theorem periodError {F : PeriodL2} (l : F =ᵐ[haarAddCircle] liftIoc Turn (-π) f)
    (v : C(Torus,ℂ)) :
    ‖F - ContinuousMap.toLp 2 haarAddCircle ℂ v‖^2 =
      (1/Turn:ℝ) * ∫ t in -π..π, ‖f t-v t‖^2 := by
  rw [(p205_l03 _ (F - ContinuousMap.toLp 2 haarAddCircle ℂ v) F).2]
  trans ∫ z : Torus, ‖liftIoc Turn (-π) f z-v z‖^2 ∂haarAddCircle
  · apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub F (ContinuousMap.toLp 2 haarAddCircle ℂ v),l,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle v] with z a b c
    rw [a,Pi.sub_apply,b,c]
  apply periodIntegral
  intro t ht
  rw [liftIoc_coe_apply (by rwa [show -π+Turn = π by unfold Turn; ring])]

theorem p204_l15 (p : Function.Periodic f Turn) (h : CRI f (-π) π)
    (q : Function.Periodic g Turn) (k : CRI g (-π) π) :
    Tendsto (fun N => (1/Turn:ℝ) * ∫ t in -π..π, ‖f t-truncation f N t‖^2) atTop (𝓝 0) ∧
      HasSum (fun n => Spectrum f n * conj (Spectrum g n))
        ((1/Turn:ℝ) • IntervalPairing (-π) π f g) := by
  obtain ⟨F,l,c⟩ := liftPeriod p h
  obtain ⟨G,m,d⟩ := liftPeriod q k
  obtain ⟨t,r,_⟩ := theorem_11_8_13 F G
  rw [c,d] at r
  rw [c] at t
  constructor
  · refine t.congr' (Eventually.of_forall fun N => ?_)
    let v : C(Torus,ℂ) := ∑ n ∈ frequencies N, Spectrum f n • fourier n
    have e := periodError l v
    simpa [v,map_sum,map_smul,fourierLp,ContinuousMap.sum_apply,(p192_l23 _ _).2,
      truncation,SymmetricSum,p194_l15,FormalFourierTerm,p193_l77] using e
  have e : ⟪G,F⟫_ℂ = (1/Turn:ℝ) • IntervalPairing (-π) π f g := by
    rw [(p205_l03 _ F G).1]
    trans ∫ z : Torus, liftIoc Turn (-π) f z*conj (liftIoc Turn (-π) g z) ∂haarAddCircle
    · apply integral_congr_ae
      filter_upwards [l,m] with z a b using by rw [a,b]
    unfold IntervalPairing p197_l08
    apply periodIntegral
    intro x hx
    have b : x ∈ Ioc (-π) (-π+Turn) := by rwa [show -π+Turn = π by unfold Turn; ring]
    rw [liftIoc_coe_apply b,liftIoc_coe_apply b]
  rwa [← e]
abbrev ProperPeriodParseval := @p204_l15 -- 204:3-60 Transfer the error limit and mixed pairing from Haar classes back to two proper periodic functions.

private theorem densePeriodic (f : PeriodL2) (ε : ℝ) (e : 0 < ε) :
    ∃ g : C(Torus,ℂ), ‖f - ContinuousMap.toLp 2 haarAddCircle ℂ g‖ < ε := by
  have d : DenseRange (ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle Turn _) ℂ) :=
    ContinuousMap.toLp_denseRange ℂ haarAddCircle ℂ (by norm_num)
  obtain ⟨g,⟨v,rfl⟩,r⟩ := Metric.mem_closure_iff.mp (d f) ε e
  exact ⟨v,by rwa [← dist_eq_norm]⟩
theorem exercise_11_8_4 (p : Function.Periodic f Turn) (h : CRI f (-π) π) (ε : ℝ) (e : 0 < ε) :
    ∃ u : ℝ → ℂ, Continuous u ∧ Function.Periodic u Turn ∧
      MeanSquareSize (-π) π (f-u) < ε := by
  obtain ⟨F,l,_⟩ := liftPeriod p h
  have b : 0 < Turn := by unfold Turn; positivity
  obtain ⟨v,j⟩ := densePeriodic F (ε / Real.sqrt Turn) (by positivity)
  refine ⟨fun t => v (t : Torus),v.continuous.comp (AddCircle.continuous_mk' Turn),
    fun t => by dsimp only; rw [AddCircle.coe_add_period],?_⟩
  have w : ‖F - ContinuousMap.toLp 2 haarAddCircle ℂ v‖^2 < (ε / Real.sqrt Turn)^2 := by
    nlinarith [norm_nonneg (F - ContinuousMap.toLp 2 haarAddCircle ℂ v)]
  rw [periodError l v,div_pow,Real.sq_sqrt b.le,one_div,inv_mul_eq_div,
    div_lt_div_iff_of_pos_right b] at w
  exact (Real.sqrt_lt' e).mpr w
abbrev ApproximateInMean := @exercise_11_8_4 -- 206:11-12 Lift a proper period to Haar classes, approximate continuously and undo the length normalization.

def spiral (x : ℝ) := Complex.exp (-1+x*Complex.I)
theorem exercise_11_8_10 :
    ContDiff ℝ ∞ (fun x => ((1-spiral x)⁻¹).im) ∧
    ∀ x : ℝ, HasSum (fun n : ℕ => Real.exp (-(n:ℝ))*Real.sin (n*x)) ((1-spiral x)⁻¹).im := by
  have a (x) : ‖spiral x‖ < 1 := by simp [spiral,Complex.norm_exp]
  constructor
  · have b (x) : 1-spiral x ≠ 0 := sub_ne_zero.mpr (fun e => by
      have h := a x; rw [← e,norm_one] at h; exact lt_irrefl _ h)
    exact Complex.imCLM.contDiff.comp ((contDiff_const.sub
      (show ContDiff ℝ ∞ spiral by
          have cast : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
          unfold spiral; fun_prop)).inv b)
  intro x
  convert Complex.hasSum_im (hasSum_geometric_of_norm_lt_one (a x)) using 1
  funext n
  simp [spiral,← Complex.exp_nat_mul,Complex.exp_im,mul_add,mul_assoc]
abbrev SmoothGeometricSines := exercise_11_8_10 -- 207:3-8 The zeroth sine vanishes and a geometric resolvent with no real poles sums the rest.

theorem exercise_11_8_13 (a : ℕ → ℝ) (t : Tendsto a atTop (𝓝 0)) :
    ∃ f : C(Torus,ℂ), ∀ N : ℕ, ∃ k ≥ N, a k ≤ ‖fourierCoeff f (k:ℤ)‖ := by
  let b (n : ℕ) := (1/2:ℝ)^n
  have p (n) : 0 < b n := by unfold b; positivity
  obtain ⟨s,hs,v⟩ := t.subseq_mem (V := fun n => Iio (b n)) (fun n => Iio_mem_nhds (p n))
  let u (n : ℕ) : C(Torus,ℂ) := (b n:ℂ) • fourier (s n)
  have r : Summable u := by
    apply Summable.of_norm
    simpa [u,norm_smul,fourier_norm,abs_of_pos (p _)] using
      (show Summable b from summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine ⟨∑' n, u n,fun N => ⟨s N,hs.id_le N,?_⟩⟩
  let L := ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle Turn _) ℂ
  have bsum := (innerSL ℂ (fourierLp (T := Turn) 2 (s N))).hasSum (L.hasSum r.hasSum)
  have w (g : C(Torus,ℂ)) :
      innerSL ℂ (fourierLp (T := Turn) 2 (s N)) (L g) = fourierCoeff g (s N) := by
    rw [← fourierCoeff_toLp,← fourierBasis_repr,fourierBasis.repr_apply_apply,coe_fourierBasis]
    rfl
  simp only [Function.comp_def,w] at bsum
  have calcTerm (n : ℕ) : fourierCoeff (u n) (s N) = if n = N then (b N:ℂ) else 0 := by
    change fourierCoeff ((b n:ℂ) • (⇑(fourier (s n) : C(Torus,ℂ)))) _ = _
    rw [fourierCoeff.const_smul,fourierCoeff_fourier]
    by_cases j : n = N
    · simp [j]
    simp [Pi.single_apply,j,Ne.symm (hs.injective.ne j)]
  simp_rw [calcTerm] at bsum
  rw [← bsum.tsum_eq,tsum_ite_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p N)]
  exact le_of_lt (v N)
abbrev ArbitrarilySlowSubsequence := exercise_11_8_13 -- 207:39-46 Place geometric weights on sparse modes selected from a null sequence and recover them by projection.

private theorem allIntervals (a : AngularData f) (u v : ℝ) : IntervalIntegrable f volume u v :=
  a.1.intervalIntegrable (by unfold Turn; positivity) (t := -π)
    (by rw [show -π+Turn = π by unfold Turn; ring]; exact a.2.1) u v

private theorem primitiveSpectrumEstimate (p : Function.Periodic f Turn)
    (i : ∀ a b, IntervalIntegrable g volume a b)
    (b : ∀ a b, ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ‖g t‖ ≤ K)
    (e : ∀ t, f t = f 0 + ∫ y in (0:ℝ)..t, g y) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n ≠ 0 → ‖Spectrum f n‖ ≤ C/|(n:ℝ)| := by
  obtain ⟨M,m,k⟩ := b (-Turn) Turn
  have q : Continuous f := by
    rw [show f = fun t => f 0 + ∫ y in (0:ℝ)..t, g y from funext e]
    exact continuous_const.add (intervalIntegral.continuous_primitive i 0)
  refine ⟨M*π,by positivity,fun n hn => ?_⟩
  let s := π/(n:ℝ)
  have v : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  have w : |s| = π/|(n:ℝ)| := by unfold s; rw [abs_div,abs_of_pos Real.pi_pos]
  have j : |s| ≤ π := w.le.trans (div_le_self Real.pi_pos.le v)
  let u := fun y => Mode (-n) y*f y
  have c : Continuous u := by unfold u Mode p192_l17 phase; fun_prop
  have r : Function.Periodic u Turn := fun t => by unfold u; rw [p192_l52,p]
  have l : (∫ y in -π..π, u (y+s)) = ∫ y in -π..π, u y := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa [show -π+s+Turn = π+s by unfold Turn; ring,show -π+Turn = π by unfold Turn; ring]
      using r.intervalIntegral_add_eq (-π+s) (-π)
  have d : ∀ y, Mode (-n) (y+s) = -Mode (-n) y := by
    intro y
    have z : ((-n:ℤ):ℝ)*s = -π := by
      unfold s; push_cast; field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn]
    rw [Mode,p192_l17,mul_add,z,phaseAdd,show phase (-π) = -1 by
      simpa [p166_l44.2.1] using (p165_l53 0 π).2.1.symm,mul_neg_one]
    rfl
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (C := M*|s|) (f := fun y => u y + u (y+s)) (by
      intro y hy
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
      unfold u; rw [d,neg_mul,← sub_eq_add_neg,← mul_sub,norm_mul,modeNorm,one_mul,norm_sub_rev]
      have yb := hy.1
      have yt := hy.2
      rw [e (y+s),e y,add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (i 0 y) (i y (y+s)),add_sub_cancel_left]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y+s)
        (f := g) (C := M) (fun t ht => by
          rcases mem_uIoc.mp ht with ht|ht <;> apply k <;> unfold Turn <;>
            constructor <;> linarith [ht.1,ht.2,(abs_le.mp j).1,(abs_le.mp j).2]))
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _)
    ((show Continuous (fun x => u (x+s)) from c.comp (continuous_id.add continuous_const)).intervalIntegrable _ _),l,← two_smul ℝ,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by linarith [Real.pi_pos] : 0 < π- -π)] at h
  rw [p194_l25,norm_smul,Real.norm_eq_abs,abs_of_pos (by unfold Turn; positivity),
    one_div,inv_mul_le_iff₀ (by unfold Turn; positivity : 0 < Turn),mul_div_assoc,← w]
  change ‖∫ y in -π..π, u y‖ ≤ _
  unfold Turn
  nlinarith [norm_nonneg (∫ y in -π..π, u y)]

theorem exercise_11_8_11 (p : Function.Periodic f Turn)
    (i : ∀ a b, a ≤ b → CRI g a b)
    (e : ∀ t, f t = f 0 + ∫ y in (0:ℝ)..t, g y) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, n ≠ 0 → ‖Spectrum f n‖ ≤ C/|(n:ℝ)| := by
  refine primitiveSpectrumEstimate p (g := g) ?_ ?_ e
  · intro a b
    rcases le_total a b with h|h
    · exact (p142_l53 (i a b h)).1
    exact (p142_l53 (i b a h)).1.symm
  intro a b
  obtain ⟨u,U,r⟩ := (i (min a b) (max a b) (min_le_max ..)).1.2.1
  obtain ⟨v,V,s⟩ := (i (min a b) (max a b) (min_le_max ..)).2.2.1
  refine ⟨|u|+|U|+(|v|+|V|)+1,by positivity,fun t ht => ?_⟩
  have z : t ∈ Icc (min a b) (max a b) :=
    ⟨(min_le_left ..).trans ht.1,ht.2.trans (le_max_right ..)⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply le_add_of_le_of_nonneg _ zero_le_one
  exact add_le_add (abs_le.mpr ⟨by linarith [(r t z).1,neg_le_abs u,abs_nonneg U],
      by linarith [(r t z).2,le_abs_self U,abs_nonneg u]⟩)
    (abs_le.mpr ⟨by linarith [(s t z).1,neg_le_abs v,abs_nonneg V],
      by linarith [(s t z).2,le_abs_self V,abs_nonneg v]⟩)
abbrev PrimitiveSpectrumBound := @exercise_11_8_11 -- 207:9-19 A shift by half a wavelength reverses the mode while the bounded integrand controls the primitive increment.

private theorem evenKernel (N : ℕ) (s : ℝ) : Dirichlet N (-s) = Dirichlet N s := by
  unfold Dirichlet p200_l71
  refine Finset.sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_
  · simp [frequencies] <;> intros <;> omega
  · simp [frequencies] <;> intros <;> omega
  · simp
  · simp
  · intro i _; simp [Mode,p192_l17]

private theorem averageJump (a : AngularData f) (d : 0 < δ)
    (M : ℝ) (p : 0 < M) (c : ℂ)
    (k : ∀ t ∈ Ioc 0 δ, ‖(f (x-t)+f (x+t))-c‖ ≤ M*t) :
    Tendsto (fun N => truncation f N x) atTop (𝓝 (c/2)) := by
  classical
  let u := fun t => f (x-t)
  let v := fun t => u t + u (-t)
  let G := fun t : ℝ => if (t : Torus) = 0 then c else v t
  have it : IntervalIntegrable u volume (-π) π := by
    simpa [u] using (allIntervals a (x- -π) (x-π)).comp_sub_left x
  have jt : IntervalIntegrable (fun t => u (-t)) volume (-π) π := by
    simpa using (IntervalIntegrable.iff_comp_neg).mp it.symm
  have z : ∀ t ∈ Ioc (-π) π, G t = if t = 0 then c else v t := by
    intro t ht
    have w : -π+Turn = π := by unfold Turn; ring
    have l := AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := Turn)
      (show t ∈ Ioc (-π) (-π+Turn) by rwa [w])
      (show (0:ℝ) ∈ Ioc (-π) (-π+Turn) by rw [w]; constructor <;> linarith [Real.pi_pos])
    simpa [G] using if_congr l (Eq.refl c) (Eq.refl (v t))
  have m : G =ᵐ[volume.restrict (uIoc (-π) π)] v := by
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (volume.restrict (Ioc (-π) π)).ae_ne 0] with t ht n
    rw [z t ht,if_neg n]
  have ga : AngularData G := by
    obtain ⟨B,b⟩ := a.2.2
    refine ⟨fun t => ?_,(it.add jt).congr_ae m.symm,max ‖c‖ (B+B),fun t => ?_⟩
    · unfold G v u
      rw [AddCircle.coe_add_period,← a.1 (x-(t+Turn)),show x-(t+Turn)+Turn = x-t by ring,
        show x- -(t+Turn) = x- -t+Turn by ring,a.1]
    unfold G; split
    · exact le_max_left ..
    exact (norm_add_le ..).trans ((add_le_add (b _) (b _)).trans (le_max_right ..))
  have L : AtMostLinear G 0 := by
    refine ⟨M,p,?_⟩
    filter_upwards [ball_mem_nhds (0:ℝ) (lt_min d Real.pi_pos)] with t ht
    rw [mem_ball,Real.dist_eq,sub_zero,lt_min_iff] at ht
    have w := abs_lt.mp ht.2
    rw [zero_add,z t ⟨w.1,w.2.le⟩,show G 0 = c by simp [G]]
    rcases lt_trichotomy t 0 with l|l|l
    · rw [if_neg l.ne,abs_of_neg l]
      simpa [v,u,sub_eq_add_neg,add_comm] using k (-t)
        ⟨by linarith,by rw [← abs_of_neg l]; exact ht.1.le⟩
    · simp [l]
    rw [if_neg l.ne',abs_of_pos l]
    simpa [v,u,sub_neg_eq_add] using k t ⟨l,by rw [← abs_of_pos l]; exact ht.1.le⟩
  have iden (N) : truncation G N 0 = 2*truncation f N x := by
    have kc := (p201_l58 N).1
    have j : (∫ t in -π..π, u (-t)*Dirichlet N t) = ∫ t in -π..π, u t*Dirichlet N t := by
      simpa [evenKernel] using intervalIntegral.integral_comp_neg (a := -π) (b := π)
        (fun t => u t*Dirichlet N t)
    rw [p201_l03 ga.2.1,p201_l29 a.2.1 a.1]
    simp_rw [zero_sub,evenKernel]
    rw [intervalIntegral.integral_congr_ae_restrict (f := fun t => G t*Dirichlet N t)
      (g := fun t => (u t+u (-t))*Dirichlet N t)
      (m.mul (EventuallyEq.rfl)),show (fun t => (u t+u (-t))*Dirichlet N t) =
        (fun t => u t*Dirichlet N t+u (-t)*Dirichlet N t) by funext; ring,
      intervalIntegral.integral_add (it.mul_continuousOn kc.continuousOn)
        (jt.mul_continuousOn kc.continuousOn),j,smul_add,two_mul]
  have q := (theorem_11_8_10 ga L).div_const (2:ℂ)
  simpa [iden,show G 0 = c by simp [G],mul_div_cancel_left₀] using q

theorem exercise_11_8_12_b (a : AngularData f) (d : 0 < δ)
    (l : ContDiffOn ℝ 1 g (Icc (x-δ) x)) (r : ContDiffOn ℝ 1 h (Icc x (x+δ)))
    (e : EqOn f g (Ico (x-δ) x)) (w : EqOn f h (Ioc x (x+δ))) :
    Tendsto (fun N => truncation f N x) atTop (𝓝 ((g x+h x)/2)) := by
  obtain ⟨M,m,k⟩ := twoSides d l r
  refine averageJump a d (M+M) (by positivity) _ (fun t ht => ?_)
  obtain ⟨p,q⟩ := k t (Ioc_subset_Icc_self ht)
  rw [e (show x-t ∈ Ico (x-δ) x from ⟨by linarith [ht.2],by linarith [ht.1]⟩),
    w (show x+t ∈ Ioc x (x+δ) from ⟨by linarith [ht.1],by linarith [ht.2]⟩),
    add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add p q)
abbrev OneSidedMean := @exercise_11_8_12_b -- 207:24-38 Reflect the two sides, repair the center modulo a period and exploit the even convolution kernel.

theorem exercise_11_8_12_a (p : Function.Periodic f Turn)
    (l : ∀ t ∈ Ioo (-π) 0, f t = 0) (r : ∀ t ∈ Ioo 0 π, f t = 1) :
    Tendsto (fun N => truncation f N 0) atTop (𝓝 (1/2)) := by
  have i : IntervalIntegrable f volume (-π) π := by
    have a : IntervalIntegrable f volume (-π) 0 :=
      (intervalIntegrable_const (c := (0:ℂ))).congr_uIoo (by
        rw [uIoo_of_le (by linarith [Real.pi_pos])]; exact fun t ht => (l t ht).symm)
    exact a.trans ((intervalIntegrable_const (c := (1:ℂ))).congr_uIoo (by
      rw [uIoo_of_le Real.pi_pos.le]; exact fun t ht => (r t ht).symm))
  have a : AngularData f := by
    refine ⟨p,i,1+‖f 0‖+‖f π‖,fun t => ?_⟩
    obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < Turn by unfold Turn; positivity) t (-π)
    rw [show -π+Turn = π by unfold Turn; ring] at hn
    rw [← p.zsmul n t]
    generalize t+n • Turn = y at hn ⊢
    rcases lt_trichotomy y 0 with v|v|v
    · rw [l y ⟨hn.1,v⟩,norm_zero]; positivity
    · rw [v]; linarith [norm_nonneg (f π)]
    rcases hn.2.eq_or_lt with b|b
    · rw [b]; linarith [norm_nonneg (f 0)]
    rw [r y ⟨v,b⟩,norm_one]; linarith [norm_nonneg (f 0),norm_nonneg (f π)]
  refine averageJump a (half_pos Real.pi_pos) 1 zero_lt_one 1 (fun t ht => ?_)
  rw [zero_sub,zero_add,l (-t) ⟨by linarith [ht.2,Real.pi_pos],by linarith [ht.1]⟩,
    r t ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩]
  simpa using ht.1.le
abbrev StepLimit := @exercise_11_8_12_a -- 207:20-23 The step has midpoint limit independent of its endpoint assignments.

end Lebl.BasicAnalysis2.Chapter11
