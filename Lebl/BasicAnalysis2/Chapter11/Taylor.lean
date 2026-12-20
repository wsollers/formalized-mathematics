import Lebl.BasicAnalysis2.Chapter11.Disks
import Lebl.BasicAnalysis1.Chapter05.ExpSeries

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Metric FormalMultilinearSeries
open scoped Topology ENNReal NNReal ContDiff

theorem theorem_11_3_5 (u : ℕ → ℕ → ℂ) (row : ∀ k, Summable fun m => ‖u k m‖)
    (all : Summable fun k => ∑' m, ‖u k m‖) :
    (∀ k, Summable (u k)) ∧ (∀ m, Summable fun k => u k m) ∧
    Summable (fun k => ∑' m, u k m) ∧ Summable (fun m => ∑' k, u k m) ∧
    (∑' k, ∑' m, u k m) = ∑' m, ∑' k, u k m := by
  have h : Summable (Function.uncurry u) := Summable.of_norm
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨row,all⟩)
  exact ⟨h.prod_factor,h.prod_symm.prod_factor,h.prod,h.prod_symm.prod,h.tsum_comm.symm⟩
abbrev AbsoluteFubini := theorem_11_3_5 -- 157:36-158:76 Absolute row sums with summable totals allow both iterations, including all inner and outer convergences.

theorem p158_l03 (u : ℕ → ℕ → ℂ) (row : ∀ k, Summable fun m => ‖u k m‖)
    (all : Summable fun k => ∑' m, ‖u k m‖) :
    let v := fun k n => ∑ i ∈ Finset.range n, u k i
    (∀ k, Tendsto (v k) atTop (𝓝 (∑' m, u k m))) ∧
      TendstoUniformly («prefix» v) (fun n => ∑' k, v k n) atTop := by
  exact ⟨fun k => (row k).of_norm.hasSum.tendsto_sum_nat,tendstoUniformly_tsum_nat all
    fun k n => (norm_sum_le _ _).trans ((row k).sum_le_tsum _ (fun i _ => norm_nonneg _))⟩
abbrev UniformRowsAtReciprocals := p158_l03 -- 157:74-158:41 With n representing 1/n, finite row values converge at the missing endpoint and their outer sum converges uniformly.

def realSeries (c : ℕ → ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
@[simp] theorem realCoeff (c : ℕ → ℂ) (n : ℕ) : (realSeries c).coeff n = c n := by
  simp [coeff,realSeries]

variable {c : ℕ → ℂ} {r a x : ℝ} {f : ℝ → ℂ}

theorem p159_l113 (h : ∀ x : ℝ, |x| < r → ∃ w, OrderedSum (fun n => c n*(x : ℂ)^n) w) :
    ENNReal.ofReal r ≤ Radius c := by
  apply le_of_forall_lt_imp_le_of_dense
  intro s hs
  have k := ne_top_of_lt hs
  obtain ⟨w,t⟩ := h s.toReal (by simpa using (ENNReal.lt_ofReal_iff_toReal_lt k).mp hs)
  simpa [← ofReal_norm,ENNReal.ofReal_toReal k] using p155_l36 t
abbrev RealConvergenceGivesDisk := @p159_l113 -- 159:113-115 Real radial convergence forces convergence throughout the corresponding complex disk.

theorem realOnDisk (p : 0 < r)
    (h : ∀ x : ℝ, |x| < r → OrderedSum (fun n => c n*(x : ℂ)^n) (f (a+x))) :
    HasFPowerSeriesOnBall f (realSeries c) a (ENNReal.ofReal r) := by
  have l := p159_l113 (c := c) (r := r) fun y hy => ⟨_,h y hy⟩
  refine ⟨l.trans (radius_le_of_le (by intro n; simp [norm_apply_eq_norm_coef,ofScalars_norm])),
    ENNReal.ofReal_pos.mpr p,fun {y} hy => ?_⟩
  have k : |y| < r := by simpa [eball_ofReal,mem_ball,Real.dist_eq] using hy
  have s := insideDisk (c := c) (z := y) (lt_of_lt_of_le
    (by simpa [← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_lt_ofReal_iff p] using k) l)
  rw [← tendsto_nhds_unique s.hasSum.tendsto_sum_nat (h y k)]
  simpa [apply_eq_pow_smul_coeff,Complex.real_smul,mul_comm] using s.hasSum

theorem p156_l61 {K : Type*} [NontriviallyNormedField K] [NormedSpace K ℂ]
    {F : K → ℂ} {p : FormalMultilinearSeries K K ℂ} {a : K} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall F p a r) (n : ℕ) :
    iteratedDeriv n F a = n.factorial • p.coeff n := by
  rw [iteratedDeriv_eq_iteratedFDeriv,h.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [FormalMultilinearSeries.coeff,ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,Function.comp_def]
  rfl
abbrev FactorialCoefficient := @p156_l61 -- 156:60-64 Each iterated derivative at the center identifies its coefficient uniquely.

theorem p156_l37 (c : ℕ → ℂ) (x : ℝ) (n : ℕ) :
    c n*(x : ℂ)^n = ((c n).re*x^n : ℝ) + ((c n).im*x^n : ℝ)*Complex.I := by
  push_cast; rw [mul_right_comm ((c n).im : ℂ),← add_mul,Complex.re_add_im]
abbrev SplitRealPowerTerms := p156_l37 -- 156:37-50 On a real radius the two real series recombine termwise.

theorem p157_l17 (a z : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    PowerTerm c a n (z+a) = c n*z^n := by simp [PowerTerm,p153_l08]
abbrev ShiftToOrigin := p157_l17 -- 157:17-31 Translation makes the center zero.
abbrev p157_l07 := Lebl.BasicAnalysis1.Chapter05.exercise_5_4_11_c
abbrev FlatFunctionTaylorFailure := p157_l07 -- 157:5-16 Volume I, Exercise 5.4.11(c): the flat exponential has zero Taylor series but is nonzero to the right.
abbrev p157_l14 := Lebl.BasicAnalysis1.Chapter05.exercise_5_4_11_b
abbrev FlatFunctionSmoothness := p157_l14 -- 157:7-16 Volume I, Exercise 5.4.11(b): the zero extension is smooth across the origin.

theorem theorem_11_3_6 (p : 0 < r)
    (h : ∀ t : ℝ, |t| < r → OrderedSum (fun n => c n*(t : ℂ)^n) (f t))
    (ha : |a| < r) (hx : |x-a| < r-|a|) :
    HasSum (fun n => iteratedDeriv n f a / (n.factorial : ℂ) * ((x-a : ℝ) : ℂ)^n) (f x) := by
  have H := realOnDisk (a := 0) (c := c) (f := f) p (fun t ht => by simpa using h t ht)
  have k : (‖a‖₊ : ℝ≥0∞) < ENNReal.ofReal r := by
    simpa [← enorm_eq_nnnorm,← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_lt_ofReal_iff p] using ha
  have G := H.changeOrigin k
  rw [zero_add] at G
  have b : x ∈ eball a (ENNReal.ofReal r - ‖a‖₊) := by
    rw [← enorm_eq_nnnorm,← ofReal_norm,← ENNReal.ofReal_sub _ (norm_nonneg _),eball_ofReal]
    simpa [mem_ball,Real.dist_eq,Real.norm_eq_abs] using hx
  convert! G.hasSum_sub b using 1
  funext n
  rw [p156_l61 G,apply_eq_pow_smul_coeff,nsmul_eq_mul,Complex.real_smul,Complex.ofReal_pow]
  have e : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
abbrev TaylorOnInscribedInterval := @theorem_11_3_6 -- 158:79-159:112 Real Taylor series represents the sum up to the nearer end of the original interval.

theorem p158_l94 (ha : |a| < r) (s : ℝ) :
    ball a s ⊆ Ioo (-r) r ↔ s ≤ r-|a| := by
  rw [Real.ball_eq_Ioo]
  constructor
  · intro h
    by_contra! e
    rw [abs_lt] at ha
    rcases le_total 0 a with u|u
    · rw [abs_of_nonneg u] at e
      exact (lt_irrefl r) (h (show r ∈ Ioo (a-s) (a+s) from ⟨by linarith,by linarith⟩)).2
    rw [abs_of_nonpos u] at e
    exact (lt_irrefl (-r)) (h (show -r ∈ Ioo (a-s) (a+s) from ⟨by linarith,by linarith⟩)).1
  · intro h
    exact Ioo_subset_Ioo (by linarith [neg_le_abs a]) (by linarith [le_abs_self a])
abbrev LargestSymmetricSubinterval := @p158_l94 -- 158:94-95 The guaranteed radius is geometrically maximal for containment.

theorem p159_l19 (c : ℕ → ℂ) (a x : ℝ) (k : ℕ) :
    (∑ m ∈ Finset.range (k+1), c k*k.choose m*(a : ℂ)^(k-m)*((x-a : ℝ) : ℂ)^m) = c k*(x : ℂ)^k ∧
    (∑ m ∈ Finset.range (k+1), ‖c k*k.choose m*(a : ℂ)^(k-m)*((x-a : ℝ) : ℂ)^m‖) =
      ‖c k‖*(|x-a|+|a|)^k := by
  constructor
  · conv_rhs => rw [show (x : ℂ) = ((x-a : ℝ) : ℂ)+a by push_cast; ring,add_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · rw [add_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [norm_mul,norm_pow,← Complex.ofReal_sub,Real.norm_eq_abs]; ring
abbrev BinomialRowMass := p159_l19 -- 159:3-88 Signed and absolute binomial rows give the translated powers and the Fubini majorant.

theorem corollary_11_3_7 {a b : ℂ} {f : ℂ → ℂ} (p : 0 < r)
    (h : ∀ z ∈ ball a r, OrderedSum (fun n => c n*(z-a)^n) (f z)) (k : b ∈ ball a r) :
    ∃ d : ℕ → ℂ, ∀ z ∈ ball b (r-‖b-a‖), HasSum (fun n => d n*(z-b)^n) (f z) := by
  have l : (‖b-a‖₊ : ℝ≥0∞) < ENNReal.ofReal r := by
    simpa [← enorm_eq_nnnorm,← ofReal_norm,ENNReal.ofReal_lt_ofReal_iff p,mem_ball,dist_eq_norm] using k
  have H := (onDisk p h).changeOrigin l
  rw [add_sub_cancel,← enorm_eq_nnnorm,← ofReal_norm,← ENNReal.ofReal_sub _ (norm_nonneg _)] at H
  refine ⟨((ofScalars ℂ c).changeOrigin (b-a)).coeff,fun z hz => ?_⟩
  simpa [apply_eq_pow_smul_coeff,mul_comm] using H.hasSum_sub (y := z) (by rwa [eball_ofReal])
abbrev RecenterComplexSeries := @corollary_11_3_7 -- 159:116-160:36 Translate to any interior point, losing at most its displacement in radius.

theorem p160_l12 (b : ℂ) (h : b ≠ 0) :
    let t := star b / (‖b‖ : ℂ)
    ‖t‖ = 1 ∧ ‖1/t‖ = 1 ∧ t*b = ‖b‖ := by
  have e := norm_ne_zero_iff.mpr h
  have j : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast e
  refine ⟨by simp [norm_div,e],by simp [norm_div,e],?_⟩
  dsimp
  rw [div_mul_eq_mul_div,mul_comm ((starRingEnd ℂ) b),Complex.mul_conj',sq,mul_div_cancel_right₀ _ j]
abbrev RotateToPositiveAxis := p160_l12 -- 159:120-160:36 The normalized conjugate rotates b onto the positive real ray.

theorem lemma_11_3_8 {f : ℂ → ℂ} (p : 0 < r)
    (h : ∀ z ∈ ball (0 : ℂ) r, OrderedSum (fun n => c n*z^n) (f z))
    (z : ℕ → ℂ) (t : Tendsto z atTop (𝓝 0)) (k : ∀ n, z n ≠ 0)
    (w : ∀ n, f (z n) = 0) : ∀ n, c n = 0 := by
  have H := onDisk (a := 0) (f := f) (c := c) p (by simpa using h)
  have u : Tendsto z atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall k⟩
  have q : f =ᶠ[𝓝 0] fun _ => 0 := H.hasFPowerSeriesAt.analyticAt.frequently_zero_iff_eventually_zero.mp
    (fun e => by obtain ⟨n,v⟩ := (u.eventually e).exists; exact v (w n))
  intro n
  have v := q.iteratedDeriv_eq n
  rw [p156_l61 H] at v
  simpa [nsmul_eq_mul,coeff_ofScalars,Nat.factorial_ne_zero] using v
abbrev AccumulatingZerosKillCoefficients := @lemma_11_3_8 -- 160:51-75 Noncentral zeros approaching the center force every coefficient to vanish.

def p160_l77 {X : Type*} [MetricSpace X] (x : X) (s : Set X) := x ∈ closure (s \ {x})
abbrev ClusterPoint := @p160_l77 -- 160:77-78 A cluster point lies in the closure after deleting itself.
theorem theorem_11_3_9 {U E : Set ℂ} {f g : ℂ → ℂ} {z : ℂ} (_o : IsOpen U)
    (u : IsConnected U) (h : AnalyticOnNhd ℂ f U) (k : AnalyticOnNhd ℂ g U)
    (_s : E ⊆ U) (e : EqOn f g E) (a : z ∈ U) (c : ClusterPoint z E) : EqOn f g U :=
  h.eqOn_of_preconnected_of_mem_closure k u.2 a (closure_mono (diff_subset_diff_left
    (show E ⊆ {x | f x = g x} from fun _ hx => e hx)) c)
abbrev ComplexIdentity := @theorem_11_3_9 -- 161:3-34 Agreement on a set with an interior accumulation point implies equality throughout the domain.
theorem p161_l36 {U E : Set ℝ} {f g : ℝ → ℂ} {x : ℝ} (u : IsPreconnected U)
    (h : AnalyticOnNhd ℝ f U) (k : AnalyticOnNhd ℝ g U) (e : EqOn f g E)
    (a : x ∈ U) (c : ClusterPoint x E) : EqOn f g U :=
  h.eqOn_of_preconnected_of_mem_closure k u a (closure_mono (diff_subset_diff_left (show E ⊆ {x | f x = g x} from fun _ t => e t)) c)
abbrev RealIdentity := @p161_l36 -- 161:36-37 The identity principle also applies to real intervals.

end Lebl.BasicAnalysis2.Chapter11
