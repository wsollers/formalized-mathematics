import Trench.IntroductionToRealAnalysis.Chapter04.OrderedSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Series of functions on a set: pointwise and uniform sums, and the facts that
Section 4.4 needs before the numbered results. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04.FunctionSums

open Filter Set Real Ordered
open scoped Topology
variable {F G A B D : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {E : Set ℝ} {a b c x M : ℝ}

abbrev PointwiseLimitOn (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∀ x ∈ E, Tendsto (fun n => F n x) atTop (𝓝 (f x))
abbrev FunctionPartialSum (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, F k x
abbrev PointwiseSeriesOn (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  PointwiseLimitOn (FunctionPartialSum F) f E
abbrev UniformLimitOn (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  TendstoUniformlyOn F f atTop E
abbrev UniformlyCauchyOn (F : ℕ → ℝ → ℝ) (E : Set ℝ) : Prop := UniformCauchySeqOn F atTop E
abbrev UniformSeriesOn (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  UniformLimitOn (FunctionPartialSum F) f E
abbrev SinePowerTerm (p : ℝ) (k : ℕ) (θ : ℝ) : ℝ := sin (index k*θ)/index k^p
abbrev HarmonicSineTerm (k : ℕ) (θ : ℝ) : ℝ := sin (index k*θ)/index k

theorem cauchy (F : ℕ → ℝ → ℝ) (E : Set ℝ) :
    (∃ f, UniformLimitOn F f E) ↔ UniformlyCauchyOn F E := by
  refine ⟨fun ⟨_,h⟩ => h.uniformCauchySeqOn,fun h => ?_⟩
  have p (x : ℝ) : ∃ y, x ∈ E → Tendsto (fun n => F n x) atTop (𝓝 y) := by
    by_cases hx : x ∈ E
    · exact (cauchySeq_tendsto_of_complete (h.cauchySeq hx)).imp fun _ t _ => t
    · exact ⟨0,fun k => (hx k).elim⟩
  choose f hf using p
  exact ⟨f,h.tendstoUniformlyOn_of_tendsto hf⟩

theorem blocks (F : ℕ → ℝ → ℝ) (E : Set ℝ) :
    (∃ f, UniformSeriesOn F f E) ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m, ∀ x ∈ E,
      |∑ j ∈ Finset.Icc m n, F j x| < ε := by
  have e {m n : ℕ} (h : m ≤ n) (x : ℝ) : ∑ j ∈ Finset.Icc m n, F j x =
      FunctionPartialSum F (n+1) x-FunctionPartialSum F m x := by
    rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sub _ (by omega)]
  rw [cauchy,UniformlyCauchyOn,Metric.uniformCauchySeqOn_iff]
  refine forall₂_congr fun ε p => ⟨fun ⟨N,h⟩ => ⟨N,fun m hm n hn x hx => ?_⟩,
    fun ⟨N,h⟩ => ⟨N,fun m hm n hn x hx => ?_⟩⟩
  · rw [e hn]; exact h (n+1) (by omega) m hm x hx
  · wlog k : m < n generalizing m n
    · rcases (not_lt.mp k).eq_or_lt with rfl|l
      · simpa using p
      · rw [dist_comm]; exact this n hn m hm l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    rw [dist_comm,Real.dist_eq,← e (by omega : m ≤ n)]
    exact h m hm n (by omega) x hx

theorem terms (h : UniformSeriesOn F f E) : UniformLimitOn F (fun _ => 0) E := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε p => ?_
  obtain ⟨N,k⟩ := (blocks F E).mp ⟨f,h⟩ ε p
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  simpa using k n hn n le_rfl x hx

theorem majorized (h : ∀ k, ∀ x ∈ E, |F k x| ≤ G k x) (hg : UniformSeriesOn G g E) :
    ∃ f, UniformSeriesOn F f E := by
  refine (blocks F E).mpr fun ε p => ?_
  obtain ⟨N,k⟩ := (blocks G E).mp ⟨g,hg⟩ ε p
  exact ⟨N,fun m hm n hn x hx => ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h i x hx)).trans_lt
      ((le_abs_self _).trans_lt (k m hm n hn x hx))⟩

theorem majorant {M : ℕ → ℝ} (h : ∀ n, ∀ x ∈ E, |F n x| ≤ M n) (hs : Summable M) :
    UniformSeriesOn F (fun x => ∑' n, F n x) E ∧
    UniformSeriesOn (fun n x => |F n x|) (fun x => ∑' n, |F n x|) E ∧
    ∀ x ∈ E, AbsolutelyConvergent (fun n => F n x) :=
  ⟨tendstoUniformlyOn_tsum_nat hs h,
    tendstoUniformlyOn_tsum_nat hs fun n x hx => by simpa using h n x hx,
    fun x hx => absolute.mpr (.of_norm_bounded hs fun n => h n x hx)⟩

theorem variation (ha : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ M)
    (hv : UniformSeriesOn (fun k x => |B k x-B (k+1) x|) g E)
    (hb : UniformLimitOn B (fun _ => 0) E) :
    ∃ s, UniformSeriesOn (fun k x => A k x*B k x) s E := by
  have e (n : ℕ) (x : ℝ) : FunctionPartialSum (fun k x => A k x*B k x) n x =
      FunctionPartialSum (fun k x => FunctionPartialSum A (k+1) x*(B k x-B (k+1) x)) n x +
        FunctionPartialSum A n x*B n x := by
    induction n with
    | zero => simp [FunctionPartialSum]
    | succ n ih => simp only [FunctionPartialSum,Finset.sum_range_succ] at ih ⊢; rw [ih]; ring
  have hM (n : ℕ) (x : ℝ) (hx : x ∈ E) := (ha n x hx).trans (le_abs_self M)
  have l : 0 < |M|+1 := by positivity
  have small {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (h : UniformLimitOn u v E) :
      UniformLimitOn (fun n x => (|M|+1)*u n x) (fun x => (|M|+1)*v x) E :=
    (show UniformContinuous fun y : ℝ => (|M|+1)*y from uniformContinuous_const_mul).comp_tendstoUniformlyOn h
  obtain ⟨s,hs⟩ := majorized (F := fun k x => FunctionPartialSum A (k+1) x*(B k x-B (k+1) x))
    (G := fun k x => (|M|+1)*|B k x-B (k+1) x|) (g := fun x => (|M|+1)*g x)
    (fun k x hx => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hM _ x hx).trans (by linarith)) (abs_nonneg _))
    (by simpa only [UniformSeriesOn,FunctionPartialSum,Finset.mul_sum] using small hv)
  have hz : UniformLimitOn (fun n x => FunctionPartialSum A n x*B n x) (fun _ => 0) E := by
    have t := Metric.tendstoUniformlyOn_iff.mp (small hb)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε p => (t ε p).mono fun n k x hx => ?_
    have q := k x hx
    rw [mul_zero,dist_zero_left,norm_mul,norm_of_nonneg l.le] at q
    rw [dist_zero_left,norm_mul]
    exact (mul_le_mul_of_nonneg_right ((hM n x hx).trans (by linarith)) (norm_nonneg _)).trans_lt q
  refine ⟨s,((hs.add hz).congr (.of_forall fun n x _ => (e n x).symm)).congr_right fun x _ => ?_⟩
  simp

theorem monotoneFactors (ha : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ M)
    (hb : ∀ x ∈ E, Monotone (fun k => B k x) ∨ Antitone (fun k => B k x))
    (h0 : UniformLimitOn B (fun _ => 0) E) :
    ∃ f, UniformSeriesOn (fun k x => A k x*B k x) f E := by
  refine variation (g := fun x => |B 0 x|) ha ?_ h0
  have e (n : ℕ) (x : ℝ) (hx : x ∈ E) :
      ∑ k ∈ Finset.range n, |B k x-B (k+1) x| = |B 0 x-B n x| := by
    rcases hb x hx with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h n.zero_le)),← Finset.sum_range_sub (fun k => B k x)]
      exact Finset.sum_congr rfl fun k _ => by
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h k.le_succ))]
    · rw [abs_of_nonneg (sub_nonneg.mpr (h n.zero_le)),← Finset.sum_range_sub' (fun k => B k x)]
      exact Finset.sum_congr rfl fun k _ => abs_of_nonneg (sub_nonneg.mpr (h k.le_succ))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε p =>
    (Metric.tendstoUniformlyOn_iff.mp h0 ε p).mono fun n k x hx => ?_
  have q := k x hx
  rw [dist_zero_left] at q
  rw [FunctionPartialSum,e n x hx,Real.dist_eq]
  refine (abs_abs_sub_abs_le _ _).trans_lt ?_
  simpa using q

theorem scalarFactors {b : ℕ → ℝ} (ha : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ M)
    (hb : Monotone b ∨ Antitone b) (h0 : Tendsto b atTop (𝓝 0)) :
    ∃ f, UniformSeriesOn (fun k x => b k*A k x) f E := by
  simpa only [mul_comm] using monotoneFactors (B := fun k _ => b k) ha (fun _ _ => hb)
    (h0.tendstoUniformlyOn_const E)

theorem continuousSum (hu : UniformSeriesOn F f E) (hc : ∀ n, ContinuousOn (F n) E) :
    ContinuousOn f E :=
  hu.continuousOn (.of_forall fun _ => continuousOn_finsetSum _ fun i _ => hc i)

theorem integralSum (hab : a < b) (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hu : UniformSeriesOn F f (Icc a b)) :
    ContinuousOn f (Icc a b) ∧
      OrderedSum (fun k => ∫ x in a..b, F k x) (∫ x in a..b, f x) := by
  refine ⟨continuousSum hu hc,?_⟩
  rw [← uIcc_of_le hab.le] at hc hu
  refine (TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (.of_forall fun n => continuousOn_finsetSum _ fun i _ => hc i) hu).congr fun n => ?_
  exact intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable

/-- Uniformly convergent derivatives on a closed interval, with no continuity assumed. -/
theorem derivativeLimit {S D : ℕ → ℝ → ℝ}
    (hd : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (S n) (D n t) (Icc a b) t)
    (hu : UniformLimitOn D g (Icc a b)) (hx : x ∈ Icc a b)
    (h₀ : Tendsto (fun n => S n x) atTop (𝓝 c)) :
    ∃ f, UniformLimitOn S f (Icc a b) ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt f (g t) (Icc a b) t := by
  have close (ε : ℝ) (p : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |(S m s-S n s)-(S m t-S n t)| ≤ ε*|s-t| := by
    obtain ⟨N,h⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn ε p
    exact ⟨N,fun m hm n hn s hs t ht => (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => S m y-S n y) (fun y hy => (hd m y hy).sub (hd n y hy))
      (fun y hy => (h m hm n hn y hy).le) ht hs⟩
  obtain ⟨f,hf⟩ : ∃ f, UniformLimitOn S f (Icc a b) := by
    refine (cauchy _ _).mpr (Metric.uniformCauchySeqOn_iff.mpr fun ε p => ?_)
    have l : 0 < 2*(|b-a|+1) := by positivity
    obtain ⟨N,h⟩ := close _ (div_pos p l)
    obtain ⟨K,k⟩ := Metric.cauchySeq_iff.mp h₀.cauchySeq _ (half_pos p)
    refine ⟨max N K,fun m hm n hn t ht => ?_⟩
    have u := h m (le_of_max_le_left hm) n (le_of_max_le_left hn) t ht x hx
    have v := k m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    have w : |t-x| ≤ |b-a|+1 := by
      have : |t-x| ≤ |b-a| := abs_sub_le_of_le_of_le ht.1 ht.2 hx.1 hx.2 |>.trans (le_abs_self _)
      linarith
    have z : ε/(2*(|b-a|+1))*|t-x| ≤ ε/2 := by
      refine (mul_le_mul_of_nonneg_left w (div_pos p l).le).trans_eq ?_
      field_simp
    rw [Real.dist_eq] at v ⊢
    linarith [abs_sub_abs_le_abs_sub (S m t-S n t) (S m x-S n x)]
  refine ⟨f,hf,fun t ht => ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε p
  obtain ⟨N,h⟩ := close _ (div_pos p three_pos)
  obtain ⟨K,k⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hu _ (div_pos p three_pos))
  let n := max N K
  have d := Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hd n t ht))
    (div_pos p three_pos)
  filter_upwards [d,self_mem_nhdsWithin] with s hs m
  have u : |(f s-S n s)-(f t-S n t)| ≤ ε/3*|s-t| :=
    le_of_tendsto (((hf.tendsto_at m).sub_const _).sub ((hf.tendsto_at ht).sub_const _)).abs
      ((eventually_ge_atTop N).mono fun i hi => h i hi n (le_max_left ..) s m t ht)
  have v := (k n (le_max_right ..) t ht).le
  rw [Real.dist_eq] at v
  have w : |(s-t)*(g t-D n t)| ≤ ε/3*|s-t| := by
    rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right v (abs_nonneg _)
  simp only [smul_eq_mul,Real.norm_eq_abs] at hs ⊢
  rw [show f s-f t-(s-t)*g t = ((f s-S n s)-(f t-S n t))+
    (S n s-S n t-(s-t)*D n t)-(s-t)*(g t-D n t) by ring]
  linarith [abs_sub ((f s-S n s)-(f t-S n t)+(S n s-S n t-(s-t)*D n t)) ((s-t)*(g t-D n t)),
    abs_add_le ((f s-S n s)-(f t-S n t)) (S n s-S n t-(s-t)*D n t)]

theorem derivativeSum (hd : ∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (F k) (D k t) (Icc a b) t)
    (hu : UniformSeriesOn D g (Icc a b)) (hx : x ∈ Icc a b)
    (h₀ : OrderedSum (fun k => F k x) c) :
    ∃ f, UniformSeriesOn F f (Icc a b) ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt f (g t) (Icc a b) t ∧ OrderedSum (fun k => D k t) (g t) := by
  obtain ⟨f,h,k⟩ := derivativeLimit (S := FunctionPartialSum F)
    (fun n t ht => HasDerivWithinAt.fun_sum fun i _ => hd i t ht) hu hx h₀
  exact ⟨f,h,fun t ht => ⟨k t ht,hu.tendsto_at ht⟩⟩

theorem geometric :
    PointwiseSeriesOn (fun k x => x^k) (fun x => (1-x)⁻¹) (Ioo (-1) 1) ∧
      ¬∃ f, UniformSeriesOn (fun k x => x^k) f (Ioo (-1) 1) := by
  refine ⟨fun x hx => (hasSum_geometric_of_abs_lt_one (abs_lt.mpr hx)).tendsto_sum_nat,
    fun ⟨f,h⟩ => ?_⟩
  obtain ⟨n,k⟩ := (Metric.tendstoUniformlyOn_iff.mp (terms h) (1/2) one_half_pos).exists
  have t : ∀ᶠ x : ℝ in 𝓝[<] 1, 1/2 < x^n :=
    ((continuous_pow n).tendsto' 1 1 (one_pow n)).mono_left nhdsWithin_le_nhds
      |>.eventually (lt_mem_nhds one_half_lt_one)
  obtain ⟨x,u,v⟩ := (t.and (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 1))).exists
  have := k x v
  rw [dist_zero_left,Real.norm_eq_abs] at this
  exact (u.trans_le (le_abs_self _)).not_gt this

theorem exponential (a : ℝ) :
    UniformSeriesOn (fun k x => x^k/(k.factorial:ℝ)) exp (Icc (-a) a) := by
  refine ((majorant (M := fun k => |a|^k/(k.factorial:ℝ)) (fun k x hx => ?_)
    (Real.summable_pow_div_factorial _)).1).congr_right fun x _ => ?_
  · rw [abs_div,abs_pow,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_le.mpr hx).trans (le_abs_self a)) _) (by positivity)
  · rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

theorem logarithm (hx : x ∈ Ioo (-1:ℝ) 1) :
    (∫ t in (0:ℝ)..x, 1/(1-t)) = -log (1-x) ∧
    OrderedSum (fun k => x^(k+1)/((k:ℝ)+1)) (-log (1-x)) := by
  refine ⟨?_,(hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr hx)).tendsto_sum_nat⟩
  rw [intervalIntegral.integral_comp_sub_left (fun t => 1/t) 1,
    integral_one_div_of_pos (by linarith [hx.2]) (by norm_num)]
  simp

theorem logarithmAtOne :
    Tendsto (fun t : ℝ => log (1+t)) (𝓝[<] 1) (𝓝 (log 2)) ∧
    OrderedSum (fun n => (-1:ℝ)^n/((n:ℝ)+1)) (log 2) := by
  refine ⟨?_,logTwo⟩
  have h : ContinuousAt (fun t : ℝ => log (1+t)) 1 :=
    (continuousAt_const.add continuousAt_id).log (by norm_num)
  simpa [show (1:ℝ)+1 = 2 by norm_num] using h.tendsto.mono_left nhdsWithin_le_nhds

theorem sineProduct (θ : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, sin (((k:ℝ)+1)*θ))*(2*sin (θ/2)) =
      cos (θ/2)-cos ((2*(n:ℝ)+1)*θ/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul,ih,cos_sub_cos]
    have e := cos_sub_cos ((2*(n:ℝ)+1)*θ/2) ((2*((n+1:ℕ):ℝ)+1)*θ/2)
    rw [show ((2*(n:ℝ)+1)*θ/2+(2*((n+1:ℕ):ℝ)+1)*θ/2)/2 = ((n:ℝ)+1)*θ by push_cast; ring,
      show ((2*(n:ℝ)+1)*θ/2-(2*((n+1:ℕ):ℝ)+1)*θ/2)/2 = -(θ/2) by push_cast; ring,sin_neg] at e
    rw [← cos_sub_cos]
    linarith

theorem sineSum (θ : ℝ) (n : ℕ) (h : sin (θ/2) ≠ 0) :
    (∑ k ∈ Finset.range n, sin (((k:ℝ)+1)*θ)) =
      (cos (θ/2)-cos ((2*(n:ℝ)+1)*θ/2))/(2*sin (θ/2)) := by
  rw [← sineProduct,mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero h)]

theorem sineBound (θ : ℝ) : ∃ M, ∀ n, |∑ k ∈ Finset.range n, sin (index k*θ)| ≤ M := by
  by_cases h : sin (θ/2) = 0
  · refine ⟨0,fun n => ?_⟩
    obtain ⟨m,hm⟩ := sin_eq_zero_iff.mp h
    rw [Finset.sum_eq_zero fun k _ => ?_,abs_zero]
    rw [show index k*θ = ((2*((k:ℤ)+1)*m:ℤ):ℝ)*π by push_cast; rw [mul_assoc,hm]; ring]
    exact sin_int_mul_pi _
  · refine ⟨2/|2*sin (θ/2)|,fun n => ?_⟩
    rw [sineSum θ n h,abs_div]
    gcongr
    linarith [abs_sub (cos (θ/2)) (cos ((2*(n:ℝ)+1)*θ/2)),abs_cos_le_one (θ/2),
      abs_cos_le_one ((2*(n:ℝ)+1)*θ/2)]

theorem indexPowers {p : ℝ} (hp : 0 < p) :
    Antitone (fun k => 1/index k^p) ∧ Tendsto (fun k => 1/index k^p) atTop (𝓝 0) := by
  refine ⟨fun i j h => one_div_le_one_div_of_le (rpow_pos_of_pos (indexPos i) p)
    (rpow_le_rpow (indexPos i).le (by simpa [index] using h) hp.le),?_⟩
  simpa [Function.comp_def,Pi.inv_def] using ((tendsto_rpow_atTop hp).comp indexTop).inv_tendsto_atTop

theorem sinePowers {p : ℝ} (hp : 0 < p) : ∃ f, PointwiseSeriesOn (SinePowerTerm p) f univ := by
  have h (θ : ℝ) : Conv (fun k => SinePowerTerm p k θ) := by
    obtain ⟨M,m⟩ := sineBound θ
    simpa only [mul_one_div] using dirichlet (indexPowers hp).1 (indexPowers hp).2 m
  choose f hf using h
  exact ⟨f,fun x _ => hf x⟩

theorem sineNonabsolute {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (θ : ℝ) :
    NonabsolutelyConvergent (fun k => SinePowerTerm p k θ) ↔ sin θ ≠ 0 := by
  constructor
  · rintro ⟨_,h⟩ z
    obtain ⟨m,hm⟩ := sin_eq_zero_iff.mp z
    refine h ⟨0,tendsto_const_nhds.congr fun n => (Finset.sum_eq_zero fun k _ => ?_).symm⟩
    change |sin (index k*θ)/index k^p| = 0
    rw [show index k*θ = ((((k:ℤ)+1)*m:ℤ):ℝ)*π by push_cast; rw [← hm]; ring,
      sin_int_mul_pi,zero_div,abs_zero]
  · intro z
    obtain ⟨f,h⟩ := sinePowers hp
    refine ⟨⟨_,h θ trivial⟩,fun k => ?_⟩
    have s := (absolute.mp k).abs
    have t : Summable fun k => |sin θ| * (1/index (k+1)^p) := by
      refine .of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (((summable_nat_add_iff 1).mpr s).add s)
      have i := rpow_pos_of_pos (indexPos k) p
      have j := rpow_pos_of_pos (indexPos (k+1)) p
      have e : |sin θ| ≤ |sin (index (k+1)*θ)|+|sin (index k*θ)| := by
        rw [show sin θ = sin (index (k+1)*θ-index k*θ) by congr 1; push_cast [index]; ring,sin_sub]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
        · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
        · exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
      rw [abs_div,abs_div,abs_of_pos i,abs_of_pos j]
      calc _ ≤ (|sin (index (k+1)*θ)|+|sin (index k*θ)|)*(1/index (k+1)^p) := by gcongr
        _ ≤ _ := by
          rw [add_mul,mul_one_div,div_eq_mul_one_div |sin (index k*θ)|]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((indexPowers hp).1 k.le_succ)
            (abs_nonneg _))
    refine hp'.not_gt ((powers p).mp ((nonneg fun n => by positivity).mpr
      ((summable_nat_add_iff 1).mp ((summable_mul_left_iff (abs_ne_zero.mpr z)).mp t))))

end Trench.IntroductionToRealAnalysis.Chapter04.FunctionSums
