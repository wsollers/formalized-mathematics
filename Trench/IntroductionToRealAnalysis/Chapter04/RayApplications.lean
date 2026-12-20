import Trench.IntroductionToRealAnalysis.Chapter04.Transitions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real MeasureTheory Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter05
open scoped Topology Interval

lemma displacedPower (p c : ℝ) (k : ℕ) :
    seriesConv (fun n => (n:ℝ)^k/(n^(k+1)+c)^p) ↔ 1 < p := by
  let s := ((k:ℝ)+1)*p-k
  let v := fun n : ℕ => 1/(n:ℝ)^s
  let u := fun n : ℕ => (n:ℝ)^k/(n^(k+1)+c)^p
  have t : Lim (fun n => 1+c/(n:ℝ)^(k+1)) 1 := by
    have h := ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using (tendsto_const_nhds (x := c) |>.div_atTop h).const_add 1
  have h := t.eventually (lt_mem_nhds zero_lt_one)
  have a : ∀ᶠ n in atTop, 0 ≤ u n ∧ 0 < v n := by
    filter_upwards [h,eventually_gt_atTop 0] with n hn e
    have z : 0 < (n:ℝ)^(k+1)+c := by
      rw [show (n:ℝ)^(k+1)+c = (1+c/n^(k+1))*n^(k+1) by field_simp <;> ring]
      exact mul_pos hn (by positivity)
    unfold u v; constructor <;> positivity
  have d : Lim (u/v) 1 := by
    have w := t.rpow_const (p := -p) (.inl one_ne_zero)
    rw [one_rpow] at w
    refine w.congr' ?_
    filter_upwards [h,eventually_gt_atTop 0] with n hn e
    change 0 < 1+c/(n:ℝ)^(k+1) at hn
    unfold u v s
    rw [Pi.div_apply,show (n:ℝ)^(k+1)+c = (1+c/n^(k+1))*n^(k+1) by field_simp <;> ring,
      mul_rpow hn.le (by positivity),rpow_sub (by positivity),rpow_natCast,
      ← rpow_natCast_mul (by positivity),Nat.cast_succ,rpow_neg hn.le]
    field_simp
  have w : 1 < s ↔ 1 < p := by
    rw [show s = 1+((k:ℝ)+1)*(p-1) by unfold s; ring,lt_add_iff_pos_right,
      mul_pos_iff_of_pos_left (by positivity),sub_pos]
  exact (corollary_4_3_12 a one_pos d).trans ((integralPowerCriterion s).trans w)

-- @239:82-87 ShiftedQuadraticByPowerIntegral
theorem exercise_4_3_10_a (p : ℝ) :
    seriesConv (fun n => (n:ℝ)/(n^2-1)^p) ↔ 1 < p := by
  simpa [sub_eq_add_neg] using displacedPower p (-1) 1
-- @239:88-91 ShiftedCubicByPowerIntegral
theorem exercise_4_3_10_b (p : ℝ) :
    seriesConv (fun n => (n:ℝ)^2/(n^3+4)^p) ↔ 1 < p :=
  displacedPower p 4 2

lemma exponentialIntegral (p : ℝ) :
    seriesConv (fun n => exp ((1-p)*n)) ↔ 1 < p := by
  constructor
  · intro s
    by_contra! h
    have e : 1 ≤ (0:ℝ) := ge_of_tendsto (proposition_2_5_9 s)
      (Eventually.of_forall fun n => one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr h)
        (Nat.cast_nonneg _)))
    norm_num at e
  intro t
  let f := fun x : ℝ => exp ((1-p)*x)
  have a : AntitoneOn f (Ici 0) := fun _ _ _ _ e =>
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left e (by linarith))
  have e : HasTail f 0 (0/(1-p)-f 0/(1-p)) := by
    refine ⟨decRay a,?_⟩
    have h : Tendsto f atTop (𝓝 0) := by
      have w := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr t))
      exact w.congr (fun x => by simp only [Function.comp_apply,id_eq,f]; congr 1; ring)
    refine ((h.div_const _).sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with b hb
    symm
    apply primitive hb (by unfold f; fun_prop) (F := fun x => f x/(1-p))
    intro x hx
    convert! (((hasDerivAt_id' x).const_mul (1-p)).exp.div_const (1-p)) using 1
    unfold f; field_simp [sub_ne_zero.mpr t.ne]
  obtain ⟨y,hy⟩ := (theorem_4_3_10 (f := f) 0 (by simpa using a)
      (fun _ _ => (exp_pos _).le)).1.mpr ⟨_,by simpa using e⟩
  refine ⟨y,?_⟩
  unfold OrderedSum definition_2_5_1 Lim
  unfold SampleSum at hy
  convert! hy using 1
  funext n; simp [prefixSum,samples,f]

-- @239:92-95 HyperbolicRatioByExponentialIntegral
theorem exercise_4_3_10_c (p : ℝ) :
    seriesConv (fun n => sinh n/(cosh n)^p) ↔ 1 < p := by
  rw [← exponentialIntegral]
  have t := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : Lim (fun n => exp (-(n:ℝ))/exp n) 0 := by
    simpa [Function.comp_def,exp_neg,div_eq_mul_inv] using t.mul t
  have l : Lim (fun n => sinh n/exp (n:ℝ)) (1/2) := by
    convert! ((h.const_sub 1).div_const 2) using 1
    · ext n; rw [sinh_eq]; field_simp <;> ring
    · ring
  have m : Lim (fun n => cosh n/exp (n:ℝ)) (1/2) := by
    convert! ((h.const_add 1).div_const 2) using 1
    · ext n; rw [cosh_eq]; field_simp <;> ring
    · ring
  apply corollary_4_3_12 _ (by positivity : 0 < (1/2:ℝ)/(1/2:ℝ)^p)
  · apply (l.div (m.rpow_const (p := p) (.inl (by norm_num))) (by positivity)).congr
    intro n
    simp only [Pi.div_apply]
    rw [div_rpow (cosh_pos _).le (exp_pos _).le,
      show (1-p)*(n:ℝ) = n-n*p by ring,exp_sub,exp_mul]
    field_simp
  filter_upwards with n
  exact ⟨div_nonneg (sinh_nonneg_iff.mpr (Nat.cast_nonneg _)) (rpow_pos_of_pos (cosh_pos _) _).le,
    exp_pos _⟩

-- @240:9-13 LogDerivativeSeriesAndFiniteLimit
theorem exercise_4_3_12 {g d e : ℝ → ℝ} {R : ℝ}
    (h : ∀ x ≥ R, HasDerivAt g (d x) x ∧ HasDerivAt d (e x) x ∧
      0 < g x ∧ 0 < d x ∧ 0 < d x^2-g x*e x) :
    seriesConv (fun n => d n/g n) ↔ ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
  obtain ⟨m,z⟩ := exists_nat_gt R
  let f := fun x => d x/g x
  have k (x : ℝ) (q : (m:ℝ) ≤ x) := h x (z.le.trans q)
  have a (x : ℝ) (q : (m:ℝ) ≤ x) :
      HasDerivAt f ((e x*g x-d x*d x)/g x^2) x :=
    (k x q).2.1.div (k x q).1 (k x q).2.2.1.ne'
  have w (x : ℝ) (q : (m:ℝ) ≤ x) : 0 ≤ f x :=
    (div_pos (k x q).2.2.2.1 (k x q).2.2.1).le
  have b : ContinuousOn f (Ici m) := fun x hx => (a x hx).continuousAt.continuousWithinAt
  have c : StrictAntiOn f (Ici m) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) b
    intro x hx
    have q : (m:ℝ) ≤ x := interior_subset hx
    rw [(a x q).deriv]
    exact div_neg_of_neg_of_pos (by nlinarith [(k x q).2.2.2.2])
      (sq_pos_of_pos (k x q).2.2.1)
  have j : seriesConv (fun n => d n/g n) ↔ ∃ L, HasTail f m L := by
    rw [proposition_2_5_6 m]
    refine Iff.trans ?_ (theorem_4_3_10 (f := f) m (by simpa using c.antitoneOn) (by simpa using w)).1
    unfold seriesConv OrderedSum definition_2_5_1 Lim SampleSum
    have E : prefixSum (Tail (fun n => d n/g n) m) = samples f m := by
      funext n; simp [prefixSum,samples,f,Tail,definition_2_1_14,add_comm]
    rw [E]; simp
  rw [j]
  have r (x : ℝ) (q : (m:ℝ) ≤ x) : area f m x = log (g x)-log (g m) :=
    primitive q (b.mono Icc_subset_Ici_self) (F := fun y => log (g y))
      (fun y hy => (k y hy.1).1.log (k y hy.1).2.2.1.ne')
  constructor
  · rintro ⟨L,_,l⟩
    refine ⟨exp (L+log (g m)),(Real.continuous_exp.continuousAt.tendsto.comp (l.add_const (log (g m)))).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (m:ℝ)] with x hx
    rw [Function.comp_apply,r x hx,sub_add_cancel,exp_log (k x hx).2.2.1]
  rintro ⟨L,l⟩
  have u : MonotoneOn g (Ici m) := by
    apply (strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx =>
      (k x hx).1.continuousAt.continuousWithinAt) ?_).monotoneOn
    intro x hx
    have t := k x (interior_subset hx)
    rw [t.1.deriv]; exact t.2.2.2.1
  have p : 0 < L := (k m le_rfl).2.2.1.trans_le (ge_of_tendsto l
    ((eventually_ge_atTop (m:ℝ)).mono fun x hx => u (mem_Ici.mpr le_rfl) hx hx))
  exact ⟨_,decRay c.antitoneOn,((l.log p.ne').sub_const (log (g m))).congr'
    ((eventually_ge_atTop (m:ℝ)).mono fun x hx => (r x hx).symm)⟩

def integralRemainder (p x : ℝ) := 1/((p-1)*x^(p-1))

lemma translatedPowerError {p S : ℝ} (h : 1 < p) (t : OrderedSum (pTerm p) S) (N : ℕ) :
    S-prefixSum (pTerm p) N-integralRemainder p (idx N) ∈ Ioo 0 (pTerm p N) := by
  let f := fun x : ℝ => 1/(x+N)^p
  have pos (x : ℝ) (hx : 1 ≤ x) : 0 < x+N := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have d : StrictAntiOn f (Ici 1) := fun x hx y hy e =>
    one_div_lt_one_div_of_lt (rpow_pos_of_pos (pos _ hx) _)
      (rpow_lt_rpow (pos _ hx).le (add_lt_add_left e _) (by linarith))
  obtain ⟨_,_,c,hc,l⟩ := exercise_4_3_14_a f d (fun x hx => one_div_pos.mpr (rpow_pos_of_pos (pos x hx) _))
  have w : Lim (fun n => ∑ i ∈ Finset.range (n+1), f (1+i)) (S-prefixSum (pTerm p) N) := by
    have k := remainderOrdered t N
    simpa [Function.comp_def,prefixSum,Tail,definition_2_1_14,pTerm,idx,f,add_assoc,
      add_left_comm,add_comm] using k.comp (tendsto_add_atTop_nat 1)
  have j : Tendsto (fun n : ℕ => 1+(n:ℝ)+N) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith [Nat.cast_nonneg (α := ℝ) N]) tendsto_natCast_atTop_atTop
  have u : Lim (fun n => ∫ x in (1:ℝ)..1+(n:ℝ), f x) (integralRemainder p (idx N)) := by
    have a := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp j).neg.div_const (p-1)
    rw [neg_zero,zero_div] at a
    have b := a.add_const (integralRemainder p (idx N))
    rw [zero_add] at b
    refine b.congr' (Eventually.of_forall fun n => ?_)
    have y := pos 1 le_rfl
    have q : (1:ℝ)+N ≤ 1+n+N := by linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold f
    dsimp only
    erw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => 1/x^p),
      intervalIntegral.integral_congr (g := fun x => x^(-p)) (by
        rw [uIcc_of_le q]
        exact fun x hx => by dsimp only; rw [rpow_neg (y.le.trans hx.1),one_div]),
      integral_rpow (.inr ⟨by linarith,by rw [uIcc_of_le q]; exact fun k => y.not_ge k.1⟩),
      show -p+1 = -(p-1) by ring,rpow_neg y.le,integralRemainder,idx,add_comm (N:ℝ) 1]
    simp only [Function.comp_apply]; field_simp [sub_pos.mpr h]; ring
  have e := tendsto_nhds_unique (w.sub u) l
  rw [e]; simpa [f,pTerm,idx,add_comm] using hc

-- @240:14-32 StrictPowerTailBounds
theorem exercise_4_3_13 {p : ℝ} (h : 1 < p) {N : ℕ} (z : 0 < N) :
    ∃ S, OrderedSum (pTerm p) S ∧
      S-prefixSum (pTerm p) N ∈ Ioo (integralRemainder p (N+1)) (integralRemainder p N) := by
  obtain ⟨S,t⟩ := (proposition_2_5_17 p).mpr h
  refine ⟨S,t,sub_pos.mp (translatedPowerError h t N).1,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  have v := (translatedPowerError h t n).2
  rw [Nat.cast_succ,prefixSum,Finset.sum_range_succ]
  unfold idx prefixSum at v
  linarith

abbrev ShiftedQuadraticByPowerIntegral := @exercise_4_3_10_a -- 239:82-87
abbrev ShiftedCubicByPowerIntegral := @exercise_4_3_10_b -- 239:88-91
abbrev HyperbolicRatioByExponentialIntegral := @exercise_4_3_10_c -- 239:92-95
abbrev LogDerivativeSeriesAndFiniteLimit := @exercise_4_3_12 -- 240:9-13
abbrev StrictPowerTailBounds := @exercise_4_3_13 -- 240:14-32

end Trench.IntroductionToRealAnalysis.Chapter04
