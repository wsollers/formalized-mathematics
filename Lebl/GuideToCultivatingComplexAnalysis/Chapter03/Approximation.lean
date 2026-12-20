import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Metric Filter MeasureTheory Chapter02
open scoped Real
open scoped Topology ENNReal Interval Polynomial
variable {f : ℂ → ℂ} {p : ℂ} {r a b : ℝ}

def sineSequence (n : ℕ) (z : ℂ) := sin (n*z)/n

theorem p085_l49 : TendstoUniformly (fun n (x : ℝ) => sineSequence n x) 0 atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds he)] with n hn
  intro x
  simp only [sineSequence,Pi.zero_apply,dist_zero_left,norm_div,Complex.norm_natCast]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (by simpa [← ofReal_natCast,← ofReal_mul,← ofReal_sin] using
      Real.abs_sin_le_one ((n:ℝ)*x)) (by positivity)) hn
abbrev RealSineLimit := p085_l49

lemma sineSlope (x : ℝ) (n : ℕ) (v : n ≠ 0) :
    deriv (sineSequence n) x = ((Real.cos (n*x)):ℂ) := by
  have e := (((hasDerivAt_id' (x:ℂ)).const_mul (n:ℂ)).csin.div_const (n:ℂ)).deriv
  unfold sineSequence
  rw [e,ofReal_cos,ofReal_mul,ofReal_natCast]
  field_simp

theorem exercise_3_4_7_b (h : a < b) :
    ∃ x ∈ Ioo a b, ¬∃ z, Tendsto (fun n => deriv (sineSequence n) x) atTop (𝓝 z) := by
  obtain ⟨x,hx,n⟩ : ∃ x ∈ Ioo a b, Real.cos x ≠ 1 := by
    obtain ⟨x,l,u⟩ := exists_between h
    by_cases q : Real.cos x = 1
    · obtain ⟨t,j,k⟩ := exists_between (lt_min (sub_pos.mpr u) Real.two_pi_pos)
      obtain ⟨i,hi⟩ := (Real.cos_eq_one_iff x).mp q
      refine ⟨t+x,⟨by linarith,by linarith [(lt_min_iff.mp k).1]⟩,?_⟩
      rw [← hi,Real.cos_add_int_mul_two_pi]
      exact mt (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos])
        (lt_min_iff.mp k).2).mp j.ne'
    exact ⟨x,⟨l,u⟩,q⟩
  refine ⟨x,hx,?_⟩
  rintro ⟨z,e⟩
  let c := fun n : ℕ => Real.cos (n*x)
  have t : Tendsto c atTop (𝓝 z.re) := (continuous_re.continuousAt.tendsto.comp e).congr' (by
    filter_upwards [eventually_gt_atTop 0] with i hi; dsimp only [Function.comp_apply]; rw [sineSlope x i hi.ne',ofReal_re])
  have l := t.comp (tendsto_add_atTop_nat 1)
  have v := t.comp (tendsto_add_atTop_nat 2)
  have q : z.re+z.re = 2*Real.cos x*z.re := tendsto_nhds_unique (v.add t)
    ((l.const_mul (2*Real.cos x)).congr' (Eventually.of_forall fun i => by
      simp only [c,Function.comp_apply,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      rw [show ((i:ℝ)+2)*x = ((i:ℝ)+1)*x+x by ring]
      conv_rhs => rhs; rw [show (i:ℝ)*x = ((i:ℝ)+1)*x-x by ring]
      rw [Real.cos_add,Real.cos_sub]; ring))
  have w : z.re = 0 := (mul_eq_zero.mp (show z.re * (Real.cos x-1) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr n)
  have u : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ 2*i by omega) tendsto_id
  have j : z.re = 2*z.re^2-1 := tendsto_nhds_unique (t.comp u)
    ((((t.pow 2).const_mul 2).sub_const 1).congr' (Eventually.of_forall fun i => by
      simp [c,mul_assoc,Real.cos_two_mul]))
  rw [w] at j; norm_num at j
abbrev DivergentRealSlopes := @exercise_3_4_7_b

theorem exercise_3_4_7_a (h : a < b) (hr : 0 < r) :
    ¬∃ g, TendstoUniformlyOn sineSequence g atTop
      {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc (-r) r} := by
  rintro ⟨g,t⟩
  let U := {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo (-r) r}
  have o : IsOpen U := (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  obtain ⟨x,hx,j⟩ := exercise_3_4_7_b h
  have u : (x:ℂ) ∈ U := by simp [U,hx.1,hx.2,hr]
  have m : TendstoUniformlyOn sineSequence g atTop U :=
    t.mono fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  exact j ⟨deriv g x,(m.tendstoLocallyUniformlyOn.deriv (Eventually.of_forall fun n =>
    by unfold sineSequence; fun_prop) o).tendsto_at u⟩
abbrev NoUniformStripLimit := @exercise_3_4_7_a

lemma diskReal (p : ℂ) (r : ℝ) : Disk p (ENNReal.ofReal r) = ball p r := by
  ext z
  change ‖z-p‖ₑ < ENNReal.ofReal r ↔ dist z p < r
  rw [← ofReal_norm_eq_enorm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _),dist_eq_norm]

lemma diskLower (d : DifferentiableOn ℂ f (ball p r)) :
    ENNReal.ofReal r ≤ Radius (taylor f p) :=
  p072_l86 (by rwa [diskReal])

theorem exercise_3_3_4_a (d : DifferentiableOn ℂ f (ball 0 1)) (hp : p ∈ ball (0:ℂ) 1) :
    ENNReal.ofReal (1-‖p‖) ≤ Radius (taylor f p) := by
  apply diskLower (d.mono _)
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  exact mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le z p])
abbrev DiscRadiusLowerBound := @exercise_3_3_4_a

theorem exercise_3_3_1 : Radius (taylor (fun z => sin z/z) 1) = ⊤ := by
  have j : Differentiable ℂ (dslope sin 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
      differentiable_sin.differentiableOn)
  have e : (fun z : ℂ => sin z/z) =ᶠ[𝓝 1] dslope sin 0 := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    simp [dslope_of_ne _ hz,slope_def_field]
  have t : taylor (fun z => sin z/z) 1 = taylor (dslope sin 0) 1 := by
    funext n; rw [taylor,taylor,e.iteratedDeriv_eq]
  rw [t]; exact top_unique (p072_l86 j.differentiableOn)
abbrev SincRadius := exercise_3_3_1

lemma approximateDisc (d : DifferentiableOn ℂ f (ball p r)) (hr : 0 < r) :
    ∃ P : ℕ → ℂ[X], CompactLimit (fun n z => (P n).eval z) f (ball p r) := by
  let c := taylor f p
  refine ⟨fun N => ∑ n ∈ Finset.range N, Polynomial.C (c n) *
    (Polynomial.X-Polynomial.C p)^n,fun K s k => ?_⟩
  have q := diskLower d
  have u : K ⊆ Disk p (Radius c) := by
    rw [← diskReal] at s
    exact fun z hz => lt_of_lt_of_le (s hz) q
  have j := p044_l47 ((proposition_2_3_4 c p ((ENNReal.ofReal_pos.mpr hr).trans_le q)).2 K k u)
  have e : EqOn f (fun z => ∑' n, Term c p z n) K := fun z hz =>
    ((theorem_3_3_1 d).1 z (s hz)).tsum_eq.symm
  simpa [Polynomial.eval_finsetSum,Term,p041_l06] using j.congr_right e.symm

theorem exercise_3_4_9_a (d : DifferentiableOn ℂ f (ball 0 1)) :
    ∃ P : ℕ → ℂ[X], CompactLimit (fun n z => (P n).eval z) f (ball 0 1) :=
  approximateDisc d one_pos
abbrev DiscPolynomialApproximation := @exercise_3_4_9_a

theorem exercise_3_4_9_b (d : DifferentiableOn ℂ f upper) :
    ∃ P : ℕ → ℂ[X], CompactLimit (fun n z => (P n).eval z) f upper := by
  let c := fun n : ℕ => ((n:ℂ)+2)*I
  let R := fun n : ℕ => (n:ℝ)+2
  let e := fun n : ℕ => 1 / R n
  have pos (n) : 0 < R n := by unfold R; positivity
  have ep (n) : 0 < e n := one_div_pos.mpr (pos n)
  have t : Tendsto R atTop atTop := tendsto_atTop_mono
    (fun n => show (n:ℝ) ≤ R n by unfold R; linarith) tendsto_natCast_atTop_atTop
  have l : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop t
  have m (n) : ball (c n) (R n) ⊆ upper := by
    intro z hz
    rw [mem_ball,dist_eq_norm] at hz
    have u := (abs_im_le_norm (z-c n)).trans_lt hz
    simp [c,R,abs_lt] at u
    change 0 < z.im; linarith
  have Q (n : ℕ) : ∃ P : ℂ[X], ∀ z ∈ closedBall (c n) (R n-e n), dist (f z) (P.eval z) < e n := by
    obtain ⟨P,h⟩ := approximateDisc (d.mono (m n)) (pos n)
    obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp
      (h _ (closedBall_subset_ball (sub_lt_self _ (ep n))) (isCompact_closedBall _ _))
      _ (ep n)).exists
    exact ⟨P j,hj⟩
  choose P H using Q
  refine ⟨P,fun K s k => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl|u
  · simp
  obtain ⟨w,hw,j⟩ := k.exists_isMinOn u continuous_im.continuousOn
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have W : 0 < w.im := s hw
  filter_upwards [l.eventually (gt_mem_nhds hε),l.eventually (gt_mem_nhds one_pos),
    t.eventually (eventually_gt_atTop ((B^2+2)/(2*w.im)))] with n E V T
  intro z hz
  refine (H n z ?_).trans E
  have y : w.im ≤ z.im := j hz
  have Z : ‖z‖ ≤ B := hB z hz
  have L : ‖z-c n‖^2 = ‖z‖^2 - 2 * R n * z.im + (R n)^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,c,R]; ring
  have eq : R n*e n = 1 := by unfold e; field_simp [(pos n).ne']
  rw [mem_closedBall,dist_eq_norm]
  have A := (div_lt_iff₀ (by positivity : 0 < 2*w.im)).mp T
  have N : 1 < R n := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [norm_nonneg z,norm_nonneg (z-c n),mul_le_mul_of_nonneg_left y (pos n).le,
    sq_nonneg (e n)]
abbrev HalfPlanePolynomialApproximation := @exercise_3_4_9_b

def laplaceIntegrand (u : ℝ → ℝ) (z : ℂ) (t : ℝ) := (u t:ℂ)*exp (-z*t)

theorem exercise_3_4_10 {u : ℝ → ℝ} (h : ContinuousOn u (Ici 0))
    {c M T : ℝ} (m : 0 < M) (t : 0 < T)
    (g : ∀ x ≥ T, |u x| ≤ M*Real.exp (c*x)) :
    let V := {z : ℂ | c < z.re}
    let L := fun z => ∫ x in Ioi (0:ℝ), laplaceIntegrand u z x
    (∀ z ∈ V, IntegrableOn (laplaceIntegrand u z) (Ioi 0)) ∧ Holomorphic L V ∧
    ∀ K ⊆ V, IsCompact K → TendstoUniformlyOn
      (fun r z => ∫ x in (0:ℝ)..r, laplaceIntegrand u z x) L atTop K := by
  intro V L
  have o : IsOpen V := isOpen_lt continuous_const continuous_re
  have B {d : ℝ} {z : ℂ} (a : d ≤ z.re) {x : ℝ} (j : T < x) :
      ‖laplaceIntegrand u z x‖ ≤ M * Real.exp ((c-d)*x) := by
    simp [laplaceIntegrand,norm_mul,norm_exp]
    refine (mul_le_mul_of_nonneg_right (g x j.le) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_right a (t.trans j).le])) m.le
  have C (z) : ContinuousOn (laplaceIntegrand u z) (Ici 0) :=
    (continuous_ofReal.comp_continuousOn h).mul (by fun_prop)
  have J (z) (hz : z ∈ V) : IntegrableOn (laplaceIntegrand u z) (Ioi 0) := by
    have j : IntegrableOn (laplaceIntegrand u z) (Ioi T) :=
      ((integrableOn_exp_mul_Ioi (sub_neg.mpr (show c < z.re from hz)) T).const_mul M).mono'
        ((C z).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr t.le)) |>.aestronglyMeasurable
          measurableSet_Ioi) (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                                 exact B le_rfl hx)
    exact (((C z).mono Icc_subset_Ici_self).integrableOn_Icc.union j).mono_set
      (by intro x hx; rcases le_or_gt x T with v|v; exact Or.inl ⟨hx.le,v⟩; exact Or.inr v)
  have Q (K : Set ℂ) (s : K ⊆ V) (k : IsCompact K) :
      TendstoUniformlyOn (fun r z => ∫ x in (0:ℝ)..r, laplaceIntegrand u z x) L atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    rcases K.eq_empty_or_nonempty with rfl|n
    · simp
    obtain ⟨w,hw,v⟩ := k.exists_isMinOn n continuous_re.continuousOn
    have a := sub_neg.mpr (show c < w.re from s hw)
    have A : Tendsto (fun r : ℝ => M*(-Real.exp ((c-w.re)*r)/(c-w.re))) atTop (𝓝 0) := by
      simpa using (((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg a)).neg.div_const (c-w.re)).const_mul M)
    filter_upwards [eventually_ge_atTop T,A.eventually (gt_mem_nhds he)] with r hr j
    intro z hz
    rw [dist_eq_norm,← intervalIntegral.integral_Ioi_sub_Ioi (J z (s hz)) (t.le.trans hr)]
    change ‖L z - (L z - _)‖ < ε
    rw [sub_sub_cancel]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi a r).const_mul M) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact B (v hz) (hr.trans_lt hx)
    rw [integral_const_mul,integral_exp_mul_Ioi a]; exact j
  refine ⟨J,(p027_l15 o).mpr ((tendstoLocallyUniformlyOn_iff_forall_isCompact o).mpr Q
    |>.differentiableOn ?_ o),Q⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  apply (p027_l15 o).mp (lemma_3_4_1 o hr (F := laplaceIntegrand u) _ _)
  · exact ((continuous_ofReal.comp_continuousOn h).comp continuousOn_snd
      (fun _ hq => hq.2.1)).mul (by fun_prop)
  exact fun x _ => by unfold slice laplaceIntegrand; fun_prop
abbrev LaplaceCompactConvergence := @exercise_3_4_10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
