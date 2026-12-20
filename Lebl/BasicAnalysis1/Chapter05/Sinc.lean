import Lebl.BasicAnalysis1.Chapter05.IntegralTest
import Lebl.BasicAnalysis1.Chapter05.Oscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Filter Real Set
open scoped Topology
variable {a b : ℝ}

abbrev p220_l03 := Real.sinc
abbrev FilledSineQuotient := p220_l03
theorem p220_l22 : Continuous sinc ∧ (∀ x, sinc (-x) = sinc x) ∧ sinc 0 = 1 :=
  ⟨continuous_sinc,sinc_neg,sinc_zero⟩
abbrev SincAtTheOrigin := p220_l22

theorem sincRay : Ray sinc 0 := fun _ e => lemma_5_2_7 e continuous_sinc.continuousOn

theorem dirichletTail {F f : ℝ → ℝ} (h : Continuous f) (d : ∀ x, HasDerivAt F (f x) x)
    (w : ∀ x, |F x| ≤ 1) (l : 0 < a) (e : a ≤ b) :
    |area (fun x => f x/x) a b| ≤ 2/a := by
  have i : COne F f a b := ⟨fun x _ => (d x).hasDerivWithinAt,h.continuousOn⟩
  have j : COne (fun x => x⁻¹) (fun x => -(x^2)⁻¹) a b :=
    ⟨fun _ hx => (hasDerivAt_inv (l.trans_le hx.1).ne').hasDerivWithinAt,
      ((continuousOn_id.pow 2).inv₀ fun _ hx => pow_ne_zero _ (l.trans_le hx.1).ne').neg⟩
  have v := exercise_5_3_5 e i j
  have t := lemma_5_2_7 e (i.cont.mul j.2)
  have mc : ContinuousOn (fun x => (x^2)⁻¹) (Icc a b) :=
    (continuousOn_id.pow 2).inv₀ fun _ hx => pow_ne_zero _ (l.trans_le hx.1).ne'
  have m := lemma_5_2_7 e mc
  have p := p216_l116 t m (by
    intro x hx
    rw [Pi.mul_apply,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (x^2)⁻¹)]
    exact mul_le_of_le_one_left (by positivity) (w _))
  have u := primitive e mc (F := fun x => -x⁻¹)
    (fun x hx => by simpa using! (hasDerivAt_inv (l.trans_le hx.1).ne').neg)
  rw [u] at p
  have k {x : ℝ} (z : 0 < x) : |F x*x⁻¹| ≤ x⁻¹ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr z)]
    exact mul_le_of_le_one_left (by positivity) (w _)
  simp only [div_eq_mul_inv,abs_le,Pi.mul_def] at *
  constructor <;> linarith [(k l).1,(k l).2,(k (l.trans_le e)).1,(k (l.trans_le e)).2,p.1,p.2]

theorem p222_l03 (k : ℕ) (i : 0 < k) (x : ℝ)
    (l : 2*k*π ≤ x) (r : x ≤ 2*(k+1:ℝ)*π) : |area sinc (2*k*π) x| ≤ 1/(k:ℝ) := by
  have p : 0 < 2*(k:ℝ)*π := by positivity
  have t := p185_l74 (lemma_5_2_7 l continuous_sinc.continuousOn) (M := 1/(2*k*π))
    fun y hy => by
      have u := p.trans_le hy.1
      rw [sinc_of_ne_zero u.ne',abs_div,abs_of_pos u]
      exact (div_le_div_of_nonneg_right (abs_sin_le_one _) u.le).trans
        (one_div_le_one_div_of_le p hy.1)
  refine t.trans ?_
  calc
    _ ≤ 1/(2*k*π) * (2*π) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp
abbrev LastPartialPeriodEstimate := p222_l03

theorem p222_l49 : ∃ L, HasTail sinc (2*π) L := by
  have p : 0 < 2*π := by positivity
  apply (tailCauchy (sincRay.sub p.le)).mpr
  intro ε i
  refine ⟨2/ε+1,fun x y hx e => ?_⟩
  have l : 2/ε < x := by linarith
  have j : 0 < x := lt_trans (by positivity) l
  have t := dirichletTail continuous_sin (F := fun t => -cos t)
    (fun x => by simpa using! (hasDerivAt_cos x).neg)
    (fun _ => by rw [abs_neg]; exact abs_cos_le_one _) j e.le
  have c := p188_l43 (lemma_5_2_7 e.le continuous_sinc.continuousOn)
    (g := fun t => sin t/t) fun _ ht => sinc_of_ne_zero (j.trans_le ht.1).ne'
  rw [c.2] at t
  exact t.trans_lt ((div_lt_iff₀ j).mpr (by linarith [(div_lt_iff₀ i).mp l]))
abbrev SincTailConverges := p222_l49

def oddFreq (n : ℕ) := 2*n+1
def sineRatio (n : ℕ) (t : ℝ) := sin (oddFreq n*t)/sin t

theorem oddRatioIntegral (n : ℕ) : Has (sineRatio n) 0 (π/2) (π/2) := by
  have p : 0 < π/2 := by positivity
  induction n with
  | zero =>
    simpa using flat (f := sineRatio 0) p.le 1 fun t ht => by
      have v := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
      simp [sineRatio,oddFreq,v.ne']
  | succ n ih =>
    let k : ℝ := 2*((n:ℝ)+1)
    have kp : 0 < k := by unfold k; positivity
    have z : Has (fun t => 2*cos (k*t)) 0 (π/2) 0 := by
      refine ⟨lemma_5_2_7 p.le (by fun_prop),?_⟩
      rw [everywhere (F := fun t => 2*sin (k*t)/k) (by fun_prop) ?_]
      · rw [show k*(π/2) = ((n+1:ℕ):ℝ)*π by unfold k; push_cast; ring,sin_nat_mul_pi]
        simp
      intro t
      convert! ((((hasDerivAt_id' t).const_mul k).sin).const_mul 2).div_const k using 1
      field_simp
    have s := exercise_5_2_2 ih.1 z.1
    have j := exercise_5_2_3 s.1 (g := sineRatio (n+1)) fun t ht => by
      have v := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
      unfold sineRatio
      rw [show (oddFreq (n+1):ℝ)*t = k*t+t by unfold oddFreq k; push_cast; ring,
        show (oddFreq n:ℝ)*t = k*t-t by unfold oddFreq k; push_cast; ring,sin_add,sin_sub]
      field_simp; ring
    exact ⟨j.1,by rw [j.2,s.2,ih.2,z.2,add_zero]⟩

theorem oddCutoffs :
    Tendsto (fun n => area sinc 0 ((oddFreq n:ℝ)*(π/2))) atTop (𝓝 (π/2)) := by
  have p : 0 < π/2 := by positivity
  let r := fun t => dslope sinc 0 t / sinc t
  have d : DifferentiableAt ℝ sinc 0 := by
    obtain ⟨s,hs⟩ := (analyticAt_sin : AnalyticAt ℝ sin 0)
    rw [sinc_eq_dslope]
    exact (show AnalyticAt ℝ (dslope sin 0) 0 from
      ⟨s.fslope,hs.has_fpower_series_dslope_fslope⟩).differentiableAt
  have i : ContinuousOn r (Icc 0 (π/2)) := by
    refine ContinuousOn.div ?_ continuous_sinc.continuousOn ?_
    · intro x hx
      by_cases e : x = 0
      · subst x; exact (continuousAt_dslope_same.mpr d).continuousWithinAt
      exact (continuousAt_dslope_of_ne e).mpr (continuous_sinc.continuousAt) |>.continuousWithinAt
    intro x hx
    rcases hx.1.eq_or_lt with rfl|e
    · simp
    rw [sinc_of_ne_zero e.ne']
    exact (div_pos (sin_pos_of_pos_of_lt_pi e (by linarith [hx.2])) e).ne'
  have top : Tendsto oddFreq atTop atTop := tendsto_atTop_mono
    (fun n => by unfold oddFreq; simp; omega) tendsto_id
  have u := ((exercise_5_2_18 p.le i).comp top).const_add (π/2)
  rw [add_zero] at u
  apply u.congr'
  filter_upwards with n
  let k := (oddFreq n:ℝ)
  have j : 0 < k := by unfold k oddFreq; positivity
  have g : COne (fun t => k*t) (fun _ => k) 0 (π/2) :=
    ⟨fun x _ => by simpa using ((hasDerivAt_id' x).const_mul k).hasDerivWithinAt,continuousOn_const⟩
  have b := theorem_5_3_5 p.le g (continuous_sinc.continuousOn (s := Icc 0 (k*(π/2))))
    (fun t ht => ⟨mul_nonneg j.le ht.1,mul_le_mul_of_nonneg_left ht.2 j.le⟩)
  have a := oddRatioIntegral n
  have m := exercise_5_2_2 a.1 (lemma_5_2_7 p.le (i.mul
    (show Continuous (fun t => sin (k*t)) by fun_prop).continuousOn))
  have w := exercise_5_2_3 m.1 (g := fun t => sinc (k*t)*k) fun t ht => by
    have v := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    change sin (k*t)/sin t + dslope sinc 0 t/sinc t*sin (k*t) = sinc (k*t)*k
    rw [dslope_of_ne _ ht.1.ne',slope_def_field,sinc_zero,sinc_of_ne_zero ht.1.ne',
      sinc_of_ne_zero (mul_pos j ht.1).ne',sub_zero]
    field_simp [ht.1.ne',v.ne',j.ne']; ring
  have z := b.2.symm.trans (w.2.trans m.2)
  rw [a.2,mul_zero] at z
  exact z.symm

theorem example_5_5_12 : Whole sinc π := by
  obtain ⟨L,t⟩ := p222_l49
  have h := sincRay.extend (by positivity : 0 ≤ 2*π) t
  have u : Tendsto (fun n => (oddFreq n:ℝ)*(π/2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (show ∀ n, n ≤ oddFreq n from fun n => by unfold oddFreq; omega) tendsto_id)).atTop_mul_const
        (by positivity)
  have k : HasTail sinc 0 (π/2) := by
    rw [← tendsto_nhds_unique (h.2.comp u) oddCutoffs]
    exact h
  have j : LocalOn sinc univ := fun _ _ _ _ e => lemma_5_2_7 e continuous_sinc.continuousOn
  refine (wholeSplit j 0).mpr ⟨π/2,π/2,⟨fun x => j x trivial 0 trivial,?_⟩,k,by ring⟩
  apply (k.2.comp tendsto_neg_atBot_atTop).congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  have i := j x trivial 0 trivial hx
  have v := p188_l43 i (g := fun t => sinc (-t)) (fun _ _ => (sinc_neg _).symm)
  have r := reflection (j _ trivial _ trivial (neg_le_neg hx)) v.1
  rw [neg_zero,v.2] at r
  exact r.symm
abbrev DirichletIntegral := example_5_5_12

theorem p224_l70 {f : ℝ → ℝ} (d : Tendsto (area f 0) atTop atTop) : ¬ ∃ L, Whole f L := by
  rintro ⟨L,h⟩
  obtain ⟨_,r,_,j,_⟩ := (wholeSplit h.1 0).mp h
  exact not_tendsto_nhds_of_tendsto_atTop d r j.2
abbrev InfinitePositiveTailPrecludesWhole := @p224_l70

theorem exercise_5_5_4 :
    Tendsto (area (fun x => |sinc x|) 0) atTop atTop ∧
      ¬ ∃ L, Whole (fun x => |sinc x|) L := by
  let g := fun x => |sinc x|
  have h : LocalOn g univ := fun _ _ _ _ e => lemma_5_2_7 e continuous_sinc.abs.continuousOn
  have t : Tendsto (area g 0) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [eventually_ge_atTop (1:ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (2*M+2))] with b e w
    have k : RI (fun x => 1/x) 1 b :=
      lemma_5_2_7 e (continuousOn_const.div continuousOn_id fun _ i => (zero_lt_one.trans_le i.1).ne')
    have j : RI (fun x => cos (2*x)/x) 1 b :=
      lemma_5_2_7 e ((show Continuous (fun x => cos (2*x)) by fun_prop).continuousOn.div
        continuousOn_id fun _ i => (zero_lt_one.trans_le i.1).ne')
    have u := dirichletTail (f := fun x => cos (2*x)) (F := fun x => sin (2*x)/2)
      (by fun_prop) (fun x => by
        convert! (((hasDerivAt_id' x).const_mul 2).sin).div_const 2 using 1; ring)
      (fun x => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [abs_sin_le_one (2*x)])
      zero_lt_one e
    have r := (h 1 trivial b trivial e).scale 2
    have q := (k.sub j).1.mono r.1 fun x hx => by
      have p := zero_lt_one.trans_le hx.1
      unfold g
      rw [cos_two_mul_eq_one_sub,sinc_of_ne_zero p.ne',abs_div,abs_of_pos p,← mul_div_assoc,
        ← sub_div]
      apply div_le_div_of_nonneg_right _ p.le
      nlinarith [sq_abs (sin x),mul_le_mul_of_nonneg_left (abs_sin_le_one x) (abs_nonneg (sin x))]
    rw [(k.sub j).2,r.2,p207_l44 zero_lt_one (zero_lt_one.trans_le e),log_one] at q
    rw [h.add 0 1 b]
    linarith [(abs_le.mp u).2,(h 0 trivial 1 trivial zero_le_one).nonneg (fun _ _ => abs_nonneg _)]
  exact ⟨t,p224_l70 t⟩
abbrev AbsoluteSincDiverges := exercise_5_5_4

theorem p220_l42 (g : ℝ → ℝ) (w : ∀ t ≥ 0, |sinc t| ≤ g t) :
    ¬ ∃ L, HasTail g 0 L := by
  have r : Ray (fun t => |sinc t|) 0 :=
    fun _ e => lemma_5_2_7 e continuous_sinc.abs.continuousOn
  apply proposition_5_5_5_ii r (fun t ht => by rw [abs_abs]; exact w t ht)
  rintro ⟨L,i⟩
  exact not_tendsto_nhds_of_tendsto_atTop exercise_5_5_4.1 L i.2
abbrev NoIntegrableAbsoluteMajorantForSinc := p220_l42

end Lebl.BasicAnalysis1.Chapter05
