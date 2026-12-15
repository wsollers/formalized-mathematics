import Zorich.MathematicalAnalysis1.Chapter06.Elliptic
import Zorich.MathematicalAnalysis1.Chapter06.Singularities
import Zorich.MathematicalAnalysis1.Chapter06.MotionProblems
import Mathlib.Analysis.Calculus.Deriv.Inverse

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b g R θ : ℝ} {x y v w : ℝ → ℝ}

def flightRate (v w y : ℝ → ℝ) (a g t : ℝ) :=
  √((v t^2+w t^2)/(2*g*(y a-y t)))

-- 409:19-50 claim PendulumPeriod | Two independent turning points. First normalize sin(ψ/2) by the modulus, then apply the sine substitution from Exercise 6.5.3.
theorem p409_l19 (r : 0 < R) (u : 0 < g) (q : 0 < θ) (p : θ < π) :
    let k := sin (θ/2)
    p424_l23 (fun x => 1/√(swing θ x)) (.finite (-θ)) (.finite θ) 0 (4*ellipticK k) ∧
      2*(1/2*√(R/g)*(4*ellipticK k)) = 4*√(R/g)*ellipticK k := by
  intro k
  have K : 0 < k := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have J : k < 1 := by
    rw [← sin_pi_div_two]
    exact strictMonoOn_sin ⟨by linarith [pi_pos],by linarith⟩ ⟨by linarith [pi_pos],le_rfl⟩
      (by linarith)
  let F := fun x => 1/√(swing θ x)
  let V := fun x : ℝ => sin (x/2)/k
  have L : Local F 0 (.finite θ) := (Classical.choose_spec (p422_l45_corrected q p).2).1
  have B := (exercise_6_5_3_a K.le J pi_div_two_pos.le le_rfl).2 rfl
  have M : StrictMonoOn V (Icc 0 θ) := by
    intro x hx y hy l
    exact div_lt_div_of_pos_right (strictMonoOn_sin
      ⟨by linarith [pi_pos,hx.1],by linarith [hx.2]⟩
      ⟨by linarith [pi_pos,hy.1],by linarith [hy.2]⟩ (by linarith)) K
  have e : V 0 = 0 := by simp [V]
  have z : V θ = 1 := div_self K.ne'
  have T : Tendsto V (𝓝[<] θ) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [← z]; exact (show Continuous V by unfold V; fun_prop).continuousWithinAt
    filter_upwards [later L.1] with t ht
    exact (M ⟨ht.1.le,le_of_lt ht.2⟩ (right_mem_Icc.mpr q.le) ht.2).trans_eq z
  have E (t : ℝ) (ht : t ∈ Ioo 0 θ) :
      (∫ x in (0:ℝ)..t, F x) = 2*p380_l77 (ellipticDensity k) 0 (V t) := by
    have H : V t < 1 := (M (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr q.le) ht.2).trans_eq z
    let d := fun x => (cos (x/2)/2)/k
    have D (x : ℝ) : HasDerivAt V (d x) x := by
      convert! ((hasDerivAt_id' x).div_const 2).sin.div_const k using 1
      unfold d; ring
    have P : MapsTo V (uIcc 0 t) (Icc 0 (V t)) := by
      rw [uIcc_of_le ht.1.le]
      intro x hx
      have U : x ∈ Icc 0 θ := ⟨hx.1,hx.2.trans ht.2.le⟩
      exact ⟨e ▸ M.monotoneOn (left_mem_Icc.mpr q.le) U hx.1,
        M.monotoneOn U (Ioo_subset_Icc_self ht) hx.2⟩
    have C : ContinuousOn (ellipticDensity k) (Icc 0 (V t)) :=
      continuousOn_const.div (by fun_prop) fun y hy => (sqrt_pos.mpr
        (ellipse_positive (by nlinarith : k^2 < 1) y ⟨hy.1,hy.2.trans_lt H⟩)).ne'
    unfold p380_l77
    rw [(proposition_6_3_3 (fun t _ => (D t).hasDerivWithinAt)
      (by unfold d; fun_prop) P e rfl C).2,← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x hx
    have A := P hx
    rw [uIcc_of_le ht.1.le] at hx
    have N : 0 < cos (x/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,hx.1],by linarith [hx.2,ht.2]⟩
    have U : 0 < swing θ x := by
      have l := (div_lt_iff₀ K).mp (show sin (x/2)/k < 1 from A.2.trans_lt H)
      have n := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ x/2 by linarith [hx.1])
        (by linarith [hx.2,ht.2,pi_pos])
      change 0 < k^2-sin (x/2)^2; nlinarith
    have W : (1-V x^2)*(1-k^2*V x^2) = swing θ x*cos (x/2)^2/k^2 := by
      change (1-(sin (x/2)/k)^2)*(1-k^2*(sin (x/2)/k)^2) =
        (k^2-sin (x/2)^2)*cos (x/2)^2/k^2
      rw [show cos (x/2)^2 = 1-sin (x/2)^2 by linarith [sin_sq_add_cos_sq (x/2)]]
      field_simp <;> ring
    unfold F ellipticDensity d
    dsimp only
    rw [W,sqrt_div (by positivity),sqrt_mul U.le,sqrt_sq N.le,sqrt_sq K.le]
    field_simp <;> ring
  have A : Tendsto (p380_l77 F 0) (𝓝[<] θ) (𝓝 (2*ellipticK k)) := by
    apply ((B.2.comp T).const_mul 2).congr'
    filter_upwards [later L.1] with t ht; exact (E t ht).symm
  refine ⟨⟨2*ellipticK k,2*ellipticK k,⟨neg_lt_zero.mpr q,?_,?_⟩,⟨L,A⟩,by ring⟩,by ring⟩
  · intro t ht; apply corollary_6_1_1 ht.2
    apply continuousOn_const.div (by unfold swing; fun_prop)
    intro x hx
    have n := strictAntiOn_cos (show -x ∈ Icc (0:ℝ) π by constructor <;> linarith [ht.1,hx.1,hx.2])
      (show θ ∈ Icc 0 π from ⟨q.le,p.le⟩) (by linarith [ht.1,hx.1])
    rw [cos_neg] at n
    have B (t : ℝ) : cos t = 1-2*sin (t/2)^2 := by have eq := cos_two_mul (t/2); rw [show 2*(t/2)=t by ring] at eq; nlinarith [sin_sq_add_cos_sq (t/2)]
    apply (sqrt_pos.mpr _).ne'; unfold swing; linarith [B x,B θ]
  have U : Tendsto (fun t : ℝ => -t) (𝓝[>] (-θ)) (𝓝[<] θ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_neg.continuousAt (x := -θ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-θ))),(show ∀ᶠ t in 𝓝[>] (-θ), -θ < t from self_mem_nhdsWithin).mono fun t ht => ?_⟩
    change -t < θ; change -θ < t at ht; linarith
  apply (A.comp U).congr'
  exact Eventually.of_forall fun t => by
    simpa [p380_l77,F,swing,neg_div,sin_neg] using integral_comp_neg (a := 0) (b := -t) F
abbrev PendulumPeriod := @p409_l19

-- 428:29-44 exercise TravelTime | Parameter oriented from the release point to the right. On the moving branch, the kinetic law gives dt/dθ, not an evaluation at the singular endpoint.
theorem exercise_6_5_6_a (h : a < b) (r : 0 < g) {T u : ℝ → ℝ}
    (V : ContinuousOn v (Icc a b)) (W : ContinuousOn w (Icc a b))
    (Y : ContinuousOn y (Icc a b)) (D : ∀ t ∈ Ioc a b, y t < y a)
    (C : ContinuousOn T (Icc a b)) (z : T a = 0)
    (k : ∀ t ∈ Ioo a b, 0 < u t ∧ HasDerivAt T (1/u t) t ∧
      (v t^2+w t^2)*u t^2 = 2*g*(y a-y t)) :
    p414_l58 (flightRate v w y a g) a b (T b) := by
  have M (x) (hx : x ∈ Ioo a b) : ContinuousOn (flightRate v w y a g) (Icc x b) := by
    have U : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1.le
    exact ((((V.mono U).pow 2).add ((W.mono U).pow 2)).div
      (continuousOn_const.mul (continuousOn_const.sub (Y.mono U)))
      (fun t ht => show 2*g*(y a-y t) ≠ 0 from mul_ne_zero (by positivity) (sub_ne_zero.mpr (D t ⟨hx.1.trans_le ht.1,ht.2⟩).ne'))).sqrt
  have L : Tendsto T (𝓝[>] a) (𝓝 0) := by
    rw [← z]; apply (C a (left_mem_Icc.mpr h.le)).mono_left
    exact nhdsWithin_le_iff.mpr ((earlier (α := .finite a) (x := b) h).mono fun t ht =>
      ⟨le_of_lt ht.2,ht.1.le⟩)
  refine ⟨h,fun x hx => corollary_6_1_1 hx.2 (M _ hx),?_⟩
  have L' := L.const_sub (T b)
  rw [sub_zero] at L'
  apply L'.congr'
  filter_upwards [earlier (α := .finite a) (x := b) h] with x hx
  have X : x ∈ Ioo a b := ⟨hx.2,hx.1⟩
  symm
  apply integral_eq_sub_of_hasDerivAt_of_le hx.1.le (C.mono (Icc_subset_Icc_left X.1.le)) _
    ((M x X).intervalIntegrable_of_Icc hx.1.le)
  intro t ht
  have U := X.1.trans ht.1
  obtain ⟨p,q,E⟩ := k t ⟨U,ht.2⟩
  have N := sub_pos.mpr (D t ⟨U,ht.2.le⟩)
  have P : 0 < 2*g*(y a-y t) := by positivity
  convert! q using 1
  unfold flightRate; apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  field_simp; linarith

-- 428:29-44 exercise ParametricClock | Obtain the inverse rate and the speed factor from a moving particle, rather than prescribing derivatives of the arrival clock.
theorem exercise_6_5_6_a_motion (h : a < b) (r : 0 < g) {T q u : ℝ → ℝ}
    (X : Chapter05.definition_5_7_1 (Icc a b) x v)
    (Y : Chapter05.definition_5_7_1 (Icc a b) y w)
    (V : ContinuousOn v (Icc a b)) (W : ContinuousOn w (Icc a b))
    (D : ∀ t ∈ Ioc a b, y t < y a)
    (C : ContinuousOn T (Icc a b)) (z : T a = 0) (E : ∀ t ∈ Icc a b, q (T t) = t)
    (M : ∀ t ∈ Ioo a b, 0 < u t ∧ HasDerivAt q (u t) (T t))
    (energy : ∀ t ∈ Ioo a b,
      ((deriv (x ∘ q) (T t))^2+(deriv (y ∘ q) (T t))^2)/2 + g*y (q (T t)) = g*y a) :
    p414_l58 (flightRate v w y a g) a b (T b) := by
  apply exercise_6_5_6_a h r V W (fun t ht => (Y t ht).continuousWithinAt) D C z (u := u)
  intro t ht
  have m := Ioo_subset_Icc_self ht
  have N := Icc_mem_nhds ht.1 ht.2
  obtain ⟨p,d⟩ := M t ht
  have L := HasDerivAt.of_local_left_inverse ((C t m).continuousAt N) d p.ne'
    (show ∀ᶠ y in 𝓝 t, q (T y) = y from
      (show ∀ᶠ y in 𝓝 t, y ∈ Icc a b from N).mono E)
  refine ⟨p,by simpa only [one_div] using L,?_⟩
  have dx : HasDerivAt x (v t) (q (T t)) := by rw [E t m]; exact (X t m).hasDerivAt N
  have dy : HasDerivAt y (w t) (q (T t)) := by rw [E t m]; exact (Y t m).hasDerivAt N
  have H := energy t ht
  rw [(dx.comp (T t) d).deriv,(dy.comp (T t) d).deriv,E t m] at H
  linarith
abbrev ParametricClock := @exercise_6_5_6_a_motion

-- 408:22-27 claim ReleaseClock | Specialize to unit speed in arc length. Only a regular moving branch is inverted; the initial rest value is taken by a one-sided limit.
theorem p408_l22 (h : a < b) (r : 0 < g) {T u : ℝ → ℝ}
    (Y : ContinuousOn y (Icc a b)) (D : ∀ t ∈ Ioc a b, y t < y a)
    (C : ContinuousOn T (Icc a b)) (z : T a = 0)
    (k : ∀ t ∈ Ioo a b, 0 < u t ∧ HasDerivAt T (1/u t) t ∧ u t^2 = 2*g*(y a-y t)) :
    p414_l58 (fun t => 1/√(2*g*(y a-y t))) a b (T b) := by
  have E := exercise_6_5_6_a (v := fun _ => 1) (w := fun _ => 0) h r
    continuousOn_const continuousOn_const Y D C z (u := u) (by simpa using k)
  convert! E using 2
  simp only [flightRate,one_pow,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_div zero_le_one,Real.sqrt_one]

-- 428:41-44 exercise ReleaseIntegrability | Independent of the clock: a regular descending initial tangent gives an integrable square-root singularity. Orient the parameter along descent.
theorem exercise_6_5_6_a_root (h : a < b) (r : 0 < g)
    (V : ContinuousOn v (Icc a b)) (W : ContinuousOn w (Icc a b))
    (Y : ContinuousOn y (Icc a b)) (D : ∀ t ∈ Ioc a b, y t < y a)
    (d : HasDerivAt y (w a) a) (nz : w a ≠ 0) :
    ∃ I, p414_l58 (flightRate v w y a g) a b I := by
  have n : w a < 0 := by
    have S := (hasDerivAt_iff_tendsto_slope.mp d).mono_left
      (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun t ht => ne_of_gt ht))
    apply lt_of_le_of_ne _ nz
    apply le_of_tendsto S
    filter_upwards [earlier (α := .finite a) (x := b) h] with t ht
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (D t ⟨ht.2,ht.1.le⟩).le)
      (sub_nonneg.mpr (le_of_lt ht.2))
  let F := flightRate v w y a g
  have C : ContinuousOn F (Ioc a b) := by
    have U : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
    exact ((((V.mono U).pow 2).add ((W.mono U).pow 2)).div
      (continuousOn_const.mul (continuousOn_const.sub (Y.mono U)))
      (fun t ht => show 2*g*(y a-y t) ≠ 0 from mul_ne_zero (by positivity) (sub_ne_zero.mpr (D t ht).ne'))).sqrt
  let G := fun t => (v t^2+w t^2)/(2*g*(-slope y a t))
  have T : Tendsto G (𝓝[>] a) (𝓝 ((v a^2+w a^2)/(2*g*(-w a)))) := by
    have L : 𝓝[>] a ≤ 𝓝[Icc a b] a := nhdsWithin_le_iff.mpr
      ((earlier (α := .finite a) (x := b) h).mono fun t ht => ⟨le_of_lt ht.2,ht.1.le⟩)
    have S := (hasDerivAt_iff_tendsto_slope.mp d).mono_left
      (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun t ht => ne_of_gt ht))
    exact (((V a (left_mem_Icc.mpr h.le)).mono_left L).pow 2 |>.add
      (((W a (left_mem_Icc.mpr h.le)).mono_left L).pow 2)).div (S.neg.const_mul _) (show 2*g*(-w a) ≠ 0 from mul_ne_zero (by positivity) (neg_ne_zero.mpr nz))
  let M := (v a^2+w a^2)/(2*g*(-w a))+1
  obtain ⟨c,hc,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (T.eventually (gt_mem_nhds (show (v a^2+w a^2)/(2*g*(-w a)) < M by unfold M; linarith)))
  obtain ⟨s,l,u⟩ := exists_between (lt_min hc h)
  have R : IntervalIntegrable (fun t => (t-a)^(-(1/2:ℝ))) volume a s := by
    simpa using (intervalIntegrable_rpow' (a := a-a) (b := s-a)
      (by norm_num : (-1:ℝ) < -(1/2))).comp_sub_right a
  have A : IntervalIntegrable F volume a s := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le l.le).mpr
    have B := (intervalIntegrable_iff_integrableOn_Ioc_of_le l.le).mp (R.const_mul (√M))
    apply B.mono' ((C.mono (Ioc_subset_Ioc_right (u.trans_le (min_le_right _ _)).le)).aestronglyMeasurable
      measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have Q := sub_pos.mpr ht.1
    have N := sub_pos.mpr (D t ⟨ht.1,ht.2.trans (u.trans_le (min_le_right _ _)).le⟩)
    have U : G t < M := H ⟨ht.1,ht.2.trans_lt (u.trans_le (min_le_left _ _))⟩
    have E : (v t^2+w t^2)/(2*g*(y a-y t)) = G t/(t-a) := by
      simp only [G,slope_def_field,← neg_div,neg_sub]; field_simp
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F t from sqrt_nonneg _)]
    unfold F flightRate; rw [E,sqrt_div' _ Q.le,rpow_neg Q.le,← sqrt_eq_rpow,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (sqrt_le_sqrt U.le) (sqrt_nonneg _)
  have K (t) (ht : t ∈ Ioo a b) := C.mono (show Icc t b ⊆ Ioc a b from
    fun _ hq => ⟨ht.1.trans_le hq.1,hq.2⟩)
  have p := u.trans_le (min_le_right _ _)
  exact ⟨_,leftLimit h (fun t ht => corollary_6_1_1 ht.2 (K t ht))
    (A.trans ((K s ⟨l,p⟩).intervalIntegrable_of_Icc p.le))⟩

-- 428:41-44 exercise ReversedClock | For a decreasing parameter the sign in front of the oriented integral reverses.
theorem exercise_6_5_6_a_reverse (f : ℝ → ℝ) (I : ℝ) (h : p414_l58 f a b I) :
    Tendsto (fun t => -(∫ x in -t..(-b), f (-x))) (𝓝[>] a) (𝓝 I) := by
  apply h.2.2.congr'
  exact Eventually.of_forall fun t => by dsimp only; rw [integral_comp_neg,neg_neg,neg_neg,integral_symm t b,neg_neg]

-- 428:45-53 exercise CycloidalWell | On a nontrivial swing put s=4R sin(θ/2). Height above the bottom is s²/(8R); the normalized inverse clock is the semicircle density.
theorem exercise_6_5_6_b (r : 0 < R) (u : 0 < g) (q : 0 < θ) (p : θ ≤ π) :
    let A := 4*R*sin (θ/2)
    0 < A ∧
    (∀ t ∈ Icc (-π) π,
      HasDerivAt (fun x => R*(x+π+sin x)) (R*(1+cos t)) t ∧
      HasDerivAt (fun x => -R*(1+cos x)) (R*sin t) t ∧
      √((R*(1+cos t))^2+(R*sin t)^2) = 2*R*cos (t/2) ∧
      -R*(1+cos t)+2*R = (4*R*sin (t/2))^2/(8*R)) ∧
    (∀ z ∈ Ioo (-1:ℝ) 1, A/√(2*g*(A^2/(8*R)-(A*z)^2/(8*R))) =
      2*√(R/g)*arcDensity z) ∧
    p424_l23 (fun z => 2*√(R/g)*arcDensity z) (.finite (-1)) (.finite 1) 0
      (2*π*√(R/g)) ∧ 2*(2*π*√(R/g)) = 4*π*√(R/g) := by
  intro A
  have hA : 0 < A := by
    have := sin_pos_of_pos_of_lt_pi (show 0 < θ/2 by linarith) (by linarith [pi_pos])
    unfold A; positivity
  refine ⟨hA,?_,?_,?_,by ring⟩
  · intro t ht
    refine ⟨(((hasDerivAt_id' t).add_const π).add (hasDerivAt_sin t)).const_mul R,?_,?_,?_⟩
    · convert! ((hasDerivAt_cos t).const_add 1).const_mul (-R) using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring
    · simpa [neg_mul] using cycloid_speed r ht
    · linarith [(exercise_6_4_4_e_height r t).1]
  · intro z hz
    have Q : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
    have E : 2*g*(A^2/(8*R)-(A*z)^2/(8*R)) = (A/2)^2*(1-z^2)/(R/g) := by field_simp <;> ring
    rw [E,sqrt_div (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),arcDensity]
    field_simp <;> ring
  obtain ⟨L,M,H,K,E⟩ := example_6_5_13
  let d := 2*√(R/g)
  refine ⟨d*L,d*M,⟨H.1,fun t ht => proposition_6_1_4_b (H.2.1 t ht) d,?_⟩,
    ⟨⟨K.1.1,fun t ht l => proposition_6_1_4_b (K.1.2 _ ht l) d⟩,?_⟩,?_⟩
  · simpa only [intervalIntegral.integral_const_mul] using H.2.2.const_mul d
  · unfold p380_l77; simpa only [d,p380_l77,intervalIntegral.integral_const_mul] using K.2.const_mul d
  · unfold d; linear_combination 2*√(R/g)*E

-- 412:21-25 exercise IsochronousArch | Invert and translate the rolling arch. Every nonstationary amplitude gives the same half-period, with the two turning points treated independently.
theorem exercise_6_4_4_e (r : 0 < R) (u : 0 < g) (q : 0 < θ) (p : θ ≤ π) :
    let A := 4*R*sin (θ/2)
    (∀ z ∈ Ioo (-1:ℝ) 1, A/√(2*g*(A^2/(8*R)-(A*z)^2/(8*R))) =
      2*√(R/g)*arcDensity z) ∧
    p424_l23 (fun z => 2*√(R/g)*arcDensity z) (.finite (-1)) (.finite 1) 0
      (2*π*√(R/g)) ∧ 2*(2*π*√(R/g)) = 4*π*√(R/g) :=
  (exercise_6_5_6_b r u q p).2.2
abbrev ReleaseClock := @p408_l22
abbrev IsochronousArch := @exercise_6_4_4_e
abbrev TravelTime := @exercise_6_5_6_a
abbrev ReleaseIntegrability := @exercise_6_5_6_a_root
abbrev ReversedClock := @exercise_6_5_6_a_reverse
abbrev CycloidalWell := @exercise_6_5_6_b
end
end Zorich.MathematicalAnalysis1.Chapter06
