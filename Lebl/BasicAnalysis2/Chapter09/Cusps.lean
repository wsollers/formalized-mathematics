import Lebl.BasicAnalysis2.Chapter09.Geometry
import Lebl.BasicAnalysis1.Chapter04.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Real Chapter08
open scoped Topology

def cuspX (t : ℝ) := t^3*sin t⁻¹
def waveV (t : ℝ) := 3*t^2*sin t⁻¹-t*cos t⁻¹
def waveA (t : ℝ) := 6*t*sin t⁻¹-4*cos t⁻¹-sin t⁻¹/t
def cusps (t : ℝ) := plane (cuspX t) (t*waveV t^2)
def cuspV (t : ℝ) := plane (waveV t) (waveV t^2+2*waveV t*(6*t^2*sin t⁻¹-4*t*cos t⁻¹-sin t⁻¹))

private theorem vanish {f g : ℝ → ℝ} (h : ContinuousAt f 0) (e : f 0 = 0)
    (u : ∀ t, |g t| ≤ 1) : ContinuousAt (fun t => f t*g t) 0 := by
  rw [ContinuousAt,show f 0*g 0 = 0 by rw [e,zero_mul],tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun t => abs_nonneg _) (g := fun t => |f t|) ?_ ?_
  · intro t; simp only [Function.comp_apply,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (u t)
  simpa [e] using h.tendsto.abs

theorem cuspXD (t : ℝ) : HasDerivAt cuspX (waveV t) t := by
  by_cases e : t = 0
  · subst t
    have h := vanish (f := fun x => x^2) (g := fun x => sin x⁻¹)
      (by fun_prop) (by simp) (fun x => abs_sin_le_one _)
    rw [hasDerivAt_iff_tendsto_slope]
    have L : Tendsto (fun x : ℝ => x^2*sin x⁻¹) (𝓝[≠] 0) (𝓝 (waveV 0)) := by
      simpa [waveV] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have n : x ≠ 0 := hx
    simp [slope_def_field,cuspX]; field_simp
  convert! ((hasDerivAt_id' t).pow 3).mul ((hasDerivAt_id' t).inv e).sin using 1
  unfold waveV; simp only [Pi.pow_apply, Pi.inv_apply]; field_simp; ring

theorem accel {t : ℝ} (e : t ≠ 0) : HasDerivAt waveV (waveA t) t := by
  have d := hasDerivAt_id' t
  have u := d.inv e
  convert! ((((d.pow 2).const_mul 3).mul u.sin).sub (d.mul u.cos)) using 1
  unfold waveA; simp only [Pi.pow_apply, Pi.inv_apply]; field_simp; ring

theorem waveVC : Continuous waveV := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases e : t = 0
  · subst t
    exact (vanish (f := fun x => 3*x^2) (by fun_prop) (by norm_num)
      (g := fun x => sin x⁻¹) (fun _ => abs_sin_le_one _)).sub
      (vanish (continuousAt_id' 0) rfl (g := fun x => cos x⁻¹) (fun _ => abs_cos_le_one _))
  exact (accel e).continuousAt

theorem exercise_9_2_15_a : (∀ t, HasDerivAt cusps (cuspV t) t) ∧ Continuous cuspV ∧
    cusps 0 = 0 := by
  have Z : waveV 0 = 0 := by simp [waveV]
  constructor
  · intro t
    rw [← hasDerivWithinAt_univ,vectorWithin]
    intro j; fin_cases j
    · exact (cuspXD t).hasDerivWithinAt
    apply HasDerivAt.hasDerivWithinAt
    by_cases e : t = 0
    · subst t
      rw [hasDerivAt_iff_tendsto_slope]
      have H : Tendsto (fun x => waveV x^2) (𝓝[≠] 0) (𝓝 (cuspV 0 1)) := by
        simpa [cuspV,plane,Z] using! ((waveVC.pow 2).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      refine H.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have n : x ≠ 0 := hx
      simp [slope_def_field,cusps,plane]; field_simp
    convert! (hasDerivAt_id' t).mul ((accel e).pow 2) using 1
    simp [cuspV,plane,waveA]; field_simp
  refine ⟨?_,by ext i; fin_cases i <;> simp [cusps,cuspX,plane]⟩
  rw [← continuousOn_univ,continuousCoords]
  intro i
  fin_cases i
  · exact waveVC.continuousOn
  have H (f g : ℝ → ℝ) (c : Continuous f) (z : f 0 = 0)
      (u : Continuous g) (w : ∀ x, |g x| ≤ 1) : Continuous (fun t => f t*g t⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h : t = 0
    · subst t; exact vanish c.continuousAt z (fun _ => w _)
    exact c.continuousAt.mul (u.continuousAt.comp ((continuousAt_id' t).inv₀ h))
  have a := H (fun t => 6*t^2) sin (by fun_prop) (by simp) continuous_sin abs_sin_le_one
  have b := H (fun t => 4*t) cos (by fun_prop) (by simp) continuous_cos abs_cos_le_one
  have c := H (fun t => 2*waveV t) sin (continuous_const.mul waveVC)
    (by simp [Z]) continuous_sin abs_sin_le_one
  exact ((waveVC.pow 2).add (((continuous_const (y := (2:ℝ)) |>.mul waveVC).mul (a.sub b)).sub c)).continuousOn.congr
    fun t _ => by simp [cuspV,plane]; ring
abbrev StoppedWaveCOne := exercise_9_2_15_a -- 82:65-70 At zero the velocity limits follow by bounded oscillation; the height derivative also vanishes there.

private theorem root (n : ℕ) :
    ∃ v : ℝ, (n+1:ℕ)*π < v ∧ v < (n+2:ℕ)*π ∧ waveV v⁻¹ = 0 ∧
      0 < (-1:ℝ)^(n+1)*cuspX v⁻¹ := by
  let a : ℝ := (n+1:ℕ)*π
  let b : ℝ := (n+2:ℕ)*π
  let s : ℝ := (-1)^(n+1)
  let f := fun x : ℝ => s*(3*sin x-x*cos x)
  have q : s*s = 1 := by rw [← sq]; unfold s; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have h : 0 < a := by unfold a; positivity
  have L : b = a+π := by unfold a b; push_cast; ring
  have l : a < b := by linarith [pi_pos]
  have E : f a = -a := by
    have A : sin a = 0 := sin_nat_mul_pi _
    have B : cos a = s := cos_nat_mul_pi _
    unfold f; rw [A,B]; linear_combination -a*q
  have J : f b = b := by
    have A : sin b = 0 := sin_nat_mul_pi _
    have B : cos b = -s := by rw [L,cos_add_pi]; exact congrArg Neg.neg (cos_nat_mul_pi _)
    unfold f; rw [A,B]; linear_combination b*q
  obtain ⟨v,hv,j⟩ := intermediate_value_Ioo l.le
    (show ContinuousOn f (Icc a b) by unfold f; fun_prop)
    (show (0:ℝ) ∈ Ioo (f a) (f b) from ⟨by linarith,by linarith⟩)
  have p := h.trans hv.1
  have t : 3*sin v-v*cos v = 0 := (mul_eq_zero.mp j).resolve_left (by unfold s; positivity)
  have u := sin_pos_of_mem_Ioo (show v-a ∈ Ioo 0 π from
    ⟨sub_pos.mpr hv.1,by linarith [hv.2]⟩)
  have W : sin v = s*sin (v-a) := by
    simpa only [← show a = (n+1:ℕ)*π from rfl,sub_add_cancel] using sin_add_nat_mul_pi (v-a) (n+1)
  refine ⟨v,hv.1,hv.2,?_,?_⟩
  · unfold waveV; rw [inv_inv]; field_simp; linear_combination t
  change 0 < s*cuspX v⁻¹
  rw [cuspX,inv_inv,W,show s*(v⁻¹^3*(s*sin (v-a))) = s*s*(v⁻¹^3*sin (v-a)) by ring,q]
  positivity

def stopTime (n : ℕ) := (root n).choose⁻¹

theorem exercise_9_2_15_b : StrictAnti stopTime ∧ Tendsto stopTime atTop (𝓝 0) ∧
    ∀ n, stopTime n ∈ Ioo 0 1 ∧ deriv cusps (stopTime n) = 0 := by
  have p (n : ℕ) : 1 < (root n).choose := by
    have l := (root n).choose_spec.1
    have l : ((n:ℝ)+1)*π < (root n).choose := by exact (show ((n:ℝ)+1)*π = ((n+1:ℕ):ℝ)*π by simp).trans_lt l
    have H := mul_lt_mul_of_pos_left pi_gt_three (by positivity : 0 < (n:ℝ)+1)
    have Q := H.trans l
    exact (show (1:ℝ) < (n+1:ℝ)*3 by linarith [Nat.cast_nonneg (α := ℝ) n]).trans Q
  have i (n) := (show (0:ℝ) < 1 by norm_num).trans (p n)
  refine ⟨strictAnti_nat_of_succ_lt (fun n => ?_),?_,fun n => ?_⟩
  · exact (inv_lt_inv₀ (i _) (i _)).mpr
      ((root n).choose_spec.2.1.trans (root (n+1)).choose_spec.1)
  · apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    have l := (root n).choose_spec.1
    have l : ((n:ℝ)+1)*π < (root n).choose := by exact (show ((n:ℝ)+1)*π = ((n+1:ℕ):ℝ)*π by simp).trans_lt l
    have H := mul_lt_mul_of_pos_left pi_gt_three (by positivity : 0 < (n:ℝ)+1)
    have Q := H.trans l
    exact (show (n:ℝ) ≤ (n+1:ℝ)*3 by linarith [Nat.cast_nonneg (α := ℝ) n]).trans Q.le
  refine ⟨⟨inv_pos.mpr (i n),inv_lt_one_of_one_lt₀ (p n)⟩,?_⟩
  rw [(exercise_9_2_15_a.1 _).deriv]
  have Z : waveV (stopTime n) = 0 := (root n).choose_spec.2.2.1
  ext j; fin_cases j <;> simp [cuspV,Z,plane]
abbrev StationarySequence := exercise_9_2_15_b -- 82:71-72 Choose a root between each successive pair of positive multiples of pi and use reciprocal time.

theorem exercise_9_2_15_c (n : ℕ) :
    cusps (stopTime n) 1 = 0 ∧ 0 < (-1:ℝ)^(n+1)*cusps (stopTime n) 0 := by
  have Z : waveV (stopTime n) = 0 := (root n).choose_spec.2.2.1
  exact ⟨by simp [cusps,Z,plane],(root n).choose_spec.2.2.2⟩
abbrev AlternatingStops := exercise_9_2_15_c -- 82:73-74 Each successive half period contributes a stationary point on the horizontal axis with alternating nonzero abscissa.

private def shiftedStop (a x : ℝ) := 3*sin x-(x+a)*cos x

private theorem oneRoot {a : ℝ} (ha : 0 ≤ a) :
    Set.Subsingleton {x | x ∈ Ico 0 π ∧ shiftedStop a x = 0} := by
  have noPair (x y : ℝ) (X : x ∈ Ico 0 π ∧ shiftedStop a x = 0)
      (Y : y ∈ Ico 0 π ∧ shiftedStop a y = 0) (h : x < y) : False := by
    have l := X.1.1.trans_lt h
    have m : 0 < cos y := by
      have p := sin_pos_of_mem_Ioo (show y ∈ Ioo 0 π from ⟨l,Y.1.2⟩)
      have e := Y.2
      unfold shiftedStop at e
      exact pos_of_mul_pos_right (show 0 < (y+a)*cos y by linarith) (by linarith : 0 ≤ y+a)
    have D (u : ℝ) : HasDerivAt (shiftedStop a) (2*cos u+(u+a)*sin u) u := by
      convert! ((hasDerivAt_sin u).const_mul 3).sub
        (((hasDerivAt_id' u).add_const a).mul (hasDerivAt_cos u)) using 1
      ring
    obtain ⟨c,hc,e⟩ := Lebl.BasicAnalysis1.Chapter04.theorem_4_2_4 h
      (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => D t)
    have p := X.1.1.trans_lt hc.1
    have q := m.trans_le (cos_le_cos_of_nonneg_of_le_pi p.le Y.1.2.le hc.2.le)
    have r := sin_pos_of_mem_Ioo (show c ∈ Ioo 0 π from ⟨p,hc.2.trans Y.1.2⟩)
    have s := sub_pos.mpr h
    have : 0 < (2*cos c+(c+a)*sin c)*(y-x) := by positivity
    rw [X.2,Y.2] at e
    linarith
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (noPair y x hy hx)) (le_of_not_gt (noPair x y hx hy))

private theorem periodRoot (m : ℕ) {v : ℝ} (p : 0 < v) (e : waveV v⁻¹ = 0) :
    shiftedStop (m*π) (v-m*π) = 0 := by
  have W : 3*sin v-v*cos v = 0 := by
    unfold waveV at e
    rw [inv_inv] at e
    field_simp at e
    linarith
  have S := sin_add_nat_mul_pi (v-m*π) m
  have C := cos_add_nat_mul_pi (v-m*π) m
  rw [sub_add_cancel] at S C
  rw [S,C] at W
  apply mul_left_cancel₀ (show (-1:ℝ)^m ≠ 0 from pow_ne_zero _ (by norm_num))
  unfold shiftedStop
  rw [sub_add_cancel,mul_zero]
  linear_combination W

theorem p082_l74 {t : ℝ} (ht : 0 < t) :
    deriv cusps t = 0 ↔ ∃ n, t = stopTime n := by
  refine ⟨fun d => ?_,by rintro ⟨n,rfl⟩; exact (exercise_9_2_15_b.2.2 n).2⟩
  rw [(exercise_9_2_15_a.1 t).deriv] at d
  let v := t⁻¹
  have p : 0 < v := inv_pos.mpr ht
  have w : waveV v⁻¹ = 0 := by
    simpa [v,cuspV,plane] using congrArg (fun z : E 2 => z 0) d
  let m := ⌊v/π⌋₊
  have l : (m:ℝ)*π ≤ v := (le_div_iff₀ pi_pos).mp (Nat.floor_le (by positivity))
  have h : v < ((m:ℝ)+1)*π := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one _)
  have A : v-m*π ∈ Ico 0 π ∧ shiftedStop (m*π) (v-m*π) = 0 :=
    ⟨⟨sub_nonneg.mpr l,by linarith⟩,periodRoot m p w⟩
  generalize m = j at A
  cases j with
  | zero =>
    have K : (0:ℝ) ∈ Ico 0 π ∧ shiftedStop ((0:ℕ)*π) 0 = 0 := by simp [shiftedStop,pi_pos]
    have b := oneRoot (a := (0:ℕ)*π) (by simp) A K
    simp [p.ne'] at b
  | succ n =>
    obtain ⟨L,R,Z,_⟩ := (root n).choose_spec
    have B : (root n).choose-((n+1:ℕ):ℝ)*π ∈ Ico 0 π := by
      exact ⟨sub_nonneg.mpr L.le,by push_cast at R ⊢; linarith⟩
    have s := oneRoot (a := ((n+1:ℕ):ℝ)*π) (by positivity) A
      ⟨B,periodRoot (n+1) ((show 0 ≤ ((n+1:ℕ):ℝ)*π by positivity).trans_lt L) Z⟩
    refine ⟨n,?_⟩
    have e : v = (root n).choose := by linarith
    unfold stopTime; rw [← e]; simp [v]
abbrev AllPositiveStops := @p082_l74 -- 82:73-74 Reduce reciprocal time modulo pi. The first strip has no positive root, and strict increase up to a root excludes any second root on a strip.

def Corner (S : Set (E 2)) (z : E 2) := z ∈ S ∧ z 0 ≠ 0 ∧ z 1 = 0 ∧
  ∀ᶠ p in 𝓝[S] z, z 0*p 0 ≤ z 0*z 0 ∧ 0 ≤ p 1

private theorem extreme {t : ℝ} (p : 0 < t) (h : waveV t = 0) (z : cuspX t ≠ 0) :
    IsLocalMax (fun u => cuspX t*cuspX u) t := by
  have E : cos t⁻¹ = 3*t*sin t⁻¹ := by
    unfold waveV at h; apply mul_left_cancel₀ p.ne'; linarith
  have N : sin t⁻¹ ≠ 0 := fun u => z (by simp [cuspX,u])
  have d : cuspX t*waveA t < 0 := by
    rw [cuspX,waveA,E,show t^3*sin t⁻¹*(6*t*sin t⁻¹-4*(3*t*sin t⁻¹)-sin t⁻¹/t) =
      -(t^2*(6*t^2+1)*sin t⁻¹^2) by field_simp; ring]
    exact neg_neg_of_pos (by positivity)
  have D := fun x => (cuspXD x).const_mul (cuspX t)
  apply isLocalMax_of_deriv_deriv_neg _ (by rw [(D t).deriv,h,mul_zero]) (D t).continuousAt
  rw [show deriv (fun u => cuspX t*cuspX u) = (fun u => cuspX t*waveV u) from
    funext fun u => (D u).deriv,((accel p.ne').const_mul (cuspX t)).deriv]
  exact d

theorem exercise_9_2_15_e {r : ℝ} (p : 0 < r) :
    {z | Corner (Trace cusps 0 r) z}.Infinite ∧
      AccPt (0 : E 2) (𝓟 {z | Corner (Trace cusps 0 r) z}) := by
  let S := Trace cusps 0 r
  have C : Continuous cusps := continuous_iff_continuousAt.mpr fun t =>
    (exercise_9_2_15_a.1 t).continuousAt
  have H (z : E 2) (hz : z ∈ S) (h : z 0 ≠ 0) (u : z 1 = 0) : Corner S z := by
    let B := {t : ℝ | z 0*cuspX t ≤ z 0*z 0}
    have F : IsClosed (cusps '' (Icc 0 r \ interior B)) :=
      ((isCompact_Icc.diff isOpen_interior).image C).isClosed
    have N : z ∉ cusps '' (Icc 0 r \ interior B) := by
      rintro ⟨t,ht,rfl⟩
      have q : 0 < t := ht.1.1.lt_of_ne fun e => h (by simp [← e,cusps,cuspX,plane])
      change t*waveV t^2 = 0 at u
      have E := sq_eq_zero_iff.mp (mul_eq_zero.mp u |>.resolve_left q.ne')
      exact ht.2 (mem_interior_iff_mem_nhds.mpr (extreme q E h))
    refine ⟨hz,h,u,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (F.isOpen_compl.mem_nhds N)]
      with y hy k
    obtain ⟨t,ht,rfl⟩ := hy
    have l : t ∈ interior B := by by_contra e; exact k ⟨t,⟨ht,e⟩,rfl⟩
    exact ⟨show t ∈ B from interior_subset l,mul_nonneg ht.1 (sq_nonneg _)⟩
  have A : AccPt (0 : E 2) (𝓟 {z | Corner S z}) := by
    rw [accPt_principal_iff_nhdsWithin]
    have L := exercise_9_2_15_b.2.1
    have t : Tendsto (cusps ∘ stopTime) atTop (𝓝 0) := by
      simpa [exercise_9_2_15_a.2.2] using (C.tendsto 0).comp L
    apply Tendsto.neBot (tendsto_nhdsWithin_iff.mpr ⟨t,?_⟩)
    filter_upwards [L.eventually (gt_mem_nhds p)] with n hn
    have m := exercise_9_2_15_c n
    have l : cusps (stopTime n) 0 ≠ 0 := fun e => by simpa [e] using m.2
    exact ⟨H _ ⟨_,⟨(exercise_9_2_15_b.2.2 n).1.1.le,hn.le⟩,rfl⟩ l m.1,
      fun e => l (congrArg (fun z : E 2 => z 0) e)⟩
  refine ⟨fun i => ?_,A⟩
  haveI := accPt_principal_iff_nhdsWithin.mp A
  have Z : (0 : E 2) ∉ {z | Corner S z} := fun e => e.2.1 rfl
  have l : ∀ᶠ x in 𝓝[{z | Corner S z} \ {0}] (0 : E 2), x ∉ {z | Corner S z} :=
    mem_nhdsWithin_of_mem_nhds (i.isClosed.isOpen_compl.mem_nhds Z)
  obtain ⟨x,hx,k⟩ := (eventually_mem_nhdsWithin.and l).exists
  exact k hx.1
abbrev InfiniteCuspDetail := @exercise_9_2_15_e -- 82:78-82 Even the restriction to the first tenth has infinitely many corners accumulating at zero: every nonzero axial stop is locally confined to a quadrant.

theorem exercise_9_2_15_d {a b : ℝ} {γ : ℝ → E 2} (k : Pieces γ a b) :
    Trace γ a b ≠ Trace cusps 0 1 := by
  intro e
  let S := Trace γ a b
  have L : {z | Corner S z}.Infinite := by
    unfold S; rw [e]; exact (exercise_9_2_15_e zero_lt_one).1
  apply L
  suffices H : ({z | Corner S z} ∩ Trace γ a b).Finite from H.subset fun _ hz => ⟨hz,hz.1⟩
  refine k.induct (P := fun x y => ({z | Corner S z} ∩ Trace γ x y).Finite) ?_ ?_
  · intro x y z _ l r _ u v
    unfold Trace p072_l12
    rw [← Icc_union_Icc_eq_Icc l.le r.le,image_union,inter_union_distrib_left]
    exact u.union v
  rintro x y l r ⟨p,v,j,nz⟩
  apply (show ({γ x,γ y} : Set (E 2)).Finite by simp).subset
  rintro _ ⟨z,t,ht,rfl⟩
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  rcases ht.2.eq_or_lt with h'|h'
  · simp [h']
  have D := (j.1 t ht).hasDerivAt (Icc_mem_nhds h h')
  have T : Tendsto γ (𝓝 t) (𝓝[S] (γ t)) := tendsto_nhdsWithin_iff.mpr
    ⟨D.continuousAt,eventually_of_mem (Icc_mem_nhds h h') fun u hu =>
      mem_image_of_mem _ (Icc_subset_Icc l r hu)⟩
  have A : IsLocalMax (fun u => γ t 0*γ u 0) t := (T.eventually z.2.2.2).mono fun _ a => a.1
  have B : IsLocalMin (fun u => γ u 1) t :=
    (T.eventually z.2.2.2).mono fun _ a => z.2.2.1.trans_le a.2
  have Q (i) := (coord i).hasFDerivAt.comp_hasDerivAt t D
  exfalso
  apply nz _ ht
  ext i; fin_cases i
  · exact (mul_eq_zero.mp (A.hasDerivAt_eq_zero ((Q 0).const_mul _))).resolve_left z.2.1
  exact B.hasDerivAt_eq_zero (Q 1)
abbrev NoRegularPresentation := @exercise_9_2_15_d -- 82:75-77 Both coordinates must have zero derivative at any interior visit to a quadrant corner; finitely many piece endpoints cannot cover them.

end Lebl.BasicAnalysis2.Chapter09
