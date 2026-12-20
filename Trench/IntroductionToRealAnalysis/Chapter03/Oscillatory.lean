import Trench.IntroductionToRealAnalysis.Chapter03.Evaluations

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {p q : ℝ} {f F : ℝ → ℝ}

theorem rp_cont (p : ℝ) : ContinuousOn (kernel p) (Ici 1) := by
  intro x hx
  have e := zero_lt_one.trans_le (mem_Ici.mp hx)
  exact (continuousAt_const.div (continuousAt_rpow_const _ _ (.inl e.ne'))
    (rpow_pos_of_pos e p).ne').continuousWithinAt

theorem rp_dec (p : ℝ) (e : 0 < p) : AntitoneOn (kernel p) (Ici 1) :=
  fun _ hx _ _ l => one_div_le_one_div_of_le (rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
    (rpow_le_rpow (zero_le_one.trans hx) l e.le)

theorem rp_zero (e : 0 < p) : Tendsto (kernel p) atTop (𝓝 0) := by
  unfold kernel
  simpa [one_div] using! (tendsto_rpow_atTop e).inv_tendsto_atTop

theorem rp_diff (p : ℝ) :
    DerivativesOn (kernel p) (fun t => -p*kernel (p+1) t) (Ici 1) := by
  intro x hx
  have h := zero_lt_one.trans_le (mem_Ici.mp hx)
  have A := (hasDerivAt_rpow_const (x := x) (p := p) (.inl h.ne')).inv (rpow_pos_of_pos h p).ne'
  unfold kernel
  simp only [one_div]
  convert! A.hasDerivWithinAt using 1
  rw [rpow_sub_one h.ne',rpow_add_one h.ne']
  have b := rpow_pos_of_pos h p
  field_simp <;> ring

theorem bounded_periodic_power (C : Continuous f) (D : ∀ x, HasDerivAt F (f x) x)
    (B : ∀ x, |F x| ≤ 1) (p : ℝ) (e : 0 < p) :
    Conv (fun x => f x*kernel p x) 1 atTop := by
  have I := (example_3_4_3 (p+1)).1
  have K := exercise_3_4_17_b (infEnd 1) (rp_diff p)
    (fun _ hx _ hy l => ((I _ hx _ hy l).scale (-p)).1) (.inr (rp_dec p e)) (rp_zero e)
  have h (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : |area f 1 x| ≤ 2 := by
    rw [primitive hx C.continuousOn (fun t _ => D t)]
    exact (abs_sub _ _).trans (by linarith [B x,B 1])
  obtain ⟨_,_,_,w⟩ := theorem_3_4_10 (infEnd 1) C.continuousOn (rp_diff p) K h (rp_zero e)
  exact ⟨_,w⟩

theorem nondecay (C : Continuous f) (H : ¬ Conv f 1 atTop) (p : ℝ) (e : p ≤ 0) :
    ¬ Conv (fun x => f x*kernel p x) 1 atTop := by
  have I := (example_3_4_3 p).1
  intro h
  rcases e.eq_or_lt with rfl|e
  · exact H (by simpa [kernel] using h)
  obtain ⟨M,m⟩ := bounded_primitive (infEnd 1)
    (local_cont ordConnected_Ici (C.continuousOn.mul (rp_cont p))) h
  have J := (example_3_4_3 (-p+1)).1
  have k := exercise_3_4_17_b (infEnd 1) (rp_diff (-p))
    (fun _ hx _ hy l => ((J _ hx _ hy l).scale _).1) (.inr (rp_dec _ (neg_pos.mpr e)))
    (rp_zero (neg_pos.mpr e))
  obtain ⟨_,_,_,t⟩ := theorem_3_4_10 (infEnd 1) (C.continuousOn.mul (rp_cont p)) (rp_diff (-p))
    k m (rp_zero (neg_pos.mpr e))
  refine H ⟨_,t.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (p188_l43 (lemma_5_2_7 hx C.continuousOn) (fun y hy => by
    have l := zero_lt_one.trans_le hy.1
    have z := rpow_pos_of_pos l p
    simp only [Pi.mul_apply,kernel,rpow_neg l.le]; field_simp)).2

theorem sine_diverges : ¬ Conv sin 1 atTop := by
  rintro ⟨L,t⟩
  have w : Tendsto cos atTop (𝓝 (cos 1-L)) := by
    apply (t.const_sub (cos 1)).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [primitive hx continuous_sin.continuousOn (F := fun x => -cos x)
      (fun t _ => by simpa using! (hasDerivAt_cos t).neg)]; ring
  have z : Tendsto (fun x => x-π/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+π/2)] with x hx; linarith
  exact Chapter02.sinNoTail ⟨_,by simpa [Function.comp_def,cos_sub_pi_div_two] using w.comp z⟩

theorem example_3_4_15 (q : ℝ) (e : 0 < q) : ¬ Conv (fun x => x^q*sin x) 1 atTop := by
  intro t
  refine nondecay continuous_sin sine_diverges (-q) (neg_nonpos.mpr e.le) ?_
  obtain ⟨L,w⟩ := t
  refine ⟨L,w.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have C : ContinuousOn (fun t => sin t*kernel (-q) t) (Icc 1 x) :=
    continuous_sin.continuousOn.mul (kernelContinuous _ zero_lt_one)
  symm
  exact (p188_l43 (g := fun t => t^q*sin t) (lemma_5_2_7 hx C) (fun t ht => by
    simp [kernel,rpow_neg (zero_le_one.trans ht.1),mul_comm])).2.symm
abbrev GrowingAmplitudeCannotRestoreConvergence := example_3_4_15 -- 173:39-57

def PhaseBlocks (f : ℝ → ℝ) :=
  ∃ x : ℕ → ℝ, StrictMono x ∧ (∀ i, 1 ≤ x i) ∧ Tendsto x atTop atTop ∧
    (∀ i, x (i+1)-x i ≤ π) ∧ ∀ i, 2 ≤ area (fun t => |f t|) (x i) (x (i+1))

theorem phase_mass (C : Continuous f) (D : ∀ x, HasDerivAt F (f x) x) {c : ℝ}
    (u : 1 ≤ c) (v : ∀ n : ℕ, F (c+n*π) = (-1)^n) : PhaseBlocks f := by
  let x := fun n : ℕ => c+n*π
  have k (n : ℕ) : x (n+1)-x n = π := by unfold x; push_cast; ring
  have h : StrictMono x := strictMono_nat_of_lt_succ fun n =>
    sub_pos.mp (by rw [k]; exact pi_pos)
  have T : Tendsto x atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((b-c)/π))]
      with n hn
    unfold x; linarith [(div_le_iff₀ pi_pos).mp hn]
  refine ⟨x,h,fun n => by unfold x; exact u.trans (le_add_of_nonneg_right (by positivity)),
    T,fun n => (k n).le,fun n => ?_⟩
  have i := (h (Nat.lt_succ_self n)).le
  apply le_trans _ (exercise_5_2_15 (lemma_5_2_7 i C.continuousOn)).2
  rw [primitive i C.continuousOn (fun t _ => D t)]
  change 2 ≤ |F (c+↑(n+1)*π)-F (c+n*π)|
  rw [v,v,pow_succ,show (-1:ℝ)^n * -1-(-1)^n = (-1)^n*(-2) by ring,abs_mul,abs_pow]
  norm_num

theorem p171_l33 : PhaseBlocks sin ∧ PhaseBlocks cos := by
  constructor
  · apply phase_mass continuous_sin (F := fun x => -cos x)
      (fun x => by simpa using! (hasDerivAt_cos x).neg) (c := π) (by linarith [pi_gt_three])
    intro n; simp [cos_add,cos_nat_mul_pi]
  apply phase_mass continuous_cos hasDerivAt_sin (c := π/2) (by linarith [pi_gt_three])
  intro n; simp [sin_add,cos_nat_mul_pi]
abbrev UniformHalfWaveMass := p171_l33 -- 171:3-32

theorem p171_l34 (n : ℕ) :
    area (fun t => |sin t|) (n*π) ((n+1:ℝ)*π) = 2 := by
  have e : (n:ℝ)*π ≤ (n+1:ℝ)*π := by linarith [pi_pos]
  let F := fun x : ℝ => -cos (x-n*π)
  have E : EqOn (fun t => sin (t-n*π)) (fun t => |sin t|) (Icc (n*π) ((n+1:ℝ)*π)) := by
    intro x hx
    have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1)
      (show x-n*π ≤ π by linarith [hx.2])
    dsimp only; rw [← abs_of_nonneg h,sin_sub_nat_mul_pi,abs_mul,abs_pow]
    simp
  have C : Continuous (fun t => sin (t-n*π)) := by fun_prop
  have D (x : ℝ) : HasDerivAt F (sin (x-n*π)) x := by
    simpa [F] using! ((hasDerivAt_id' x).sub_const (n*π)).cos.neg
  rw [(p188_l43 (lemma_5_2_7 e C.continuousOn) E).2,everywhere C D]
  norm_num [F,show (n+1:ℝ)*π-n*π = π by ring]
abbrev AbsoluteSineAreaOnEachHalfTurn := p171_l34 -- 171:33-40

theorem p171_l41 (n : ℕ) :
    let S := ∑ j ∈ Finset.range n, 1/((j:ℝ)+2)
    log (((n:ℝ)+2)/2) ≤ S ∧
      2/π*S < area (fun x => |sin x|/x) 1 (((n:ℝ)+1)*π) := by
  let F := fun x : ℝ => |sin x|/x
  have C : ContinuousOn F (Ici 1) :=
    continuous_sin.abs.continuousOn.div continuousOn_id
      (fun _ hx => (zero_lt_one.trans_le hx).ne')
  have I := local_cont ordConnected_Ici C
  have h : 1 < π := by linarith [pi_gt_three]
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_add,one_mul,mul_zero,
      div_self (show (2:ℝ) ≠ 0 by norm_num),log_one]
    refine ⟨le_rfl,(exercise_3_3_13 h (I _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr h.le) h.le)
      (fun _ hx => div_nonneg (abs_nonneg _) (zero_le_one.trans hx.1))).2 1
        (left_mem_Icc.mpr h.le) ((C.mono Icc_subset_Ici_self) _ (left_mem_Icc.mpr h.le)) ?_⟩
    simpa [F] using! abs_pos.mpr (sin_pos_of_pos_of_lt_pi zero_lt_one h).ne'
  | succ n ih =>
    let x := ((n:ℝ)+1)*π
    let y := ((n:ℝ)+2)*π
    have X : 1 ≤ x := by unfold x; nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) n]
    have Y : x ≤ y := by unfold x y; linarith [pi_pos]
    have p := zero_lt_one.trans_le (X.trans Y)
    have A := (lemma_5_2_7 Y continuous_sin.abs.continuousOn).scale (1/y)
    have B := A.1.mono (I x X y (X.trans Y) Y) (fun t ht => by
      change 1/y * |sin t| ≤ |sin t|/t
      rw [mul_comm,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le (X.trans ht.1)) ht.2)
    have W : area (fun t => |sin t|) x y = 2 := by
      simpa only [x,y,Nat.cast_succ,add_assoc,one_add_one_eq_two] using p171_l34 (n+1)
    rw [A.2,W] at B
    have D : 1/y*2 = 2/π*(1/((n:ℝ)+2)) := by unfold y; rw [div_mul_eq_div_div]; ring
    rw [D] at B
    have L := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1+2)/(n+2) by positivity)
    rw [log_div (by positivity) (by positivity),
      show ((n:ℝ)+1+2)/(n+2)-1 = 1/(n+2) by field_simp; ring] at L
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ,Nat.cast_succ]
    constructor
    · rw [log_div (by positivity) (by positivity)] at ih ⊢
      linarith [ih.1]
    rw [mul_add,show ((n:ℝ)+1+1)*π = y by unfold y; ring]
    exact (add_lt_add_of_lt_of_le ih.2 B).trans_eq (I.split (mem_Ici.mpr le_rfl) (mem_Ici.mpr X) (mem_Ici.mpr (X.trans Y))).symm
abbrev HarmonicAndLogarithmicLowerBounds := p171_l41 -- 171:41-84

theorem absolute_wave (C : Continuous f) (B : ∀ x, |f x| ≤ 1)
    (S : PhaseBlocks f) (p : ℝ) :
    Absolute (fun x => f x*kernel p x) 1 (Ici 1) atTop ↔ 1 < p := by
  have H := local_cont ordConnected_Ici (C.continuousOn.mul (rp_cont p))
  constructor
  · rintro ⟨_,L,t⟩
    by_contra! hp
    obtain ⟨x,l,i,w,d,k⟩ := S
    have m : MonotoneOn (kernel p) (Ici 1) ∨ AntitoneOn (kernel p) (Ici 1) := by
      rcases lt_or_ge 0 p with e|e
      · exact .inr (rp_dec p e)
      left
      intro y hy z hz h
      simp only [kernel,one_div,← rpow_neg (zero_le_one.trans hy),← rpow_neg (zero_le_one.trans hz)]
      exact rpow_le_rpow (zero_le_one.trans hy) h (neg_nonneg.mpr e)
    exact not_tendsto_nhds_of_tendsto_atTop (theorem_3_4_12 (infEnd 1)
      (local_cont ordConnected_Ici C.continuousOn) m ((example_3_4_3 p).2.2.2 hp)
      zero_lt_two x l i w d k) L t
  intro h
  refine ⟨H,compare_late (infEnd 1) (local_abs H) (example_3_4_3 p).1 ?_ ((conv_power p).mpr h)⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [abs_abs,abs_mul,abs_of_pos (positive_kernel p hx)]
  exact mul_le_of_le_one_left (positive_kernel p hx).le (B _)

theorem example_3_4_13 (p : ℝ) :
    Absolute (fun x => sin x*kernel p x) 1 (Ici 1) atTop ↔ 1 < p :=
  absolute_wave continuous_sin abs_sin_le_one p171_l33.1 p
abbrev AbsoluteSinePowerThreshold := example_3_4_13 -- 170:45-171:98

theorem p171_l91 (h : p ≤ 1) :
    Tendsto (area (fun x => |sin x*kernel p x|) 1) atTop atTop := by
  have H := local_cont ordConnected_Ici (continuous_sin.continuousOn.mul (rp_cont p))
  exact (p168_l10 (infEnd 1) (local_abs H) (Eventually.of_forall fun _ => abs_nonneg _)).mp
    (fun w => h.not_gt ((example_3_4_13 p).mp ⟨H,w⟩))
abbrev DivergentAbsoluteSinePowersEscapeUpwards := @p171_l91 -- 171:85-98

theorem example_3_4_14 (p : ℝ) :
    (Conv (fun x => sin x*kernel p x) 1 atTop ↔ 0 < p) ∧
    (Conditional (fun x => sin x*kernel p x) 1 (Ici 1) atTop ↔ 0 < p ∧ p ≤ 1) := by
  have C : Conv (fun x => sin x*kernel p x) 1 atTop ↔ 0 < p :=
    ⟨fun h => lt_of_not_ge fun z => nondecay continuous_sin sine_diverges p z h,
      bounded_periodic_power continuous_sin (F := fun x => -cos x)
        (fun x => by simpa using! (hasDerivAt_cos x).neg)
        (fun x => by simpa using abs_cos_le_one x) p⟩
  have H := local_cont ordConnected_Ici (continuous_sin.continuousOn.mul (rp_cont p))
  refine ⟨C,⟨fun t => ⟨C.mp t.2.1,le_of_not_gt (fun h =>
    t.2.2 ((example_3_4_13 p).mpr h).2)⟩,fun h =>
      ⟨H,C.mpr h.1,fun t => h.2.not_gt ((example_3_4_13 p).mp ⟨H,t⟩)⟩⟩⟩
abbrev ConditionalSinePowerRange := example_3_4_14 -- 172:26-63

theorem exercise_3_4_18_a (p : ℝ) :
    (Absolute (fun x => cos x*kernel p x) 1 (Ici 1) atTop ↔ 1 < p) ∧
    (Conditional (fun x => cos x*kernel p x) 1 (Ici 1) atTop ↔ 0 < p ∧ p ≤ 1) := by
  have h := absolute_wave continuous_cos abs_cos_le_one p171_l33.2 p
  have n : ¬ Conv cos 1 atTop := by
    rintro ⟨L,t⟩
    have K := example_3_4_5.1
    exact example_3_4_5.2.2.1 ⟨_,(t.const_add (area cos 0 1)).congr' (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using
        (K.split (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hx)).symm)⟩
  have H := local_cont ordConnected_Ici (continuous_cos.continuousOn.mul (rp_cont p))
  refine ⟨h,⟨fun z => ⟨lt_of_not_ge fun w => nondecay continuous_cos n p w z.2.1,
    le_of_not_gt fun w => z.2.2 (h.mpr w).2⟩,fun z =>
    ⟨H,bounded_periodic_power continuous_cos hasDerivAt_sin abs_sin_le_one p z.1,
      fun t => z.2.not_gt (h.mp ⟨H,t⟩)⟩⟩⟩
abbrev CosinePowerBothConvergenceClasses := exercise_3_4_18_a -- 178:21-29

theorem p172_l34 (p : ℝ) (x : ℝ) (hx : 1 ≤ x) :
    area (fun t => sin t*kernel p t) 1 x =
      cos 1-cos x*kernel p x-p*area (fun t => cos t*kernel (p+1) t) 1 x := by
  have s := lemma_5_2_7 hx continuous_sin.continuousOn
  have c := lemma_5_2_7 hx continuous_cos.continuousOn
  have i := (example_3_4_3 (p+1)).1 _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr hx) hx
  have d : DerivativesOn (fun t => -cos t) sin (Icc 1 x) :=
    fun t _ => by simpa using! (hasDerivAt_cos t).neg.hasDerivWithinAt (s := Icc 1 x)
  have w := theorem_3_3_15 (fun t ht => (rp_diff p _ ht.1).mono Icc_subset_Ici_self)
    d (i.scale (-p)).1 s
  rw [show (fun t => sin t*kernel p t) = (fun t => kernel p t*sin t) from
    funext fun _ => mul_comm _ _,w,
    show (fun t => -cos t*(-p*kernel (p+1) t)) = (fun t => p*(cos t*kernel (p+1) t))
      from funext fun _ => by ring,((c.mul i).scale p).2,show kernel p 1 = 1 by simp [kernel]]
  ring
abbrev SinePowerCutoffWithCosineRemainder := p172_l34 -- 172:34-45

theorem p172_l55 (e : 0 < p) :
    Absolute (fun t => cos t*kernel (p+1) t) 1 (Ici 1) atTop ∧
    ∃ L, HasTail (fun t => cos t*kernel (p+1) t) 1 L ∧
      HasTail (fun t => sin t*kernel p t) 1 (cos 1-p*L) := by
  have C := (exercise_3_4_18_a (p+1)).1.mpr (by linarith)
  obtain ⟨L,T⟩ := theorem_3_4_9 (infEnd 1) C
  have Z := bounded_zero (Eventually.of_forall abs_cos_le_one) (rp_zero e)
  refine ⟨C,L,⟨fun _ hx => C.1 _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr hx) hx,T⟩,
    fun _ hx => (lemma_5_2_7 hx continuous_sin.continuousOn).mul
      (lemma_5_2_7 hx (kernelContinuous _ zero_lt_one)),?_⟩
  have W := (Z.const_sub (cos 1)).sub (T.const_mul p)
  rw [sub_zero] at W
  exact W.congr' ((eventually_ge_atTop (1:ℝ)).mono fun x hx => (p172_l34 p x hx).symm)
abbrev ConvergentSineTailFromAbsoluteCosineMoment := @p172_l55 -- 172:46-62

end Trench.IntroductionToRealAnalysis.Chapter03
