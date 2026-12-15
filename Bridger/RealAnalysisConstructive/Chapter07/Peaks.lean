import Bridger.RealAnalysisConstructive.Chapter07.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04
variable {u : FS} {S : Set ℝ} {a b x : ℝ} {n : ℕ}

lemma compactUC {f : ℝ → ℝ} (h : ContinuousOn f (Icc a b)) : UC f (Icc a b) :=
  p156_l04.mpr (isCompact_Icc.uniformContinuousOn_of_continuous h)

lemma moving (h : U u (fun _ => 0) S) (t : ℕ → ℝ)
    (k : ∀ᶠ n in atTop, t n ∈ S) : Lim (fun n => u n (t n)) 0 := by
  apply Metric.tendsto_atTop.mpr
  intro e p
  obtain ⟨N,r⟩ := h _ (half_pos p)
  exact eventually_atTop.mp ((k.and (eventually_ge_atTop N)).mono fun n i => by
    rw [Real.dist_eq]; exact (r _ i.2 _ i.1).trans_lt (half_lt_self p))

def endSpike (x : ℝ) := if x = 1 then (1:ℝ) else 0

theorem example_7_1_17 :
    (∀ n : ℕ, UC (fun x => x^n) (Icc 0 1)) ∧ PW (fun n x => x^n) endSpike (Icc 0 1) ∧
    ¬U (fun n x => x^n) (fun _ => 0) (Ico 0 1) ∧ ¬UC endSpike (Icc 0 1) := by
  have c (n : ℕ) : UC (fun x => x^n) (Icc 0 1) := compactUC (by fun_prop)
  have l : PW (fun n x => x^n) endSpike (Icc 0 1) := by
    intro x i; unfold endSpike; split
    · subst x; simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
    · exact example_7_1_3.1 x ⟨i.1,lt_of_le_of_ne i.2 (by assumption)⟩
  have d := example_4_2_10_right (by norm_num : (0:ℝ)<1)
  refine ⟨c,l,fun h => ?_,fun k => ?_⟩
  · have t := proposition_7_1_16 d h c (constantUC 0 _) (fun _ _ _ => rfl) (fun _ _ => rfl)
    simpa [endSpike] using tendsto_nhds_unique (point t 1 (by simp)) (l 1 (by simp))
  obtain ⟨s,r,w⟩ := proposition_4_2_8_12 d 1 (by simp)
  have z := ((p156_l04.mp k).continuousOn 1 (show (1:ℝ) ∈ Icc 0 1 by simp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨w,Eventually.of_forall fun n => d.1 (r n)⟩)
  have t := tendsto_nhds_unique z (tendsto_const_nhds (x := (0:ℝ)) |>.congr
    fun n => (show 0 = endSpike (s n) by simp [endSpike,(r n).2.ne]))
  simp [endSpike] at t

abbrev p240_l38 := example_7_1_17

theorem p244_l51 (p : 0 ≤ b) (q : b < 1) :
    (∀ m n : ℕ, m ≤ n → ∀ x ∈ Icc (0:ℝ) 1, x^n ≤ x^m) ∧
    U (fun n x => x^n) (fun _ => 0) (Icc 0 b) :=
  ⟨fun _ _ j _ i => pow_le_pow_of_le_one i.1 i.2 j,
    envelope (tendsto_pow_atTop_nhds_zero_of_lt_one p q) (Eventually.of_forall fun n x i => by
      rw [sub_zero,abs_of_nonneg (pow_nonneg i.1 _)]; exact pow_le_pow_left₀ i.1 i.2 _)⟩

def clipSin (x : ℝ) := if x < -1 then (-1:ℝ) else if x ≤ 1 then sin (x*(π/2)) else 1
def layer (n : ℕ) (x : ℝ) := clipSin (n*x)

lemma paste {f g : ℝ → ℝ} (p : f a = g a) (l : HasDerivAt f b a) (r : HasDerivAt g b a) :
    HasDerivAt (fun x => if x < a then f x else g x) b a := by
  rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := a)]
  exact (l.hasDerivWithinAt.congr (fun y i => by rcases (mem_Iic.mp i).lt_or_eq with t|rfl <;> simp [*,p])
    (by simp [p])).union (r.hasDerivWithinAt.congr
      (fun y i => by simp [not_lt.mpr (mem_Ici.mp i)]) (by simp))

theorem example_7_1_18_smooth (n : ℕ) : Differentiable ℝ (layer n) := by
  let g := fun x : ℝ => sin (x*(π/2))
  let f := fun x : ℝ => if x < 1 then g x else 1
  have G (x) := ((hasDerivAt_id' x).mul_const (π/2)).sin
  have F : Differentiable ℝ f := by
    intro x
    rcases lt_trichotomy x 1 with i|rfl|i
    · exact (G x).differentiableAt.congr_of_eventuallyEq ((gt_mem_nhds i).mono
        fun _ h => if_pos h)
    · exact (paste (f := g) (g := fun _ => 1) (a := 1) (by simp [g])
        (by simpa [g] using G 1) (hasDerivAt_const _ _)).differentiableAt
    exact (differentiableAt_const (1:ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds i).mono fun _ h => if_neg (not_lt.mpr h.le))
  have C : Differentiable ℝ clipSin := by
    have e : clipSin = fun x => if x < -1 then -1 else f x := by
      ext x; unfold clipSin f g
      by_cases h : x < -1
      · simp [h]
      rcases lt_trichotomy x 1 with i|rfl|i
      · simp [h,i,i.le]
      · simp
      · simp [h,not_lt.mpr i.le,not_le.mpr i]
    rw [e]; intro x
    rcases lt_trichotomy x (-1) with i|rfl|i
    · exact (differentiableAt_const (-1:ℝ)).congr_of_eventuallyEq
        ((gt_mem_nhds i).mono fun _ h => if_pos h)
    · apply HasDerivAt.differentiableAt (f' := 0)
      exact paste (f := fun _ => -1) (g := f) (by norm_num [f,g,sin_neg])
        (hasDerivAt_const _ _) ((show HasDerivAt g 0 (-1) by simpa [g] using G (-1)).congr_of_eventuallyEq
          ((gt_mem_nhds (by norm_num : (-1:ℝ)<1)).mono fun _ h => if_pos h))
    exact (F x).congr_of_eventuallyEq ((lt_mem_nhds i).mono fun _ h => if_neg (not_lt.mpr h.le))
  exact C.comp (by fun_prop : Differentiable ℝ (fun x : ℝ => n*x))

theorem example_7_1_18_counterexample : (0:ℝ) < 1 ∧ ∀ n, layer n 0 ≠ -1 :=
  ⟨one_pos,fun _ => by norm_num [layer,clipSin]⟩

def signCut (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

theorem example_7_1_18_corrected :
    (∀ (n : ℕ) (x : ℝ), (1:ℝ) < n*|x| → layer n x = signCut x) ∧ PW layer signCut univ ∧
    ¬ContinuousAt signCut 0 := by
  have t (n : ℕ) (x : ℝ) (p : 1 < n*|x|) : layer n x = signCut x := by
    rcases lt_trichotomy x 0 with i|rfl|i
    · rw [abs_of_neg i] at p; simp [signCut,layer,clipSin,i,show n*x < -1 by linarith]
    · norm_num at p
    rw [abs_of_pos i] at p
    simp [signCut,layer,clipSin,not_lt.mpr i.le,i,show ¬n*x < -1 by linarith,not_le.mpr p]
  refine ⟨t,fun x _ => tendsto_const_nhds.congr' ?_,fun h => ?_⟩
  · by_cases z : x = 0
    · simp [z,layer,clipSin,signCut]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/|x|))] with n l
    exact (t n x ((div_lt_iff₀ (abs_pos.mpr z)).mp l)).symm
  have A := tendsto_nhds_unique (h.tendsto.comp p133_l119.1)
    (tendsto_const_nhds (x := (1:ℝ)) |>.congr fun n => by
      have q : 0 < harm n := by unfold harm; positivity
      simp [signCut,q,not_lt.mpr q.le])
  norm_num [signCut] at A

def bell (n : ℕ) (x : ℝ) := 1/(1+(n*x-1)^2)
def tooth (n : ℕ) (x : ℝ) := x^2/(x^2+(n*x-1)^2)

lemma escaping {c x : ℝ} (p : 0 < x) :
    Tendsto (fun n : ℕ => c+((n:ℝ)*x-1)^2) atTop atTop :=
  tendsto_atTop_add_const_left _ c (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp
    (tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.atTop_mul_const p)))

theorem exercise_7_1_3_hint : PW bell (fun x => if x = 0 then 1/2 else 0) (Icc 0 1) := by
  intro x i
  rcases i.1.eq_or_lt with z|p
  · subst x; norm_num [bell,Lim]
  simp only [if_neg p.ne']; exact tendsto_const_nhds.div_atTop (escaping p)

theorem exercise_7_1_3 :
    (∀ n, UC (bell n) (Icc 0 1)) ∧ ¬U bell (fun x => if x = 0 then 1/2 else 0) (Icc 0 1) := by
  have c (n) : UC (bell n) (Icc 0 1) :=
    compactUC (continuousOn_const.div (by fun_prop) (fun _ _ => by positivity))
  refine ⟨c,p244_l36 c ?_⟩
  intro h
  obtain ⟨d,p,t⟩ := h (1/4) (by norm_num)
  let x := min (d/2) 1
  have q : 0 < x := lt_min (half_pos p) one_pos
  have r := t x ⟨q.le,min_le_right _ _⟩ 0 (by simp)
    (by rw [sub_zero,abs_of_pos q]; exact (min_le_left _ _).trans_lt (half_lt_self p))
  norm_num [q.ne'] at r

theorem exercise_7_1_5_a : PW tooth (fun _ => 0) (Icc 0 1) ∧
    (∀ n x, tooth n x ≤ 1) ∧ ¬U tooth (fun _ => 0) (Icc 0 1) := by
  refine ⟨fun x i => ?_,fun n x => ?_,fun h => ?_⟩
  · rcases i.1.eq_or_lt with z|p
    · subst x; simp [tooth,Lim]
    exact tendsto_const_nhds.div_atTop (escaping p)
  · unfold tooth; by_cases z : x = 0
    · simp [z]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨N,t⟩ := h (1/2) (by norm_num)
  have a := t (N+1) (by omega) (harm N) ⟨by unfold harm; positivity,
    (div_le_one (by positivity)).mpr (by simp)⟩
  have p : 0 < (N:ℝ)+1 := by positivity
  norm_num [tooth,harm,mul_one_div,mul_inv_cancel₀ p.ne',div_self p.ne',div_self (by positivity : (1/((N:ℝ)+1))^2 ≠ 0)] at a
  rw [inv_mul_cancel₀ (pow_ne_zero _ p.ne')] at a
  norm_num at a

def peak (n k : ℕ) := (n:ℝ)/(n+k:ℝ)
def hump (n k : ℕ) (x : ℝ) := x^n*(1-x)^k

theorem exercise_7_1_5_hint (n k : ℕ) (p : 0 < n) (q : 0 < k) :
    peak n k ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc (0:ℝ) 1, hump n k x ≤ hump n k (peak n k) := by
  have i : peak n k ∈ Icc (0:ℝ) 1 := ⟨by unfold peak; positivity,
    (div_le_one (by positivity)).mpr (by simp)⟩
  have d (x : ℝ) : HasDerivAt (hump n k)
      (x^(n-1)*(1-x)^(k-1)*(n-(n+k:ℝ)*x)) x := by
    apply (((hasDerivAt_id' x).pow n).mul (((hasDerivAt_id' x).const_sub 1).pow k)).congr_deriv
    simp only [Pi.pow_apply]
    rw [show x^n = x^(n-1)*x by rw [← pow_succ,Nat.sub_add_cancel p],
      show (1-x)^k = (1-x)^(k-1)*(1-x) by rw [← pow_succ,Nat.sub_add_cancel q]]; ring
  refine ⟨i,fun x j => ?_⟩
  have C : Continuous (hump n k) := continuous_iff_continuousAt.mpr fun y => (d y).continuousAt
  rcases le_total x (peak n k) with l|l
  · rcases l.eq_or_lt with z|z
    · rw [z]
    obtain ⟨y,r,t⟩ := exists_hasDerivAt_eq_slope (hump n k) _ z C.continuousOn (fun y _ => d y)
    have A := j.1.trans r.1.le; have B := sub_nonneg.mpr (r.2.le.trans i.2)
    have D := sub_nonneg.mpr (show (n+k:ℝ)*y ≤ n by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp r.2.le)
    apply sub_nonneg.mp
    simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr (r.1.trans r.2))).mp (show 0 ≤ _ by rw [← t]; positivity)
  rcases l.eq_or_lt with z|z
  · rw [z]
  obtain ⟨y,r,t⟩ := exists_hasDerivAt_eq_slope (hump n k) _ z C.continuousOn (fun y _ => d y)
  have A := i.1.trans r.1.le; have B := sub_nonneg.mpr (r.2.le.trans j.2)
  have D := sub_nonpos.mpr (show (n:ℝ) ≤ (n+k:ℝ)*y by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp r.1.le)
  apply sub_nonpos.mp
  simpa only [zero_mul] using (div_le_iff₀ (sub_pos.mpr z)).mp (show _ ≤ 0 by rw [← t]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) D)

lemma humpBound (n k : ℕ) (p : 0 < n) (q : 0 < k) (i : x ∈ Icc (0:ℝ) 1) :
    |hump n k x| ≤ ((k:ℝ)/n)^k := by
  have a := i.1; have b := sub_nonneg.mpr i.2
  rw [abs_of_nonneg (show 0 ≤ hump n k x by unfold hump; positivity)]
  obtain ⟨r,w⟩ := exercise_7_1_5_hint n k p q
  apply (w _ i).trans
  apply (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr r.2) k)
    (pow_le_one₀ r.1 r.2)).trans
  apply pow_le_pow_left₀ (sub_nonneg.mpr r.2)
  rw [show 1-peak n k = k/(n+k:ℝ) by unfold peak; field_simp; ring]
  gcongr; simp

theorem exercise_7_1_5_b : U (hump · 1) (fun _ => 0) (Icc 0 1) :=
  envelope tendsto_one_div_atTop_nhds_zero_nat ((eventually_gt_atTop 0).mono
    fun n p x i => by simpa using humpBound n 1 p one_pos i)

theorem exercise_7_1_5_c_hint :
    Lim (fun n => n*hump n 1 (peak n 1)) (1/exp 1) := by
  have h := (exercise_3_2_6 1).inv₀ (exp_pos _).ne'
  have k : Lim (fun n => peak n 1) 1 := by
    convert (tendsto_const_nhds (x := (1:ℝ))).sub p133_l119.1 using 1
    · ext n; unfold peak harm; push_cast; field_simp; ring
    norm_num
  rw [one_div,← mul_one (exp 1)⁻¹]
  apply (h.mul k).congr'
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [← inv_pow,show (1+1/(n:ℝ))⁻¹ = peak n 1 by unfold peak; push_cast; field_simp]
  unfold hump peak; push_cast; field_simp; ring

theorem exercise_7_1_5_c :
    PW (fun n x => n*hump n 1 x) (fun _ => 0) (Icc 0 1) ∧
    ¬U (fun n x => n*hump n 1 x) (fun _ => 0) (Icc 0 1) := by
  constructor
  · intro x i
    rcases i.2.eq_or_lt with z|p
    · subst x; simp [hump,Lim]
    simpa [hump,mul_assoc] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 i.1 p).mul_const (1-x)
  intro h
  have l := moving h (peak · 1) ((eventually_gt_atTop 0).mono
    fun n p => (exercise_7_1_5_hint n 1 p one_pos).1)
  exact (by positivity : 0 < 1/exp 1).ne (tendsto_nhds_unique l exercise_7_1_5_c_hint)

theorem exercise_7_1_5_d :
    U (fun n x => (n:ℝ)^3*hump n 4 x) (fun _ => 0) (Icc 0 1) := by
  apply envelope (show Lim (fun n => 256*(1/(n:ℝ))) 0 by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 256)
  filter_upwards [eventually_gt_atTop 0] with n p x i
  rw [sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
  apply (mul_le_mul_of_nonneg_left (humpBound n 4 p (by decide) i) (by positivity : 0 ≤ (n:ℝ)^3)).trans
  push_cast; field_simp; norm_num

theorem exercise_7_1_5_e :
    U (fun n x => n*x^2/(1+n*x)) id (Icc 0 1) := by
  apply envelope p133_l119.1
  refine Eventually.of_forall fun n x i => ?_
  have p := i.1
  change |(n:ℝ)*x^2/(1+n*x)-x| ≤ harm n
  rw [show (n:ℝ)*x^2/(1+n*x)-x = -(x/(1+n*x)) by field_simp; ring,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ x/(1+n*x)),harm,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [i.2]

theorem exercise_7_1_5_f :
    let v : FS := fun n x => 1/(1+x^n)
    let g := fun x : ℝ => if x = 1 then (1:ℝ)/2 else 1
    PW v g (Icc 0 1) ∧ ¬U v g (Icc 0 1) := by
  intro v g
  have t : PW v g (Icc 0 1) := by
    intro x i
    rcases i.2.eq_or_lt with z|p
    · subst x; norm_num [v,g,Lim]
    change Tendsto (fun n => 1/(1+x^n)) atTop (𝓝 (g x))
    simp only [g,if_neg p.ne,one_div]
    simpa using ((example_7_1_3.1 x ⟨i.1,p⟩).const_add 1).inv₀ (by norm_num : (1:ℝ)+0 ≠ 0)
  refine ⟨t,fun h => example_7_1_17.2.2.2 ?_⟩
  have q := theorem_7_1_13 h fun n => compactUC
    (continuousOn_const.div (by fun_prop) fun x i => by have := i.1; positivity)
  apply replaceUC (exercise_4_1_2_difference (constantUC 2 _) (proposition_4_1_11_2 q 2))
  intro x _; by_cases h : x = 1 <;> norm_num [endSpike,g,h]

def ripple (n : ℕ) (x : ℝ) := cos x ^ n * (1-cos x ^ n)

theorem exercise_7_1_6_hint (n : ℕ) (p : 0 < n) :
    ∃ x ∈ Icc (0:ℝ) (π/2), ripple n x = 1/4 ∧ ∀ y, ripple n y ≤ 1/4 := by
  obtain ⟨x,i,t⟩ := intermediate_value_Icc' (a := 0) (b := π/2) (f := fun x => cos x^n)
    (by positivity) (by fun_prop) (show (1:ℝ)/2 ∈ Icc _ _ by norm_num [p.ne'])
  dsimp only at t
  exact ⟨x,i,by unfold ripple; rw [t]; norm_num,fun y => by
    unfold ripple; nlinarith [sq_nonneg (cos y^n-1/2)]⟩

theorem exercise_7_1_6 : PW ripple (fun _ => 0) (Icc 0 (π/2)) ∧
    ¬U ripple (fun _ => 0) (Icc 0 (π/2)) := by
  constructor
  · intro x i
    rcases i.1.eq_or_lt with z|p
    · subst x; simp [ripple,Lim]
    have l := tendsto_pow_atTop_nhds_zero_of_lt_one
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],i.2⟩)
      ((cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl i.2 p).trans_eq cos_zero)
    simpa [ripple] using l.mul (l.const_sub 1)
  intro h
  obtain ⟨N,t⟩ := h (1/8) (by norm_num)
  obtain ⟨x,i,l,_⟩ := exercise_7_1_6_hint (N+1) (by omega)
  have := t _ (Nat.le_succ N) x i; norm_num [l] at this

theorem exercise_7_1_6_short : U ripple (fun _ => 0) (Icc (π/4) (π/2)) := by
  apply envelope (tendsto_pow_atTop_nhds_zero_of_lt_one
    (cos_nonneg_of_mem_Icc (show π/4 ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos]))
    ((cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [pi_pos])
      (by positivity : 0 < π/4)).trans_eq cos_zero))
  refine Eventually.of_forall fun n x i => ?_
  have c := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,i.1],i.2⟩
  have b := pow_nonneg c n
  rw [ripple,sub_zero,abs_of_nonneg (mul_nonneg b
    (sub_nonneg.mpr (pow_le_one₀ c (cos_le_one _))))]
  exact (mul_le_of_le_one_right b (by linarith)).trans
    (pow_le_pow_left₀ c (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [i.2,pi_pos]) i.1) _)

abbrev EndpointPower := @example_7_1_17
abbrev PointwiseIsInsufficient := @p240_l38
abbrev DescendingGraphs := @p244_l51
abbrev SmoothLayer := @example_7_1_18_smooth
abbrev WrongCut := @example_7_1_18_counterexample
abbrev LayerLimit := @example_7_1_18_corrected
abbrev BellHint := @exercise_7_1_3_hint
abbrev MovingBell := @exercise_7_1_3
abbrev MovingTooth := @exercise_7_1_5_a
abbrev PeakHint := @exercise_7_1_5_hint
abbrev FirstHump := @exercise_7_1_5_b
abbrev EulerPeak := @exercise_7_1_5_c_hint
abbrev ScaledHump := @exercise_7_1_5_c
abbrev FourthHump := @exercise_7_1_5_d
abbrev RationalRowUniform := @exercise_7_1_5_e
abbrev ReciprocalEndpoint := @exercise_7_1_5_f
abbrev CosinePeak := @exercise_7_1_6_hint
abbrev CosineFull := @exercise_7_1_6
abbrev CosineRestricted := @exercise_7_1_6_short

end
end Bridger.RealAnalysisConstructive.Chapter07
