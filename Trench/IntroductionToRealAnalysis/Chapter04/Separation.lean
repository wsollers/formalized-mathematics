import Trench.IntroductionToRealAnalysis.Chapter04.LocalLimits

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real RealSequences PowerFunctions
open scoped Topology
variable {S : Set ℝ}

lemma fromBelow (N : ℕ) {d : ℝ} (p : 0 < d) (q : d < 1/(4*idx N)) :
    ∃ n ≥ N, 1/4 ≤ (n:ℝ)*d ∧ (n:ℝ)*d ≤ 1/2 := by
  let n := ⌈1/(4*d)⌉₊
  have h := idxPos N
  have t := (lt_div_iff₀ (by positivity : 0 < 4*idx N)).mp q
  have b := (div_le_iff₀ (by positivity : 0 < 4*d)).mp (Nat.le_ceil (1/(4*d)))
  have c := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/(4*d))
  have e := (lt_div_iff₀ (by positivity : 0 < 4*d)).mp
    (show (n:ℝ)-1 < 1/(4*d) from sub_lt_iff_lt_add.mpr c)
  unfold idx at t
  change 1 ≤ (n:ℝ)*(4*d) at b
  refine ⟨n,?_,by nlinarith,by nlinarith [mul_nonneg (show 0 ≤ d by positivity) (Nat.cast_nonneg (α := ℝ) N)]⟩
  apply (Nat.cast_le (α := ℝ)).mp
  exact le_of_mul_le_mul_right (by nlinarith) p

-- @264:56-59 WeightedPowersRequireEndpointGaps
theorem exercise_4_4_7_b :
    UC (fun n x => (n:ℝ)*x^n*(1-x^2)) (fun _ => 0) S ↔
      ∃ r ∈ Ioo (0:ℝ) 1, ∀ x ∈ S, |x| ≤ r ∨ |x| = 1 := by
  refine ⟨fun u => ?_,fun ⟨_,h,k⟩ => answer_4_4_7_b h.1 h.2 k⟩
  obtain ⟨N,k⟩ := uniformlyEps.mp u (1/8) (by norm_num)
  have t : 0 < 1/(4*idx N) := by unfold idx; positivity
  have v : 1/(4*idx N) < 1 := by
    rw [div_lt_iff₀ (by unfold idx; positivity)]; unfold idx; linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨1-1/(4*idx N),⟨by linarith,by linarith⟩,fun x hx => ?_⟩
  have e := (exercise_4_4_1_b x).1.mp ⟨_,u.tendsto_at hx⟩
  by_contra! h
  have a := sub_pos.mpr (lt_of_le_of_ne e h.2)
  obtain ⟨n,hn,b,c⟩ := fromBelow N a (by linarith [h.1])
  have z : 1/2 ≤ |x|^n := by
    have w := one_add_mul_le_pow (show -2 ≤ |x|-1 by linarith [abs_nonneg x]) n
    rw [add_sub_cancel] at w; nlinarith
  have g := k n hn x hx
  rw [sub_zero,abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),
    mul_right_comm] at g
  have f : (1/4:ℝ) ≤ n*|1-x^2| := b.trans (mul_le_mul_of_nonneg_left
    (le_trans (by nlinarith [sq_abs x,abs_nonneg x] : 1-|x| ≤ 1-x^2) (le_abs_self _))
    (Nat.cast_nonneg _))
  nlinarith [mul_le_mul f z (by norm_num) (by positivity)]

lemma midPower (N : ℕ) {a : ℝ} (p : 1-1/(4*idx N) < a) (q : a < 1) :
    ∃ n ≥ N, (1:ℝ)/4 ≤ a^(2*n) ∧ a^(2*n) ≤ 1/2 := by
  have e : 1/(4*idx N) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (by unfold idx; linarith [Nat.cast_nonneg (α := ℝ) N])
  have v : 0 < a := by linarith
  have z : 1/2 < a^(2*N) := by
    have h := one_add_mul_le_pow (show -2 ≤ a-1 by linarith) (2*N)
    rw [add_sub_cancel] at h
    have l := (lt_div_iff₀ (by unfold idx; positivity : 0 < 4*idx N)).mp
      (show 1-a < 1/(4*idx N) by linarith)
    unfold idx at l; push_cast at h; nlinarith
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) (by nlinarith : a^2 < 1)
  have w : ∃ n : ℕ, a^(2*n) ≤ 1/2 := by
    simp_rw [pow_mul]
    exact (t.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  let n := Nat.find w
  have b : a^(2*n) ≤ 1/2 := Nat.find_spec w
  have c : N < n := lt_of_not_ge fun d =>
    z.not_ge ((pow_le_pow_of_le_one v.le q.le (by omega : 2*n ≤ 2*N)).trans b)
  have j : 1/2 < a^(2*(n-1)) := lt_of_not_ge (Nat.find_min w (by change n-1 < n; omega))
  refine ⟨n,c.le,?_,b⟩
  rw [show 2*n = 2*(n-1)+2 by omega,pow_add]
  nlinarith [mul_le_mul j.le (show 1/2 ≤ a^2 by nlinarith) (by norm_num) (by positivity)]

lemma gapRadius (N : ℕ) : 1-1/(4*idx N) ∈ Ioo (0:ℝ) 1 := by
  have h := idxPos N
  have k : 1/(4*idx N) < 1 := by
    rw [div_lt_iff₀ (by positivity)]; unfold idx; linarith [Nat.cast_nonneg (α := ℝ) N]
  exact ⟨sub_pos.mpr k,sub_lt_self _ (by positivity)⟩

-- @264:56-59 PowerDifferencesRequireEndpointGaps
theorem exercise_4_4_7_c :
    UC (fun n x => x^n*(1-x^n)) (fun _ => 0) S ↔
      ∃ r ∈ Ioo (0:ℝ) 1, ∀ x ∈ S, |x| ≤ r ∨ x = 1 := by
  refine ⟨fun u => ?_,fun ⟨_,h,k⟩ => answer_4_4_7_c h.1 h.2 k⟩
  obtain ⟨N,k⟩ := uniformlyEps.mp u (1/8) (by norm_num)
  refine ⟨_,gapRadius N,fun x hx => ?_⟩
  have e := (exercise_4_4_1_c x).1.mp ⟨_,u.tendsto_at hx⟩
  by_contra! h
  obtain ⟨n,hn,b,c⟩ := midPower N h.1 (abs_lt.mpr ⟨e.1,lt_of_le_of_ne e.2 h.2⟩)
  have w := (abs_lt.mp (k (2*n) (by omega) x hx)).2
  rw [show x^(2*n) = |x|^(2*n) by rw [pow_mul,pow_mul,sq_abs]] at w
  nlinarith

-- @264:56-59 SaturatedPowersRequireTwoSidedGaps
theorem exercise_4_4_7_e :
    UC (fun n x => (1+x^n)/(1+x^(2*n))) (fun x => if |x| ≤ 1 then 1 else 0) S ↔
      ∃ r ∈ Ioo (0:ℝ) 1, ∀ x ∈ S, |x| ≤ r ∨ 1/r ≤ |x| ∨ x = 1 := by
  refine ⟨fun u => ?_,fun ⟨_,h,k⟩ => answer_4_4_7_e h.1 h.2 k⟩
  obtain ⟨N,k⟩ := uniformlyEps.mp u (1/16) (by norm_num)
  refine ⟨_,gapRadius N,fun x hx => ?_⟩
  have e := (exercise_4_4_1_e x).1.mp ⟨_,u.tendsto_at hx⟩
  by_contra! h
  have t (n : ℕ) (hn : N ≤ n) := (abs_lt.mp (k (2*n) (by omega) x hx)).2
  have z (n : ℕ) : x^(2*n) = |x|^(2*n) := by rw [pow_mul,pow_mul,sq_abs]
  rcases lt_trichotomy |x| 1 with p|p|p
  · obtain ⟨n,hn,a,b⟩ := midPower N h.1 p
    have w := t n hn
    rw [if_pos p.le,pow_mul' x 2 (2*n),z n,div_sub_one (by positivity),
      div_lt_iff₀ (by positivity)] at w
    nlinarith
  · exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp p |>.elim h.2.2 e
  have q := one_pos.trans p
  have v : 1-1/(4*idx N) < |x|⁻¹ := by
    rw [← one_div,lt_div_iff₀ q,mul_comm]
    exact (lt_div_iff₀ (gapRadius N).1).mp h.2.1
  obtain ⟨n,hn,a,b⟩ := midPower N v (inv_lt_one_of_one_lt₀ p)
  have w := t n hn
  rw [if_neg p.not_ge,sub_zero,pow_mul' x 2 (2*n),z n,div_lt_iff₀ (by positivity)] at w
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)] at a
  nlinarith [pow_pos q (2*n)]

-- @264:56-59 ScaledCosineRequiresBoundedDomain
theorem exercise_4_4_7_g :
    UC (fun n x => (n:ℝ)^2*(1-cos (x/n))) (fun x => x^2/2) S ↔
      ∃ r : ℝ, ∀ x ∈ S, |x| ≤ r := by
  refine ⟨fun u => ?_,answer_4_4_7_g⟩
  obtain ⟨N,t⟩ := uniformlyEps.mp u 1 one_pos
  refine ⟨2*(N:ℝ)+2,fun x hx => ?_⟩
  have h := (abs_lt.mp (t N le_rfl x hx)).1
  have v := mul_le_mul_of_nonneg_left (show 1-cos (x/N) ≤ 2 by linarith [neg_one_le_cos (x/N)])
    (sq_nonneg (N:ℝ))
  nlinarith [sq_abs x,abs_nonneg x,Nat.cast_nonneg (α := ℝ) N]

-- @264:56-59 MovingGaussianRequiresIsolatedOrigin
theorem exercise_4_4_7_h :
    UC (fun n x => n*x*exp (-(n:ℝ)*x^2)) (fun _ => 0) S ↔
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, x = 0 ∨ r ≤ |x| := by
  refine ⟨fun u => ?_,fun ⟨_,p,k⟩ => answer_4_4_7_h p k⟩
  obtain ⟨N,t⟩ := uniformlyEps.mp u (1/4*exp (-1)) (by positivity)
  refine ⟨1/(4*idx N),by unfold idx; positivity,fun x hx => ?_⟩
  by_contra! h
  obtain ⟨n,e,a,b⟩ := fromBelow N (abs_pos.mpr h.1) h.2
  have w : |x| ≤ 1 := h.2.le.trans (by linarith [(gapRadius N).1])
  have k : -1 ≤ -(n:ℝ)*x^2 := by
    nlinarith [sq_abs x,mul_le_mul_of_nonneg_left w (show 0 ≤ n*|x| by positivity)]
  have d := t n e x hx
  rw [sub_zero,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (exp_pos _)] at d
  exact d.not_ge (mul_le_mul a (exp_le_exp.mpr k) (exp_pos _).le (by positivity))

-- @264:56-59 ShiftedQuadraticRequiresBoundedDomain
theorem exercise_4_4_7_i :
    UC (fun n x => (x+n)^2/(x^2+(n:ℝ)^2)) (fun _ => 1) S ↔
      ∃ r : ℝ, ∀ x ∈ S, |x| ≤ r := by
  refine ⟨fun u => ?_,answer_4_4_7_i⟩
  obtain ⟨N,k⟩ := uniformlyEps.mp u (1/2) (by norm_num)
  refine ⟨idx N,fun x hx => le_of_not_gt fun t => ?_⟩
  let n := ⌈|x|⌉₊
  have p : |x| ≤ (n:ℝ) := Nat.le_ceil _
  have q : (n:ℝ) < |x|+1 := Nat.ceil_lt_add_one (abs_nonneg _)
  unfold idx at t
  have h : N ≤ n := by exact_mod_cast (by linarith : (N:ℝ) ≤ n)
  have j : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have z : 0 < x^2+(n:ℝ)^2 := by positivity
  have d := k n h x hx
  rw [div_sub_one z.ne',show (x+n)^2-(x^2+(n:ℝ)^2) = 2*x*n by ring,
    abs_div,abs_mul,abs_mul,abs_of_pos j,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos z,div_lt_iff₀ z] at d
  nlinarith [sq_abs x,sq_nonneg ((n:ℝ)-|x|),Nat.cast_nonneg (α := ℝ) N,
    mul_nonneg (sub_nonneg.mpr p) (abs_nonneg x)]

lemma tiltGap (x y : ℝ) (p : 1/8 ≤ |y|) (q : |y| ≤ 1/2)
    (k : |sin (x+2*y)-sin x| < sin (1/8)^2) : |cos (x+y)| < sin (1/8)/2 := by
  have e : sin (1/8) ≤ |sin y| := by
    have w := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (show |y| ≤ π/2 by linarith [pi_gt_three]) p
    rcases le_total 0 y with a|a
    · rw [abs_of_nonneg a] at w; exact w.trans (le_abs_self _)
    rw [abs_of_nonpos a,sin_neg] at w; exact w.trans (neg_le_abs _)
  have j : 0 < sin (1/8) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  have d : sin (x+2*y)-sin x = 2*cos (x+y)*sin y := by
    nth_rw 1 [show x+2*y = x+y+y by ring,sin_add]
    rw [show sin x = sin (x+y)*cos y-cos (x+y)*sin y by rw [← sin_sub,add_sub_cancel_right]]
    ring
  rw [d,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at k
  by_contra! h
  nlinarith [mul_le_mul h e j.le (abs_nonneg _)]

-- @264:56-59 TiltedSineRequiresBoundedDomain
theorem exercise_4_4_7_d :
    UC (fun n x => sin ((1+1/(n:ℝ))*x)) sin S ↔ ∃ r : ℝ, ∀ x ∈ S, |x| ≤ r := by
  refine ⟨fun u => ?_,answer_4_4_7_d⟩
  have j : 0 < sin (1/8) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  obtain ⟨N,k⟩ := uniformlyEps.mp u (sin (1/8)^2) (by positivity)
  refine ⟨idx N,fun x hx => le_of_not_gt fun t => ?_⟩
  let n := ⌈|x|⌉₊
  have p : |x| ≤ (n:ℝ) := Nat.le_ceil _
  have q : (n:ℝ) < |x|+1 := Nat.ceil_lt_add_one (abs_nonneg _)
  unfold idx at t
  have h : N ≤ n := by exact_mod_cast (by linarith : (N:ℝ) ≤ n)
  have z : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  let y := x/(4*n)
  have a : 1/8 ≤ |y| := by
    rw [show y = x/(4*n) from rfl,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)*n),
      le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have b : |y| ≤ 1/4 := by
    rw [show y = x/(4*n) from rfl,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)*n),
      div_le_iff₀ (by positivity)]
    linarith
  have f := k n h x hx
  have g := k (2*n) (by omega) x hx
  rw [show (1+1/(n:ℝ))*x = x+2*(2*y) by unfold y; ring] at f
  rw [show (1+1/(↑(2*n:ℕ):ℝ))*x = x+2*y by push_cast; unfold y; ring] at g
  have w := tiltGap x y a (by linarith) g
  have v := tiltGap x (2*y) (by rw [abs_mul,abs_of_pos zero_lt_two]; linarith)
    (by rw [abs_mul,abs_of_pos zero_lt_two]; linarith) f
  have l : sin (1/8) ≤ |sin y| := by
    have m := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (show |y| ≤ π/2 by linarith [pi_gt_three]) a
    rcases le_total 0 y with i|i
    · rw [abs_of_nonneg i] at m; exact m.trans (le_abs_self _)
    rw [abs_of_nonpos i,sin_neg] at m; exact m.trans (neg_le_abs _)
  have r : sin y = sin (x+2*y)*cos (x+y)-cos (x+2*y)*sin (x+y) := by
    rw [← sin_sub,show x+2*y-(x+y) = y by ring]
  rw [r] at l
  have m := l.trans (abs_sub _ _)
  rw [abs_mul,abs_mul] at m
  linarith [mul_le_of_le_one_left (abs_nonneg (cos (x+y))) (abs_sin_le_one (x+2*y)),
    mul_le_of_le_one_right (abs_nonneg (cos (x+2*y))) (abs_sin_le_one (x+y))]

-- @566:17-17 ClosedSymmetricCoresLosePowerUniformityOnUnion
theorem answer_4_4_6_c :
    let T := fun k : ℕ => {x : ℝ | |x| ≤ k/idx k}
    (∀ k, UC (fun n x => x^n) (fun _ => 0) (T k)) ∧
      ¬ UC (fun n x => x^n) (fun _ => 0) (⋃ k, T k) := by
  intro T
  have e (k : ℕ) : k/idx k < 1 := by
    rw [div_lt_iff₀ (idxPos _),one_mul]; unfold idx; linarith
  constructor
  · intro k
    apply smallOn (tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold idx; positivity) (e k))
    filter_upwards with n x hx
    rw [sub_zero,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx n
  intro u
  obtain ⟨n,b⟩ := uniformlyEps.mp u (1/2) (by norm_num)
  have h : Lim (fun k => (k/idx k)^n) 1 := by
    have l := (reciprocalZero.const_sub 1).pow n
    rw [sub_zero,one_pow] at l
    refine l.congr' (Eventually.of_forall fun i => ?_)
    unfold reciprocal idx; congr 1; field_simp; ring
  obtain ⟨k,hk⟩ := (h.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  have v := b n le_rfl (k/idx k) (mem_iUnion.mpr ⟨k,by
    change |(k:ℝ)/idx k| ≤ k/idx k; rw [abs_of_nonneg (by unfold idx; positivity)]⟩)
  exact hk.not_ge (by simpa using (abs_lt.mp v).2.le)

abbrev WeightedPowersRequireEndpointGaps := @exercise_4_4_7_b -- 264:56-59
abbrev PowerDifferencesRequireEndpointGaps := @exercise_4_4_7_c -- 264:56-59
abbrev SaturatedPowersRequireTwoSidedGaps := @exercise_4_4_7_e -- 264:56-59
abbrev ScaledCosineRequiresBoundedDomain := @exercise_4_4_7_g -- 264:56-59
abbrev MovingGaussianRequiresIsolatedOrigin := @exercise_4_4_7_h -- 264:56-59
abbrev ShiftedQuadraticRequiresBoundedDomain := @exercise_4_4_7_i -- 264:56-59
abbrev TiltedSineRequiresBoundedDomain := @exercise_4_4_7_d -- 264:56-59
abbrev ClosedSymmetricCoresLosePowerUniformityOnUnion := @answer_4_4_6_c -- 566:17-17

end Trench.IntroductionToRealAnalysis.Chapter04
