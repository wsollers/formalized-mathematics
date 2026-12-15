import Bartle.RealAnalysis.Chapter09.Abel
import Bartle.RealAnalysis.Chapter09.Growth
import Bartle.RealAnalysis.Chapter09.Rates

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset Real
variable {x : SeqR} {p q : ℝ}

-- 275:37-276:31 AlternatingRootIsConditional
theorem p275_l37 : Conditional (alt invRoots) := by
  have e : alt invRoots = fun i => -1*signedRoots i := by ext; simp [alt,signedRoots,invRoots,pow_succ]; ring
  rw [e]; refine ⟨scaleSeries _ exercise_3_7_7,fun h => exercise_9_1_8.2 ?_⟩
  have g := exercise_3_7_8 (x := fun i => |-1*signedRoots i|)
    (fun i hi => by unfold signedRoots; positivity) h
  simpa [abs_mul] using g
-- 277:71-80 AlternatingQuadratic
theorem exercise_9_3_1_a : Absolute (fun n => (-1:ℝ)^(n+1)/(n^2+1)) := by
  apply theorem_3_7_7_a _ example_3_7_6_c
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
  exact ⟨by positivity,one_div_le_one_div_of_le (by positivity) (by linarith)⟩
-- 277:71-80 ShiftedAlternatingHarmonic
theorem exercise_9_3_1_b : Conditional (fun n => (-1:ℝ)^(n+1)/(n+1)) := by
  constructor
  · change ordered (fun n : ℕ => (-1:ℝ)^(n+1)/((n:ℝ)+1))
    convert theorem_9_3_2 (z := fun i => 1/((i:ℝ)+1))
      (fun _ _ => by positivity) (fun i hi j hj e => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right e 1)) tendsto_one_div_add_atTop_nhds_zero_nat using 1
    funext i; simp [alt,div_eq_mul_inv]
  · intro h; apply not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    have g (i : ℕ) : |(i:ℝ)+1| = i+1 := abs_of_pos (by positivity)
    simpa [abs_div,abs_pow,g] using (absolute_iff.mp h).abs
-- 277:81-86 AlternatingNondecay
theorem exercise_9_3_1_c : divergent (fun n => (-1:ℝ)^(n+1)*n/(n+2)) := by
  intro h
  have g := (theorem_3_7_3 h).abs
  rw [abs_zero] at g
  obtain ⟨n,e,t⟩ := ((eventually_ge_atTop 2).and
    (g.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity),
    abs_of_pos (by positivity)] at t
  field_simp at t; linarith [show (2:ℝ) ≤ n by exact_mod_cast e]

def logWeight (p q x : ℝ) := log x ^ p / x^q
-- 386:69-70 LogWeightDerivative
theorem hint_9_3_7 (hp : 0 < p) (hq : 0 < q) :
    Tendsto (logWeight p q) atTop (𝓝 0) ∧
    ∃ K : ℝ, ∀ x ≥ K, HasDerivAt (logWeight p q)
      (log x^(p-1)*(p-q*log x)/x^(q+1)) x ∧ log x^(p-1)*(p-q*log x)/x^(q+1) < 0 := by
  refine ⟨(isLittleO_log_rpow_rpow_atTop p hq).tendsto_div_nhds_zero,?_⟩
  obtain ⟨K,g⟩ := eventually_atTop.mp ((eventually_gt_atTop (1:ℝ)).and
    (tendsto_log_atTop.eventually (eventually_gt_atTop (p/q))))
  refine ⟨K,fun x hx => ?_⟩
  obtain ⟨l,t⟩ := g x hx
  have a : 0 < x := by linarith
  have b := log_pos l
  rw [div_lt_iff₀ hq] at t
  refine ⟨?_,div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    (by positivity)⟩
  convert ((hasDerivAt_log a.ne').rpow_const (p := p) (.inl b.ne')).div
    (hasDerivAt_rpow_const (p := q) (.inl a.ne')) (by positivity) using 1 <;> try rfl
  rw [rpow_add a,rpow_sub a,rpow_sub b,rpow_one,rpow_one]; field_simp <;> ring

theorem eventuallyAbel (h : ordered x) {w : SeqR} {s : ℝ} (t : Lim w s)
    {K : ℕ} (m : AntitoneOn w (Set.Ici K)) : ordered (fun n => w n*x n) := by
  let v (n : ℕ) := w (max n K)
  have e : ∀ᶠ i in atTop, w i = v i :=
    (eventually_ge_atTop K).mono fun i hi => by simp [v,max_eq_left hi]
  exact (exercise_3_7_2 (e.mono fun i g => congrArg (· * x i) g)).mpr
    (theorem_9_3_5 (.inr (fun i _ j _ l =>
      m (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _)) (max_le_max l le_rfl))) (t.congr' e) h)

-- 278:36-36 AlternatingLogPowers
theorem exercise_9_3_7 (hp : 0 < p) (hq : 0 < q) :
    ordered (fun n => (-1:ℝ)^n*log n^p/(n:ℝ)^q) := by
  obtain ⟨t,K,g⟩ := hint_9_3_7 hp hq
  obtain ⟨k,hk⟩ := exists_nat_gt K
  have m : AntitoneOn (logWeight p q) (Set.Ici K) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun i hi => (g i hi).1.continuousAt.continuousWithinAt
    · exact fun i hi => (g i (interior_subset hi)).1.differentiableAt.differentiableWithinAt
    · intro i hi; rw [(g i (interior_subset hi)).1.deriv]; exact (g _ (interior_subset hi)).2.le
  let w : SeqR := fun i => logWeight p q (max (i:ℝ) k)
  have e : ∀ᶠ i : ℕ in atTop, logWeight p q i = w i :=
    (eventually_ge_atTop k).mono fun i l => by simp [w,max_eq_left (show (k:ℝ) ≤ i by exact_mod_cast l)]
  have l : definition_3_3_1_b w := fun i _ j _ h =>
    m (hk.le.trans (le_max_right _ _)) (hk.le.trans (le_max_right _ _)) (by gcongr)
  apply (exercise_3_7_2 _).mpr (scaleSeries (-1) (exercise_9_3_4 l ((t.comp natTop).congr' e)))
  filter_upwards [e] with n hn; rw [alt,← hn,logWeight,pow_succ]; ring
-- 277:81-86 AlternatingLogOverIndex
theorem exercise_9_3_1_d : Conditional (fun n => (-1:ℝ)^(n+1)*log n/n) := by
  constructor
  · convert scaleSeries (-1) (exercise_9_3_7 one_pos one_pos) using 1
    ext; simp [pow_succ]; ring
  · apply theorem_3_7_7_b _ example_3_7_6_b.2
    filter_upwards [logTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with n e hn
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (by linarith : 0 < log n),
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact ⟨by positivity,by gcongr⟩

-- 278:23-24 MissingMonotonicity
theorem exercise_9_3_3 : ∃ z, (∀ n ≥ 1, 0 < z n) ∧ Lim z 0 ∧ ¬ definition_3_3_1_b z ∧
    divergent (alt z) := by
  let z : SeqR := fun i => (2+signs i)/i
  have b (i) : |signs i| ≤ 1 := by simp [signs,abs_pow]
  have p (i) (hi : 1 ≤ i) : 0 < z i := div_pos
    (by linarith [(abs_le.mp (b i)).1]) (by positivity)
  have t : Lim z 0 := by
    convert boundedNull example_3_1_6_a (y := fun i => 2+signs i)
      ⟨3,by norm_num,fun i _ => (abs_add_le _ _).trans (by norm_num; linarith [b i])⟩ using 1
    ext; unfold z; ring
  have d : divergent (alt z) := by
    convert exercise_3_7_5 (scaleSeries 2 p265_l29.1) example_3_7_6_b.2 using 1
    ext n; simp only [Pi.add_apply,alt,z,signs]
    have e : ((-1:ℝ)^(n+1))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    by_cases a : n = 0
    · simp [a]
    field_simp; nlinarith
  exact ⟨z,p,t,fun m => d (theorem_9_3_2 p m t),d⟩

-- 278:27-31 PairedSigns
theorem exercise_9_3_5 :
    let y : SeqR := fun i => if i%4 < 2 then 1 else -1
    (∀ n, |ps y n| ≤ 1) ∧ ordered (fun n => y n/n) := by
  intro y
  have e (n) : ps y n = if n%4 = 1 then 1 else if n%4 = 3 then -1 else 0 := by
    induction n with
    | zero => simp [ps,definition_3_7_1]
    | succ n ih =>
      rw [(p101_l26 _).2,ih]; unfold y; split_ifs <;> first | omega | norm_num
  have b (n) : |ps y n| ≤ 1 := by rw [e]; split_ifs <;> norm_num
  refine ⟨b,?_⟩
  convert theorem_9_3_4 (p081_l22 (by norm_num : (0:ℝ)<1/2) (by norm_num)).1
    example_3_1_6_a (y := y) ⟨1,one_pos,fun i _ => b i⟩ using 1
  ext; ring

-- 278:33-34 IncreasedPowerDenominator
theorem exercise_9_3_6 (e : p < q) (h : ordered (fun i => x i/(i:ℝ)^p)) :
    ordered (fun i => x i/(i:ℝ)^q) := by
  have t : Lim (pTerm (q-p)) 0 := by
    change Tendsto (fun i : ℕ => 1/(i:ℝ)^(q-p)) atTop (𝓝 0)
    simpa [Lim,pTerm,Function.comp_def,one_div,Pi.inv_def] using
      ((tendsto_rpow_atTop (sub_pos.mpr e)).comp natTop).inv_tendsto_atTop
  apply (exercise_3_7_2 _).mpr (theorem_9_3_5 (.inr (powerDecreases (sub_pos.mpr e))) t h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [pTerm,rpow_sub (by positivity)]; field_simp
-- 278:49-49 ExponentialSummation
theorem exercise_9_3_9 (b : definition_3_2_1 (ps x)) (p : 0 < q) :
    ordered (fun i => x i*exp (-(i:ℝ)*q)) := by
  have e : exp (-q) < 1 := exp_lt_one_iff.mpr (by linarith)
  convert theorem_9_3_4 (p081_l22 (exp_pos _) e).2.2
    (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le e) b using 1
  ext n; rw [← exp_nat_mul,show (n:ℝ)*(-q) = -n*q by ring,mul_comm]

abbrev AlternatingRootIsConditional := @p275_l37
abbrev AlternatingQuadratic := @exercise_9_3_1_a
abbrev ShiftedAlternatingHarmonic := @exercise_9_3_1_b
abbrev AlternatingNondecay := @exercise_9_3_1_c
abbrev LogWeightDerivative := @hint_9_3_7
abbrev AlternatingLogPowers := @exercise_9_3_7
abbrev AlternatingLogOverIndex := @exercise_9_3_1_d
abbrev MissingMonotonicity := @exercise_9_3_3
abbrev PairedSigns := @exercise_9_3_5
abbrev IncreasedPowerDenominator := @exercise_9_3_6
abbrev ExponentialSummation := @exercise_9_3_9

end
end Bartle.RealAnalysis.Chapter09
