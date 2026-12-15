import Bridger.RealAnalysisConstructive.Chapter07.Binomial

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter06
variable {s : SeqR} {p A L : ℝ}

def raabe (s : SeqR) (n : ℕ) := (n:ℝ)*loss s n
def model (p : ℝ) (n : ℕ) := 1/((n:ℝ)-1)^p

theorem p286_l38 (p : ℝ) :
    Tendsto (fun x : ℝ => x*(1-(x-1)^p/x^p)) atTop (𝓝 p) := by
  have d : HasDerivAt (fun x : ℝ => x^p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := p) (x := 1) (Or.inl one_ne_zero)
  have u : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg,?_⟩
    filter_upwards [eventually_gt_atTop 0] with x i
    exact neg_ne_zero.mpr (inv_ne_zero i.ne')
  apply ((p202_l04.mp d).comp u).congr'
  filter_upwards [eventually_gt_atTop 1] with x i
  have h : 0 < x := by linarith
  simp only [Function.comp_apply,one_rpow,show 1+ -x⁻¹ = (x-1)/x by field_simp; ring,
    Real.div_rpow (sub_nonneg.mpr i.le) h.le]
  field_simp; ring

theorem p286_l46 (p : ℝ) : (Conv (model p) ↔ 1 < p) ∧
    (∀ᶠ n in atTop, 0 < model p n) ∧ Lim (raabe (model p)) p := by
  have E : tail (model p) 2 = ps p := by
    ext n; rw [tail,model,ps]; push_cast; ring_nf
  refine ⟨by rw [proposition_3_3_11_1 _ 2,E]; exact (proposition_3_3_18 p).1,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 1] with n i
    exact one_div_pos.mpr (rpow_pos_of_pos (sub_pos.mpr (by exact_mod_cast i)) p)
  apply ((p286_l38 p).comp tendsto_natCast_atTop_atTop).congr'
  exact Eventually.of_forall fun n => by simp [raabe,loss,ratio,model,one_div,div_eq_mul_inv,mul_comm]

theorem proposition_7_5_16_1 (h : ∀ᶠ n in atTop, 0 < s n) (q : 1 < A)
    (k : ∀ᶠ n : ℕ in atTop, ratio s n ≤ 1-A/n) : Conv s := by
  obtain ⟨p,i,j⟩ := exists_between q
  obtain ⟨c,d,l⟩ := p286_l46 p
  obtain ⟨N,t⟩ := eventually_atTop.mp (h.and (d.and (k.and
    ((l.eventually (gt_mem_nhds j)).and (eventually_gt_atTop 0)))))
  refine proposition_3_3_25 (M := N) (fun n r => (t n r).1) (fun n r => (t n r).2.1)
    (fun n r => ?_) (c.mpr i)
  obtain ⟨w,u,v⟩ := (t n r).2.2
  apply w.trans; rw [sub_le_comm,le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).trans_le u.le

theorem proposition_7_5_16_2 (h : ∀ᶠ n in atTop, 0 < s n) (q : A < 1)
    (k : ∀ᶠ n : ℕ in atTop, 1-A/n ≤ ratio s n) : ¬Conv s := by
  intro H
  obtain ⟨p,i,j⟩ := exists_between q
  obtain ⟨c,d,l⟩ := p286_l46 p
  obtain ⟨N,t⟩ := eventually_atTop.mp (h.and (d.and (k.and
    ((l.eventually (lt_mem_nhds i)).and (eventually_gt_atTop 0)))))
  apply j.not_gt
  apply c.mp
  refine proposition_3_3_25 (M := N) (fun n r => (t n r).2.1) (fun n r => (t n r).1)
    (fun n r => ?_) H
  obtain ⟨w,u,v⟩ := (t n r).2.2
  apply le_trans _ w; rw [le_sub_comm,div_le_iff₀ (by positivity),mul_comm]; exact u.le

theorem proposition_7_5_16_3 (h : ∀ᶠ n in atTop, 0 < s n) (k : Lim (raabe s) L) :
    (1 < L → Conv s) ∧ (L < 1 → ¬Conv s) := by
  constructor
  · intro p; obtain ⟨A,i,j⟩ := exists_between p
    apply proposition_7_5_16_1 h i
    filter_upwards [eventually_gt_atTop 0,k.eventually (lt_mem_nhds j)] with n t w
    rw [le_sub_comm,div_le_iff₀ (by positivity),mul_comm]; exact w.le
  intro p; obtain ⟨A,i,j⟩ := exists_between p
  apply proposition_7_5_16_2 h j
  filter_upwards [eventually_gt_atTop 0,k.eventually (gt_mem_nhds i)] with n t w
  rw [sub_le_comm,le_div_iff₀ (by positivity),mul_comm]; exact w.le

def harmonicHeight (n : ℕ) := 1+pref harm n
def thin (n : ℕ) := (harmonicHeight n)⁻¹-(harmonicHeight (n+1))⁻¹
lemma heightPos (n : ℕ) : 0 < harmonicHeight n := by
  unfold harmonicHeight pref harm; positivity
lemma thinEq (n : ℕ) : thin n = harm n/(harmonicHeight n*harmonicHeight (n+1)) := by
  have h : harmonicHeight (n+1) = harmonicHeight n+harm n := by simp [harmonicHeight,step,add_assoc]
  have j := heightPos n; have k := heightPos (n+1)
  unfold thin; field_simp; linarith

-- Successive reciprocals telescope, while their ratio has the same first-order loss as the harmonic sequence.
theorem p286_l33 : (∀ n, 0 < thin n) ∧ Conv thin ∧ Lim (raabe thin) 1 ∧
    Lim (raabe harm) 1 ∧ ¬Conv harm := by
  have h : Tendsto harmonicHeight atTop atTop := tendsto_atTop_add_const_left _ 1 proposition_3_3_16
  have E (n) : pref thin n = 1-(harmonicHeight n)⁻¹ := by
    induction n with
    | zero => simp [pref,harmonicHeight]
    | succ n ih => rw [step,ih,thin]; ring
  have t : Lim (fun n : ℕ => (n:ℝ)/(n+2)) 1 := by
    have a := (((tendsto_add_atTop_iff_nat 1).mpr p133_l119.1).const_mul 2).const_sub 1
    rw [mul_zero,sub_zero] at a
    apply a.congr; intro n; unfold harm; push_cast; field_simp; ring
  have H : Lim (raabe harm) 1 := t.congr fun n => by unfold raabe loss ratio harm; push_cast; field_simp; ring
  have S (n : ℕ) : 0 < thin n := by
    rw [thinEq]
    exact div_pos (by unfold harm; positivity) (mul_pos (heightPos _) (heightPos _))
  refine ⟨S,⟨1,?_⟩,?_,H,p133_l119.2⟩
  · change Tendsto (fun n => pref thin n) atTop (𝓝 1)
    simp_rw [E]
    simpa using (tendsto_inv_atTop_zero.comp h).const_sub 1
  have W := (((t.add_const 3).div_const 2).div_atTop ((tendsto_add_atTop_iff_nat 2).mpr h))
  have W' := t.add (t.mul W)
  rw [mul_zero,add_zero] at W'
  apply W'.congr; intro n
  have j := heightPos n; have k := heightPos (n+1); have r := heightPos (n+2)
  have Y : harmonicHeight (n+2) = harmonicHeight n+harm n+harm (n+1) := by
    simp [harmonicHeight,step,add_assoc]
  rw [raabe,loss,ratio,thinEq,thinEq]
  simp only [harm,Nat.cast_succ] at Y ⊢
  field_simp; rw [Y]; field_simp; ring

def binAbs (p : ℝ) (n : ℕ) := |binom p n|
lemma binStepAbs {n : ℕ} (i : p < n) : binAbs p (n+1) = ((n-p)/(n+1:ℝ))*binAbs p n := by
  simpa [terms,term,binAbs] using (p275_l09 p 1).2 n i

theorem p286_l04_counterexample : Absolute (binom 0) ∧ ¬Lim (ratio (binAbs 0)) 1 := by
  have H (n : ℕ) (p : 0 < n) : binom 0 n = 0 := by simpa using p275_l03 p
  have E : Lim (ratio (binAbs 0)) 0 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n i
    simp [ratio,binAbs,H n i]
  exact ⟨absolute_iff.mpr (summable_of_ne_finset_zero (s := Finset.range 1)
    fun n i => H n (by simp at i; omega)),fun h => zero_ne_one (tendsto_nhds_unique E h)⟩

theorem p286_l04_corrected (k : ∀ n : ℕ, p ≠ n) :
    (∀ n, 0 < binAbs p n) ∧ Lim (ratio (binAbs p)) 1 ∧ Lim (raabe (binAbs p)) (p+1) := by
  have H (n : ℕ) : 0 < binAbs p n := abs_pos.mpr (div_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr (k j))) (by positivity))
  have E : ∀ᶠ n : ℕ in atTop, ratio (binAbs p) n = 1-(p+1)*harm n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop p)] with n t
    rw [ratio,binStepAbs t,mul_div_cancel_right₀ _ (H n).ne',harm]; field_simp; ring
  have L := (p133_l119.1.const_mul (p+1)).const_sub 1
  rw [mul_zero,sub_zero] at L
  refine ⟨H,L.congr' (E.mono fun _ e => e.symm),?_⟩
  have T := (p133_l119.1.const_sub 1).const_mul (p+1)
  rw [sub_zero,mul_one] at T
  apply T.congr'; filter_upwards [E] with n t
  rw [raabe,loss,t,harm]; field_simp; ring

theorem p286_l82 : Absolute (binom p) ↔ 0 ≤ p := by
  by_cases h : ∃ m : ℕ, p = m
  · obtain ⟨m,rfl⟩ := h
    exact iff_of_true (absolute_iff.mpr (summable_of_ne_finset_zero
      (s := Finset.range (m+1)) (fun n i => p275_l03 (by simp at i; omega)))) (by positivity)
  push Not at h
  obtain ⟨u,_,l⟩ := p286_l04_corrected h
  have j := proposition_7_5_16_3 (Eventually.of_forall u) l
  have z : p ≠ 0 := by simpa using h 0
  exact ⟨fun k => le_of_not_gt (fun i => j.2 (by linarith) k),fun i => j.1 (by linarith [lt_of_le_of_ne i z.symm])⟩

theorem p286_l93 (h : p ≤ -1) (n : ℕ) : 1 ≤ binAbs p n := by
  induction n with
  | zero => simp [binAbs,binom]
  | succ n ih =>
    rw [binStepAbs (by linarith [Nat.cast_nonneg (α := ℝ) n] : p < n)]
    exact one_le_mul_of_one_le_of_one_le ((one_le_div (by positivity)).mpr (by linarith)) ih

theorem p286_l98 (h : p < 0) : binom p = signed (binAbs p) := by
  ext n; induction n with
  | zero => simp [signed,binAbs,binom]
  | succ n ih =>
    have t := p275_l78 p n
    rw [ds,ih] at t
    rw [signed,binStepAbs (by linarith [Nat.cast_nonneg (α := ℝ) n] : p < n),pow_succ]
    unfold signed at t; field_simp; linarith

theorem p287_l03 (l : -1 < p) (q : p < 0) :
    Antitone (binAbs p) ∧ loss (binAbs p) = (fun n => (p+1)*harm n) ∧ Lim (binAbs p) 0 := by
  have h : ∀ n : ℕ, p < n := fun n => q.trans_le (Nat.cast_nonneg _)
  have P := (p286_l04_corrected (fun n => (h n).ne)).1
  have A : Antitone (binAbs p) := antitone_nat_of_succ_le fun n => by
    rw [binStepAbs (h n)]
    exact mul_le_of_le_one_left (P n).le ((div_le_one (by positivity)).mpr (by linarith))
  have E : loss (binAbs p) = fun n => (p+1)*harm n := by
    ext n; rw [loss,ratio,binStepAbs (h n),mul_div_cancel_right₀ _ (P n).ne',harm]; field_simp; ring
  have L : Lim (loss (binAbs p)) 0 := by rw [E]; simpa using p133_l119.1.const_mul (p+1)
  refine ⟨A,E,(proposition_3_3_41 P A L).mpr ?_⟩
  rw [E]
  change Tendsto (fun n => ∑ j ∈ Finset.range n, (p+1)*harm j) atTop atTop
  simpa [pref,Finset.mul_sum] using proposition_3_3_16.const_mul_atTop (by linarith : 0 < p+1)

theorem p287_l25 (h : p ≤ -1) : ¬Conv (binom p) :=
  corollary_3_3_14 (fun t => by have := ge_of_tendsto t.abs (Eventually.of_forall (p286_l93 h)); norm_num at this)
theorem p287_l13 (l : -1 < p) (q : p < 0) : Conditional (binom p) := by
  obtain ⟨d,_,t⟩ := p287_l03 l q
  obtain ⟨z,k,_⟩ := exercise_3_3_8_c (fun n => abs_nonneg (binom p n)) d t
  exact ⟨⟨z,by rwa [p286_l98 q]⟩,fun h => q.not_ge (p286_l82.mp h)⟩
theorem p287_l27 (h : 0 ≤ p) : Absolute (binom p) := p286_l82.mpr h

theorem p287_l19 (p : ℝ) : (p ≤ -1 ∧ ¬Conv (binom p)) ∨
    (-1 < p ∧ p < 0 ∧ Conditional (binom p) ∧ SumTo (binom p) (2^p)) ∨
    (0 ≤ p ∧ Absolute (binom p)) := by
  rcases le_or_gt p (-1) with h|h
  · exact .inl ⟨h,p287_l25 h⟩
  rcases lt_or_ge p 0 with k|k
  · have A := p287_l13 h k
    obtain ⟨z,u⟩ := A.1
    obtain ⟨F,H,T⟩ := p267_l27 u
    have W : Tendsto (fun x : ℝ => (1+x)^p) (𝓝[<] 1) (𝓝 z) := by
      apply T.congr'
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x i
      exact tendsto_nhds_unique (H x i) (example_7_4_12 p x ⟨by linarith [i.1],i.2⟩)
    have C : ContinuousAt (fun x : ℝ => (1+x)^p) 1 := by fun_prop (disch := norm_num)
    have E := tendsto_nhds_unique W (C.continuousWithinAt (s := Iio 1))
    norm_num at E
    exact .inr (.inl ⟨h,k,A,E ▸ u⟩)
  exact .inr (.inr ⟨k,p287_l27 k⟩)

theorem p275_l127_counterexample (q : p < 0) : ¬Conv (terms (binom p) (-1)) := by
  have E : terms (binom p) (-1) = binAbs p := by
    ext n; rw [terms,term,congrFun (p286_l98 q) n,signed,mul_right_comm,← mul_pow]; norm_num
  rw [E]; exact fun h => q.not_ge (p286_l82.mp h)
theorem p275_l127_corrected (h : 0 ≤ p) : US (mags (term (binom p))) (Icc (-1) 1) ∧
    U (sums (term (binom p))) (fun x => (1+x)^p) (Icc (-1) 1) := by
  obtain ⟨⟨F,k⟩,w⟩ := theorem_7_1_19 (u := term (binom p)) (S := Icc (-1) 1)
    (fun n => abs_nonneg (binom p n)) (p287_l27 h) (fun n x i => by
      rw [term,abs_mul,abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr i)))
  have C := theorem_7_1_13 k (fun n => compactUC (by unfold sums pref term; fun_prop))
  have G : ContinuousOn (fun x : ℝ => (1+x)^p) (Icc (-1) 1) :=
    (continuous_const.add continuous_id).continuousOn.rpow_const (fun _ _ => Or.inr h)
  have E : EqOn F (fun x => (1+x)^p) (Ioo (-1) 1) :=
    fun x i => tendsto_nhds_unique (point k _ (Ioo_subset_Icc_self i)) (example_7_4_12 p x i)
  have D := p168_l04 (example_4_2_10_open (by norm_num : (-1:ℝ) < 1)) C (compactUC G) E
  refine ⟨w,fun e l => ?_⟩
  obtain ⟨N,t⟩ := k e l
  exact ⟨N,fun n i x j => by rw [← D j]; exact t n i x j⟩

abbrev RaabePowerLimit := @p286_l38
abbrev ShiftedRaabeModel := @p286_l46
abbrev RaabeUpper := @proposition_7_5_16_1
abbrev RaabeLower := @proposition_7_5_16_2
abbrev RaabeLimit := @proposition_7_5_16_3
abbrev RaabeCriticalValue := @p286_l33
abbrev TerminatingRatioFailure := @p286_l04_counterexample
abbrev BinomialRatioLimit := @p286_l04_corrected
abbrev BinomialAbsolute := @p286_l82
abbrev NegativeIntegerThreshold := @p286_l93
abbrev NegativeBinomialSigns := @p286_l98
abbrev BinomialLoss := @p287_l03
abbrev BinomialDivergent := @p287_l25
abbrev BinomialConditional := @p287_l13
abbrev BinomialPositive := @p287_l27
abbrev BinomialTrichotomy := @p287_l19
abbrev BinomialBoundaryObstruction := @p275_l127_counterexample
abbrev BinomialClosedSegment := @p275_l127_corrected

end
end Bridger.RealAnalysisConstructive.Chapter07
