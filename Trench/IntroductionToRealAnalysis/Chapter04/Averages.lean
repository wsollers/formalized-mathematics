import Trench.IntroductionToRealAnalysis.Chapter04.Comparisons

import Mathlib.Data.Nat.Dist

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {a b w : ℕ → ℝ} {A θ ε : ℝ}

lemma sineHarmonic (θ : ℝ) : seriesConv (fun n => sin (n*θ)/n) := by
  obtain ⟨f,h⟩ := example_4_3_22 (p := 1) one_pos
  rw [proposition_2_5_6 1]
  refine ⟨f θ,?_⟩
  unfold OrderedSum definition_2_5_1 Lim
  convert! h θ (mem_univ θ) using 1
  funext n
  simp [prefixSum,Tail,definition_2_1_14,Bruckner.ElementaryRealAnalysis.Chapter09.SinePowerTerm,
    Bruckner.ElementaryRealAnalysis.Chapter09.FunctionPartialSum,Bruckner.ElementaryRealAnalysis.Chapter09.p562_l05,
    Bruckner.ElementaryRealAnalysis.Chapter09.example_9_18_terms,Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.index]

lemma sinePerturbation (θ : ℝ) (g : ℕ → ℝ)
    (e : ∀ n ≥ 2, |g n - 1/n| ≤ 2/(n:ℝ)^2) :
    seriesConv (fun n => g n*sin (n*θ)) := by
  have d : absolute (fun n => (g n-1/n)*sin (n*θ)) := by
    apply squareMajor 2
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (e n hn)
  convert plusSeries (sineHarmonic θ) (proposition_2_5_15 d) using 1
  ext n; ring

-- @228:39-45 AlternatingDenominatorVariationBound
theorem p228_l39 (n : ℕ) (h : 2 ≤ n) :
    |1/((n:ℝ)+1+(-1)^(n+1))-1/(n+(-1:ℝ)^n)| < 3/((n:ℝ)*(n-1)) := by
  have p : 2 ≤ (n:ℝ) := by exact_mod_cast h
  have d : 0 < (n:ℝ)-1 := by linarith
  have e : (-1:ℝ)^n = 1 ∨ (-1:ℝ)^n = -1 :=
    (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (by simp [abs_pow])
  rw [pow_succ]
  rcases e with u|u
  · rw [u,show (n:ℝ)+1+1*(-1) = n by ring,div_sub_div _ _ (by positivity) (by positivity),
      abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*(n+1))]
    rw [show 1*((n:ℝ)+1)-n*1 = 1 by ring,abs_one,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [u,show (n:ℝ)+1+ -1*(-1) = n+2 by ring,← sub_eq_add_neg,
    div_sub_div _ _ (by positivity) d.ne',abs_div,
    abs_of_pos (by positivity : 0 < ((n:ℝ)+2)*(n-1))]
  rw [show 1*((n:ℝ)-1)-(n+2)*1 = -3 by ring,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

-- @228:46-229:28 SineBlockBeginningAtTwo
theorem p228_l46 (h : sin (θ/2) ≠ 0) (n : ℕ) :
    let s := ∑ j ∈ Finset.range n, sin (((j:ℝ)+2)*θ)
    s = (cos (3*θ/2)-cos ((2*(n:ℝ)+3)*θ/2))/(2*sin (θ/2)) ∧
      |s| ≤ 1/|sin (θ/2)| := by
  intro s
  have k := Bruckner.ElementaryRealAnalysis.Chapter03.note_39 θ (n+1)
  have v := Bruckner.ElementaryRealAnalysis.Chapter03.note_39 θ 1
  rw [Finset.sum_range_succ'] at k
  norm_num [Nat.cast_add,add_assoc] at k v
  have e : s = (cos (3*θ/2)-cos ((2*(n:ℝ)+3)*θ/2))/(2*sin (θ/2)) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero h)).mpr
    unfold s
    rw [show 2*(n:ℝ)+3 = 2*(n+1)+1 by ring]
    linarith
  refine ⟨e,?_⟩
  have z := abs_pos.mpr h
  rw [e,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_div_iff₀ (by positivity) z,one_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (by linarith [abs_cos_le_one (3*θ/2),abs_cos_le_one ((2*n+3)*θ/2)])) z.le

-- @228:25-229:30 SineWithAlternatingDenominator
theorem example_4_3_21 (θ : ℝ) :
    seriesConv (Tail (fun n => sin (n*θ)/(n+(-1:ℝ)^n)) 2) := by
  let u := fun i : ℕ => sin (((i:ℝ)+2)*θ)
  let v := fun i : ℕ => 1/((i:ℝ)+2+(-1:ℝ)^(i+2))
  have b : bounded (prefixSum u) := by
    by_cases h : sin (θ/2) = 0
    · have z : sin θ = 0 := by
        rw [show θ = 2*(θ/2) by ring, sin_two_mul, h]; ring
      have k (i : ℕ) : u i = 0 := by
        induction i with
        | zero => simp [u,sin_two_mul,z]
        | succ i ih =>
          unfold u at *
          rw [Nat.cast_succ,show ((i:ℝ)+1+2)*θ = (i+2)*θ+θ by ring,sin_add,ih,z]
          ring
      exact ⟨0,fun n => by simp [prefixSum,k]⟩
    exact ⟨1/|sin (θ/2)|,fun n => (p228_l46 h n).2⟩
  have t : Lim v 0 := by
    apply exercise_4_1_2_b (t := example_2_1_4)
    filter_upwards with i
    have d : -1 ≤ (-1:ℝ)^(i+2) := (abs_le.mp (by simp [abs_pow] :
        |(-1:ℝ)^(i+2)| ≤ 1)).1
    have p : idx i ≤ (i:ℝ)+2+(-1:ℝ)^(i+2) := by unfold idx; linarith
    rw [sub_zero,abs_of_pos (one_div_pos.mpr ((idxPos i).trans_le p))]
    exact one_div_le_one_div_of_le (idxPos i) p
  have d : absolute (fun i => v (i+1)-v i) := by
    apply squareMajor 3
    filter_upwards [eventually_gt_atTop 0] with i hi
    have k := p228_l39 (i+2) (by omega)
    push_cast at k
    unfold v
    rw [Nat.cast_succ,show i+1+2 = i+2+1 by omega,show (i:ℝ)+1+2 = i+2+1 by ring]
    exact k.le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) i]))
  convert theorem_4_3_20 b t d using 1
  ext i
  simp only [Tail,definition_2_1_14,u,v,Nat.cast_add,Nat.cast_ofNat]; ring

-- @242:22-28 SineWithAlternatingQuadraticCorrection
theorem exercise_4_3_26_a (θ : ℝ) :
    seriesConv (Tail (fun n => n*sin (n*θ)/((n:ℝ)^2+(-1)^n)) 2) := by
  apply (proposition_2_5_6 2).mp
  simp_rw [mul_div_right_comm]
  apply sinePerturbation θ (fun n => (n:ℝ)/(n^2+(-1)^n))
  intro n hn
  have p : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have d : -1 ≤ (-1:ℝ)^n := (abs_le.mp (by simp : |(-1:ℝ)^n| ≤ 1)).1
  have z : 0 < (n:ℝ)^2+(-1)^n := by nlinarith
  rw [div_sub_div _ _ z.ne' (by positivity),mul_one,← sq,sub_add_cancel_left,abs_div,abs_neg,
    abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity : 0 < ((n:ℝ)^2+(-1)^n)*n)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2+(-1)^n by nlinarith)
    (Nat.cast_nonneg n)]

lemma cosineTelescope (θ : ℝ) (n : ℕ) :
    prefixSum (fun i => cos (idx i*θ)) n * (2*sin (θ/2)) =
      sin ((n+1/2:ℝ)*θ)-sin (θ/2) := by
    induction n with
    | zero => simp [prefixSum,one_div,div_eq_mul_inv,mul_comm]
    | succ n ih =>
      rw [remark_2_5_3,add_mul,ih]
      push_cast
      rw [show ((n:ℝ)+1+1/2)*θ = idx n*θ + θ/2 by unfold idx; ring,
        show ((n:ℝ)+1/2)*θ = idx n*θ - θ/2 by unfold idx; ring,sin_add,sin_sub]; ring

-- @242:28-31 CosineHarmonicByTelescopingSines
theorem exercise_4_3_26_b (h : sin (θ/2) ≠ 0) :
    seriesConv (fun n => cos (idx n*θ)/idx n) := by
  have m : Antitone reciprocal := fun i j e =>
    one_div_le_one_div_of_le (idxPos _) (by unfold idx; gcongr)
  simp_rw [div_eq_mul_one_div (cos _) (idx _)]
  apply corollary_4_3_21 (M := 2/|2*sin (θ/2)|) m example_2_1_4
  intro n
  rw [le_div_iff₀ (abs_pos.mpr (mul_ne_zero (by norm_num) h)),← abs_mul,cosineTelescope]
  exact (abs_sub _ _).trans (by linarith [abs_sin_le_one ((n+1/2:ℝ)*θ),abs_sin_le_one (θ/2)])

-- @242:64-74 DivergenceBySummationByParts
theorem exercise_4_3_31 (p : ∀ n, 0 ≤ a (n+1) ∧ a (n+1) < a n)
    (q : ∀ n, 0 < w n) (l : 0 < eLow (fun n => prefixSum b (n+1)/w n))
    (t : Tendsto (prefixSum (fun n => w n*(a n-a (n+1)))) atTop atTop) :
    Tendsto (prefixSum (fun n => a n*b n)) atTop atTop := by
  obtain ⟨c,hc,d⟩ := EReal.exists_between_coe_real l
  have u : 0 < c := by exact_mod_cast hc
  have e : ∀ᶠ n in atTop, c*w n < prefixSum b (n+1) := by
    filter_upwards [eventually_lt_of_lt_liminf d] with n hn
    exact (lt_div_iff₀ (q n)).mp (EReal.coe_lt_coe_iff.mp hn)
  let f := fun n => prefixSum b (n+1)*(a n-a (n+1))
  have k : Tendsto (prefixSum f) atTop atTop := by
    apply positiveEscape
    · exact e.mono fun n hn => mul_pos (lt_trans (mul_pos u (q n)) hn) (sub_pos.mpr (p n).2)
    rintro ⟨s,v⟩
    have h : seriesConv (fun n => w n*(a n-a (n+1))) := by
      apply eventualCompare _ ⟨_,scaleOrdered c⁻¹ v⟩
      filter_upwards [e] with n hn
      rw [inv_mul_eq_div,le_div_iff₀ u]
      have z := sub_pos.mpr (p n).2
      refine ⟨mul_nonneg (q _).le z.le,?_⟩
      rw [mul_right_comm,mul_comm _ c]; exact mul_le_mul_of_nonneg_right hn.le z.le
    obtain ⟨_,r⟩ := h
    exact not_tendsto_atTop_of_tendsto_nhds r t
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_mono' atTop ?_ k
  filter_upwards [e] with n hn
  simp only [prefixSum,mul_comm (a _) (b _),p227_l36]
  exact le_add_of_nonneg_right (mul_nonneg (le_trans (mul_pos u (q _)).le hn.le)
    ((p n).1.trans (p n).2.le))

def sineSize (θ : ℝ) (i : ℕ) := |sin (idx i*θ)|

-- @242:83-84 SmallSineCannotRecurAtNextIndex
theorem hint_4_3_32_a (p : 0 < 2*ε) (q : 2*ε < θ) (r : θ < π-2*ε) (x : ℝ)
    (h : |sin x| ≤ sin ε) : sin ε < |sin (x+θ)| := by
  by_contra! f
  have m (y : ℝ) (e : |sin y| ≤ sin ε) : cos ε ≤ |cos y| := by
    nlinarith [sin_sq_add_cos_sq y,sin_sq_add_cos_sq ε,sq_abs (sin y),sq_abs (cos y),
      abs_nonneg (cos y),pow_le_pow_left₀ (abs_nonneg _) e 2]
  have u : |cos θ| < cos (2*ε) := by
    refine abs_lt.mpr ⟨?_,cos_lt_cos_of_nonneg_of_le_pi p.le (by linarith) q⟩
    have t := cos_lt_cos_of_nonneg_of_le_pi p.le
      (show π-θ ≤ π by linarith) (show 2*ε < π-θ by linarith)
    rw [cos_pi_sub] at t; linarith
  have z : cos (x+θ)*cos x = cos θ-sin (x+θ)*sin x := by
    rw [eq_sub_iff_add_eq,← cos_sub,add_sub_cancel_left]
  have a := abs_sub (cos θ) (sin (x+θ)*sin x)
  rw [← z,abs_mul,abs_mul] at a
  rw [cos_two_mul] at u
  have b : 0 ≤ cos ε := cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  nlinarith [sin_sq_add_cos_sq ε,mul_le_mul (m _ f) (m _ h) b (abs_nonneg _),
    mul_le_mul f h (abs_nonneg _) ((abs_nonneg _).trans f)]

-- @242:75-84 LowerMeanAbsoluteSine
theorem exercise_4_3_32_a (p : 0 < 2*ε) (q : 2*ε < θ) (r : θ < π-2*ε) :
    ↑(sin ε/2) ≤ eLow (fun n => prefixSum (sineSize θ) n / (n:ℝ)) := by
  have d : sin ε ≤ sin θ := by
    rcases le_total θ (π/2) with e|e
    · exact monotoneOn_sin ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    rw [← sin_pi_sub θ]
    exact monotoneOn_sin ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have h (n : ℕ) : sin ε ≤ sineSize θ n + sineSize θ (n+1) := by
    let x := idx n*θ
    let y := idx (n+1)*θ
    have z : sin θ = sin y*cos x-cos y*sin x := by
      rw [← sin_sub,show y-x = θ by unfold y x idx; push_cast; ring]
    apply d.trans
    rw [z]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul,abs_mul,add_comm]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have b (n : ℕ) : (n:ℝ)*sin ε ≤ 2*prefixSum (sineSize θ) n + sineSize θ n := by
    induction n with
    | zero => simp [prefixSum,sineSize]
    | succ n ih => rw [remark_2_5_3]; push_cast; linarith [h n]
  have t : Lim (fun n => (sin ε - 1/(n:ℝ))/2) (sin ε/2) := by
    simpa using (invN.const_sub (sin ε)).div_const 2
  rw [← (EReal.tendsto_coe.mpr t).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply EReal.coe_le_coe_iff.mpr
  have y : sineSize θ n ≤ 1 := abs_sin_le_one _
  change (sin ε-1/(n:ℝ))/2 ≤ prefixSum (sineSize θ) n/n
  field_simp; linarith [b n]

-- @244:3-13 VanishingMeanHankelSquare
theorem exercise_4_3_41_a (p : ∀ n, 0 ≤ a n) (t : OrderedSum a A) :
    Lim (fun n => (n⁻¹:ℝ)*∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a (i+j)) 0 := by
  have l : Lim (fun n => A-prefixSum a n) 0 := by
    simpa using (show Lim (prefixSum a) A from t).const_sub A
  have k := (p092_l30 p).2.1 A t
  apply squeeze_zero (fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => p _)) _ (by simpa [smul_eq_mul] using l.cesaro :
    Lim (fun n => (n⁻¹:ℝ)*∑ i ∈ Finset.range n, (A-prefixSum a i)) 0)
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  have w := k.1 (mem_range_self (i+n))
  rw [prefixSum,Finset.sum_range_add] at w
  exact le_sub_iff_add_le'.mpr w

lemma reflectedRow (a : ℕ → ℝ) (n i : ℕ) (hi : i < n) :
    (∑ j ∈ Finset.range n, a (Nat.dist i j)) =
      prefixSum a (i+1)+prefixSum a (n-i)-a 0 := by
  have k : n = i+(n-i) := by omega
  conv_lhs => rw [k,Finset.sum_range_add]
  have l : (∑ j ∈ Finset.range i, a (Nat.dist i j)) =
      ∑ j ∈ Finset.range i, a (j+1) := by
    rw [← Finset.sum_range_reflect (fun j => a (j+1))]
    refine Finset.sum_congr rfl fun j hj => congrArg a ?_
    rw [Finset.mem_range] at hj
    unfold Nat.dist; omega
  rw [l,show (∑ j ∈ Finset.range (n-i), a (Nat.dist i (i+j))) = prefixSum a (n-i) by
    refine Finset.sum_congr rfl fun j _ => congrArg a ?_
    unfold Nat.dist; omega]
  unfold prefixSum
  rw [Finset.sum_range_succ']
  ring

-- @244:14-22 MeanToeplitzSquareWithAbsoluteDifference
theorem exercise_4_3_41_b_corrected (t : OrderedSum a A) :
    Lim (fun n => (n⁻¹:ℝ)*∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a (Nat.dist i j))
      (2*A-a 0) := by
  have l := (p087_l38.mp t).cesaro
  have d := (l.const_mul 2).sub_const (a 0)
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have k : (∑ i ∈ Finset.range n, prefixSum a (n-i)) =
      ∑ i ∈ Finset.range n, prefixSum a (i+1) := by
    rw [← Finset.sum_range_reflect (fun i => prefixSum a (i+1))]
    exact Finset.sum_congr rfl fun i hi => congrArg _ (by rw [Finset.mem_range] at hi; omega)
  rw [Finset.sum_congr (s₂ := Finset.range n) rfl
    (fun i hi => reflectedRow a n i (Finset.mem_range.mp hi)),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,k,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp <;> ring

-- @244:14-22 ArbitraryNegativeIndexExtensionChangesTheMean
theorem exercise_4_3_41_b_counterexample :
    ∃ u : ℤ → ℝ, (∀ k : ℕ, 0 ≤ u k) ∧ OrderedSum (fun k => u k) 0 ∧
      ¬ Lim (fun n => (n⁻¹:ℝ)*∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        u ((i:ℤ)-j)) (2*0-u 0) := by
  let u := fun k : ℤ => if k = -1 then (1:ℝ) else 0
  have z (k : ℕ) : u k = 0 := if_neg (by omega)
  refine ⟨u,fun k => (z k).symm.le,?_,fun t => ?_⟩
  · unfold OrderedSum definition_2_5_1 Lim prefixSum; simp [z]
  have row (n i : ℕ) : (∑ j ∈ Finset.range (n+1), u ((i:ℤ)-j)) =
      if i < n then 1 else 0 := by
    split
    · rw [Finset.sum_eq_single_of_mem (i+1) (Finset.mem_range.mpr (by omega))]
      · exact if_pos (by omega)
      exact fun j _ h => if_neg (by omega)
    exact Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)
  have l : Lim (fun n => (↑(n+1:ℕ):ℝ)⁻¹*∑ i ∈ Finset.range (n+1),
      ∑ j ∈ Finset.range (n+1), u ((i:ℤ)-j)) 1 := by
    have w := example_2_1_4.const_sub 1
    rw [sub_zero] at w
    refine w.congr' (Eventually.of_forall fun n => ?_)
    simp_rw [row]
    have m : (∑ i ∈ Finset.range n, if i < n then (1:ℝ) else 0) =
        ∑ _i ∈ Finset.range n, (1:ℝ) :=
      Finset.sum_congr rfl fun _ hi => if_pos (Finset.mem_range.mp hi)
    rw [Finset.sum_range_succ,m]
    simp [reciprocal,idx]; field_simp; ring
  have e := tendsto_nhds_unique l (t.comp (tendsto_add_atTop_nat 1))
  norm_num [u] at e

abbrev AlternatingDenominatorVariationBound := @p228_l39 -- 228:39-45
abbrev SineBlockBeginningAtTwo := @p228_l46 -- 228:46-229:28
abbrev SineWithAlternatingDenominator := @example_4_3_21 -- 228:25-229:30
abbrev SineWithAlternatingQuadraticCorrection := @exercise_4_3_26_a -- 242:22-28
abbrev CosineHarmonicByTelescopingSines := @exercise_4_3_26_b -- 242:28-31
abbrev DivergenceBySummationByParts := @exercise_4_3_31 -- 242:64-74
abbrev SmallSineCannotRecurAtNextIndex := @hint_4_3_32_a -- 242:83-84
abbrev LowerMeanAbsoluteSine := @exercise_4_3_32_a -- 242:75-84
abbrev VanishingMeanHankelSquare := @exercise_4_3_41_a -- 244:3-13
abbrev MeanToeplitzSquareWithAbsoluteDifference := @exercise_4_3_41_b_corrected -- 244:14-22
abbrev ArbitraryNegativeIndexExtensionChangesTheMean := @exercise_4_3_41_b_counterexample -- 244:14-22

end Trench.IntroductionToRealAnalysis.Chapter04
