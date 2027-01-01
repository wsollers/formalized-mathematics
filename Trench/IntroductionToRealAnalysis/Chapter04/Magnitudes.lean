import Trench.IntroductionToRealAnalysis.Chapter04.FunctionSeries
import Trench.IntroductionToRealAnalysis.Chapter04.FunctionLimits
import Lebl.BasicAnalysis1.Chapter05.Grids

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter05
open Lebl.BasicAnalysis1.Chapter06
open FunctionSums (PointwiseLimitOn PointwiseSeriesOn UniformLimitOn UniformSeriesOn FunctionPartialSum
  SinePowerTerm HarmonicSineTerm)
open scoped Topology ENNReal
variable {S : Set ℝ} {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b r : ℝ}

def movingBase (n : ℕ) (x : ℝ) := (1-n*x/((n:ℝ)+1))^((n:ℝ)/2)

-- @244:53-78 MovingBasePointwiseTrichotomy
theorem example_4_4_1 (x : ℝ) (p : x ≤ 1) :
    (x < 0 → Tendsto (fun n => movingBase n x) atTop atTop) ∧
    (x = 0 → Lim (fun n => movingBase n x) 1) ∧
    (0 < x → Lim (fun n => movingBase n x) 0) := by
  have e := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 2)
  have w (n : ℕ) (hn : 1 ≤ n) : (1:ℝ)/2 ≤ n/((n:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]; linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  refine ⟨fun h => ?_,by rintro rfl; simp [movingBase,Lim],fun h => ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop_of_base_gt_one
      (1-x/2) (by linarith)).comp e)
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply rpow_le_rpow (by linarith) _ (by positivity)
    rw [mul_div_right_comm]; nlinarith [w n hn]
  · refine squeeze_zero' (Eventually.of_forall fun n => rpow_nonneg ?_ _) ?_
      ((tendsto_rpow_atTop_of_base_lt_one (1-x/2) (by linarith) (by linarith)).comp e)
    · apply sub_nonneg.mpr; rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply rpow_le_rpow _ _ (by positivity)
    · apply sub_nonneg.mpr; rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [mul_div_right_comm]; nlinarith [w n hn]

-- @246:29-30 DiscontinuousPointwiseLimitAtOrigin
theorem p246_l29 :
    (∀ n, ContinuousOn (movingBase n) (Iic 1)) ∧
    PW movingBase (fun x => if x = 0 then 1 else 0) (Icc 0 1) ∧
    ¬ ContinuousWithinAt (fun x : ℝ => if x = 0 then (1:ℝ) else 0) (Icc 0 1) 0 := by
  refine ⟨fun n x hx => ?_,fun x hx => ?_,fun t => ?_⟩
  · have h : (n:ℝ)*x ≤ n := mul_le_of_le_one_right (by positivity) hx
    have b : 0 < 1-n*x/((n:ℝ)+1) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    exact ((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const _)).rpow_const
      (.inl b.ne')).continuousWithinAt
  · dsimp only; split
    · exact (example_4_4_1 x hx.2).2.1 ‹_›
    · exact (example_4_4_1 x hx.2).2.2 (lt_of_le_of_ne hx.1 (Ne.symm ‹_›))
  · have u : Tendsto reciprocal atTop (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨example_2_1_4,Eventually.of_forall fun n =>
        ⟨(p190_l26.1 n).le,(div_le_one (idxPos n)).mpr (by unfold idx; simp)⟩⟩
    have h := t.tendsto.comp u
    simp only [Function.comp_def,if_neg (p190_l26.1 _).ne',if_true] at h
    exact one_ne_zero (tendsto_nhds_unique h tendsto_const_nhds)

lemma normError (u : UC F f S) : Tendsto (fun n => p246_l35 S (F n-f)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge bot_le h).elim,fun b h => ?_⟩
  obtain ⟨d,p,q⟩ := exists_between h
  have k := ne_top_of_lt q
  have z := ENNReal.toReal_pos p.ne' k
  obtain ⟨N,t⟩ := p229_l35.mp u d.toReal z
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt (mag_le fun x hx => ?_) q
  rw [Pi.sub_apply,Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_toReal k]
  exact ENNReal.ofReal_le_ofReal (t n hn x hx).le

-- @247:3-11 UniformityByVanishingExtendedError
theorem p247_l03 : UC F f S ↔ Tendsto (fun n => p246_l35 S (F n-f)) atTop (𝓝 0) := by
  refine ⟨normError,fun t => p229_l35.mpr fun ε he => ?_⟩
  obtain ⟨N,k⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))
  refine ⟨N,fun n hn x hx => ?_⟩
  have w := (at_le_mag hx (F n-f)).trans_lt (k n hn)
  rwa [Pi.sub_apply,Real.enorm_eq_ofReal_abs,ENNReal.ofReal_lt_ofReal_iff he] at w

-- @264:64-65 ExtendedNormLimit
theorem exercise_4_4_9 (u : UC F f S) :
    Tendsto (fun n => p246_l35 S (F n)) atTop (𝓝 (p246_l35 S f)) := by
  have h := normError u
  have a := (ENNReal.tendsto_sub (.inr (by simp : (0:ℝ≥0∞) ≠ ∞))).comp
    ((tendsto_const_nhds (x := p246_l35 S f)).prodMk_nhds h)
  have b := h.add (tendsto_const_nhds (x := p246_l35 S f))
  simp only [tsub_zero,zero_add,Function.comp_def] at a b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le a b (fun n => ?_) (fun n => ?_)
  · rw [tsub_le_iff_right]
    simpa using magTriangle S (F n) (f-F n) |>.trans_eq
      (show p246_l35 S (F n) + p246_l35 S (f-F n) =
        p246_l35 S (F n) + p246_l35 S (F n-f) by rw [← neg_sub (F n) f]; simp only [p246_l35,Pi.neg_apply,enorm_neg])
  · simpa using magTriangle S (F n-f) f

-- @264:66-68 BoundedExactlyFiniteLimitingNorm
theorem exercise_4_4_10 (u : UC F f S) :
    (∃ M : ℝ, ∀ x ∈ S, |f x| ≤ M) ↔
    ∃ L < (∞:ℝ≥0∞), Tendsto (fun n => p246_l35 S (F n)) atTop (𝓝 L) := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨_,lt_of_le_of_lt (mag_le ?_) (ENNReal.ofReal_lt_top (r := M)),exercise_4_4_9 u⟩
    intro x hx; rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (h x hx)
  · rintro ⟨L,p,t⟩
    have h := tendsto_nhds_unique (exercise_4_4_9 u) t
    refine ⟨L.toReal,fun x hx => ?_⟩
    have k := at_le_mag hx f
    rw [h,Real.enorm_eq_ofReal_abs] at k
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono p.ne k

lemma integralError (p : RI f a b) (q : RI g a b)
    (h : ∀ x ∈ Icc a b, |f x-g x| ≤ r) : |area f a b-area g a b| ≤ r*(b-a) := by
  obtain ⟨k,e⟩ := p.sub q
  obtain ⟨l,w⟩ := proposition_5_1_10 k (m := -r) (M := r) fun x hx => abs_le.mp (h x hx)
  rw [e,neg_mul] at l
  rw [e] at w
  exact abs_le.mpr ⟨l,w⟩

-- @265:43-47 IntegralsCauchyByUniformError
theorem exercise_4_4_15 (p : ∀ n, RI (F n) a b) (u : UC F f (Icc a b)) :
    conv (fun n => area (F n) a b) := by
  have e := (p 0).1
  apply theorem_2_4_5.mp
  refine definition_2_4_1.mpr fun ε h => ?_
  let d := ε/(2*(b-a)+1)
  have w : 0 < 2*(b-a)+1 := by linarith
  have hd : 0 < d := div_pos h w
  obtain ⟨N,t⟩ := p229_l35.mp u d hd
  refine ⟨N,fun i hi j hj => lt_of_le_of_lt (integralError (p i) (p j) (r := 2*d) ?_) ?_⟩
  · intro x hx
    linarith [abs_sub_le (F i x) (f x) (F j x),t i hi x hx,t j hj x hx,abs_sub_comm (f x) (F j x)]
  · nlinarith [show d*(2*(b-a)+1) = ε from div_mul_cancel₀ _ w.ne']

-- @265:48-58 MonotoneUniformIntegralBySandwich
theorem exercise_4_4_16 (p : a ≤ b) (m : ∀ n, MonotoneOn (F n) (Icc a b))
    (u : UC F f (Icc a b)) : Lim (fun n => area (F n) a b) (area f a b) := by
  have q := exercise_5_2_14_a p (exercise_4_4_2 (fun x hx => u.tendsto_at hx) m)
  refine definition_2_1_2.mpr fun ε he => ?_
  have w : 0 < b-a+1 := by linarith
  let d := ε/(b-a+1)
  have hd := div_pos he w
  obtain ⟨N,t⟩ := p229_l35.mp u d hd
  refine ⟨N,fun n hn => lt_of_le_of_lt (integralError (exercise_5_2_14_a p (m n)) q
    fun x hx => (t n hn x hx).le) ?_⟩
  nlinarith [show d*(b-a+1) = ε from div_mul_cancel₀ _ w.ne']

-- @265:98-100 MovingSupportRefutesNormComparison
theorem exercise_4_4_19_b_counterexample :
    ∃ A B : ℕ → ℝ → ℝ, strongAbs A univ ∧ (∀ n, p246_l35 univ (B n) ≤ p246_l35 univ (A n)) ∧
      ¬strongAbs B univ := by
  let A := fun n : ℕ => fun x : ℝ => if x = n then reciprocal n else 0
  let B := fun n : ℕ => fun _ : ℝ => reciprocal n
  refine ⟨A,B,?_,fun n => mag_le (fun x _ => ?_),?_⟩
  · unfold strongAbs p257_l45
    rw [FunctionSums.blocks]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (example_2_1_4.eventually (gt_mem_nhds he))
    refine ⟨N,fun m hm n hn x _ => ?_⟩
    by_cases e : ∃ i ∈ Finset.Icc m n, x = (i:ℝ)
    · obtain ⟨i,p,rfl⟩ := e
      rw [Finset.sum_eq_single_of_mem i p]
      · simpa [A,abs_of_pos (p190_l26.1 i),abs_of_pos (idxPos i)] using hN i (hm.trans (Finset.mem_Icc.mp p).1)
      · intro j _ hj
        simp [A,Ne.symm hj]
    · push_neg at e
      simpa [Finset.sum_eq_zero (show ∀ i ∈ Finset.Icc m n, |A i x| = 0 by
        intro i p; simp [A,e i p])] using he
  · simpa [A,B] using at_le_mag (mem_univ (n:ℝ)) (A n)
  · rintro ⟨g,h⟩
    apply Ordered.harmonic
    refine ⟨g 0,?_⟩
    simpa only [B,abs_of_pos (p190_l26.1 _)] using! h.tendsto_at (mem_univ 0)

-- @566:20-20 BoundedTiltedSineDomains
theorem answer_4_4_7_d (h : ∃ r : ℝ, ∀ x ∈ S, |x| ≤ r) :
    UC (fun n x => sin ((1+1/(n:ℝ))*x)) sin S := by
  obtain ⟨r,q⟩ := h
  apply smallOn (divideIndex r)
  filter_upwards with n x hx
  apply (abs_sin_sub_sin_le _ _).trans
  rw [show (1+1/(n:ℝ))*x-x = x/n by ring,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right (q x hx) (Nat.cast_nonneg _)

-- @566:25-25 BoundedQuadraticShiftDomains
theorem answer_4_4_7_i (h : ∃ r : ℝ, ∀ x ∈ S, |x| ≤ r) :
    UC (fun n x => (x+n)^2/(x^2+(n:ℝ)^2)) (fun _ => 1) S := by
  obtain ⟨r,q⟩ := h
  apply smallOn (divideIndex (2*r))
  filter_upwards [eventually_gt_atTop 0] with n hn x hx
  have z : 0 < x^2+(n:ℝ)^2 := by positivity
  have p := (abs_nonneg x).trans (q x hx)
  rw [div_sub_one z.ne',show (x+n)^2-(x^2+(n:ℝ)^2) = 2*x*n by ring,
    abs_div,abs_mul,abs_mul,abs_of_pos z,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_pos (by norm_num : (0:ℝ)<2),div_le_div_iff₀ z (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (q x hx) (sq_nonneg (n:ℝ)),
    mul_nonneg p (sq_nonneg x)]

abbrev MovingBasePointwiseTrichotomy := @example_4_4_1 -- 244:53-78
abbrev DiscontinuousPointwiseLimitAtOrigin := @p246_l29 -- 246:29-30
abbrev UniformityByVanishingExtendedError := @p247_l03 -- 247:3-11
abbrev ExtendedNormLimit := @exercise_4_4_9 -- 264:64-65
abbrev BoundedExactlyFiniteLimitingNorm := @exercise_4_4_10 -- 264:66-68
abbrev IntegralsCauchyByUniformError := @exercise_4_4_15 -- 265:43-47
abbrev MonotoneUniformIntegralBySandwich := @exercise_4_4_16 -- 265:48-58
abbrev MovingSupportRefutesNormComparison := @exercise_4_4_19_b_counterexample -- 265:98-100
abbrev BoundedTiltedSineDomains := @answer_4_4_7_d -- 566:20-20
abbrev BoundedQuadraticShiftDomains := @answer_4_4_7_i -- 566:25-25

end Trench.IntroductionToRealAnalysis.Chapter04
