import Trench.IntroductionToRealAnalysis.Chapter04.Tests
import Lebl.BasicAnalysis1.Chapter06.Derivatives
import Lebl.BasicAnalysis1.Chapter06.BoundedConvergence
import Lebl.BasicAnalysis1.Chapter06.UniformExercises
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTestsFourier

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology ENNReal NNReal
variable {S : Set ℝ} {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b c r : ℝ}

-- @244:47-52 PointwiseFunctionLimit
abbrev definition_4_4_1 := @definition_6_1_1

lemma smallOn {d : ℕ → ℝ} (t : Lim d 0)
    (h : ∀ᶠ n in atTop, ∀ x ∈ S, |F n x - f x| ≤ d n) : UC F f S := by
  refine p229_l35.mpr fun ε he => eventually_atTop.mp ?_
  filter_upwards [h,t.eventually (gt_mem_nhds he)] with n hn e x hx
  exact (hn x hx).trans_lt e

def damped (n : ℕ) (x : ℝ) := x^n * exp (-(n:ℝ)*x)
-- @244:79-245:16 DampedMaximumAtOne
theorem example_4_4_2 (n : ℕ) : damped n 1 = exp (-(n:ℝ)) ∧
    ∀ x ∈ Ici (0:ℝ), |damped n x| ≤ exp (-(n:ℝ)) := by
  refine ⟨by simp [damped],fun x hx => ?_⟩
  have p : 0 ≤ x := hx
  have z : x ≤ exp (x-1) := by linarith [add_one_le_exp (x-1)]
  rw [damped,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p z n) (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_add]; congr 1; ring
-- @245:8-10 DampedPowerDerivative
theorem p245_l08 (n : ℕ) (x : ℝ) :
    HasDerivAt (damped (n+1))
      (((n:ℝ)+1)*x^n*exp (-((n:ℝ)+1)*x)*(1-x)) x := by
  apply (((hasDerivAt_id' x).pow (n+1)).mul
    (((hasDerivAt_id' x).const_mul (-(↑(n+1:ℕ):ℝ))).exp)).congr_deriv
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,Pi.mul_apply,Pi.pow_apply]; ring

-- @247:30-248:6 UniformExponentialDecay
theorem example_4_4_5 : UC damped (fun _ => 0) (Ici 0) := by
  apply smallOn (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  filter_upwards with n x hx
  simpa using (example_4_4_2 n).2 x hx

-- @248:3-10 ExplicitExponentialStrip
theorem p248_l03 {ε : ℝ} (p : 0 < ε) (n : ℕ) (h : -log ε < n) :
    ∀ x ∈ Ici (0:ℝ), |damped n x| < ε := by
  intro x hx
  exact ((example_4_4_2 n).2 x hx).trans_lt
    ((exp_lt_exp.mpr (show -(n:ℝ) < log ε by linarith)).trans_eq (exp_log p))

def peak (n : ℕ) (x : ℝ) : ℝ :=
  let t := (n:ℝ)*x
  n * max (-1) (min 1 (max (-2-t) (min t (2-t)))) * (if |t| ≤ 2 then 1 else 0)

lemma peakAway (n : ℕ) (x : ℝ) (h : 2 < n*|x|) : peak n x = 0 := by
  simp [peak,abs_mul,not_le.mpr h]
-- @245:17-46 PairedSpikesPointwise
theorem example_4_4_3 : PW peak (fun _ => 0) univ := by
  intro x _
  by_cases hx : x = 0
  · subst x; simp [peak,Lim]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2/|x|))] with n hn
  exact (peakAway n x ((div_lt_iff₀ (abs_pos.mpr hx)).mp hn)).symm

-- @245:47-53 RationalDenominatorCutoff
def p245_l47 (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if ∃ q : ℚ, (q:ℝ) = x ∧ q.den ≤ n then 1 else 0
abbrev denominatorFlag := p245_l47
-- @245:47-246:10 RationalIndicatorLimit
theorem example_4_4_4 : PW denominatorFlag ((Set.range ((↑) : ℚ → ℝ)).indicator (fun _ => 1)) univ := by
  intro x _
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [indicator_of_mem hx]
    obtain ⟨q,rfl⟩ := hx
    filter_upwards [eventually_ge_atTop q.den] with n hn
    exact (if_pos (show ∃ p : ℚ, (p:ℝ) = q ∧ p.den ≤ n from ⟨q,rfl,hn⟩)).symm
  · rw [indicator_of_notMem hx]
    filter_upwards with n
    exact (if_neg (show ¬∃ p : ℚ, (p:ℝ) = x ∧ p.den ≤ n by
      rintro ⟨p,h,_⟩; exact hx ⟨p,h⟩)).symm

-- @246:35-40 ExtendedUniformMagnitude
def p246_l35 (S : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ := ⨆ x ∈ S, ‖f x‖ₑ
lemma mag_le {d : ℝ≥0∞} (h : ∀ x ∈ S, ‖f x‖ₑ ≤ d) : p246_l35 S f ≤ d :=
  iSup_le fun x => iSup_le (h x)
lemma at_le_mag {x : ℝ} (hx : x ∈ S) (f : ℝ → ℝ) : ‖f x‖ₑ ≤ p246_l35 S f :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)
lemma magTriangle (S : Set ℝ) (f g : ℝ → ℝ) :
    p246_l35 S (f+g) ≤ p246_l35 S f + p246_l35 S g :=
  mag_le fun x hx => (enorm_add_le _ _).trans (add_le_add (at_le_mag hx f) (at_le_mag hx g))
lemma magDiff (S : Set ℝ) (f g : ℝ → ℝ) :
    p246_l35 S f - p246_l35 S g ≤ p246_l35 S (f-g) :=
  tsub_le_iff_right.mpr (by simpa using magTriangle S (f-g) g)
-- @246:41-46 ExtendedMagnitudeArithmetic
theorem lemma_4_4_2 (S : Set ℝ) (f g : ℝ → ℝ) :
    p246_l35 S (f+g) ≤ p246_l35 S f + p246_l35 S g ∧
    p246_l35 S (f*g) ≤ p246_l35 S f * p246_l35 S g ∧
    max (p246_l35 S f - p246_l35 S g) (p246_l35 S g - p246_l35 S f) ≤ p246_l35 S (f-g) := by
  refine ⟨magTriangle S f g,mag_le fun x hx => ?_,max_le (magDiff S f g) ?_⟩
  · rw [Pi.mul_apply,enorm_mul]
    exact mul_le_mul' (at_le_mag hx f) (at_le_mag hx g)
  · have h : p246_l35 S (g-f) = p246_l35 S (f-g) := by
      rw [← neg_sub f g]; simp only [p246_l35,Pi.neg_apply,enorm_neg]
    exact (magDiff S g f).trans_eq h

-- @247:3-12 UniformFunctionLimit
abbrev definition_4_4_3 := @definition_6_1_6
-- @247:13-19 UniformGraphStrip
abbrev p247_l13 := @p230_l05
-- @248:14-21 PointwiseEpsilonIndex
abbrev theorem_4_4_4_a := @proposition_6_1_5
-- @248:22-32 SimultaneousEpsilonIndex
abbrev theorem_4_4_4_b := @p229_l35
-- @249:3-5 UniformImpliesEachPoint
abbrev theorem_4_4_5 := @proposition_6_1_7
-- @249:8-19 OppositePeaksAndExactMagnitude
theorem p249_l08 (n : ℕ) (hn : 0 < n) :
    peak n (1/n) = n ∧ peak n (-1/n) = -(n:ℝ) ∧
      p246_l35 univ (peak n) = ENNReal.ofReal n := by
  have p : (n:ℝ) ≠ 0 := by positivity
  have a : peak n (1/n) = n := by norm_num [peak,mul_inv_cancel₀ p]
  have b : peak n (-1/n) = -(n:ℝ) := by
    rw [neg_div]; norm_num [peak,mul_inv_cancel₀ p]
  refine ⟨a,b,le_antisymm (mag_le fun x _ => ?_) ?_⟩
  · rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    unfold peak
    dsimp only
    split
    · rw [mul_one,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩)
    · simp
  · have t := at_le_mag (mem_univ (1/(n:ℝ))) (peak n)
    rw [a] at t; simpa [Real.enorm_eq_ofReal_abs] using t

-- @249:6-19 SpikeFailureAndExteriorUniformity
theorem example_4_4_6 : ¬ UC peak (fun _ => 0) univ ∧
    ∀ r : ℝ, 0 < r → UC peak (fun _ => 0) {x | r ≤ |x|} := by
  constructor
  · intro u
    obtain ⟨N,h⟩ := p229_l35.mp u 1 one_pos
    have e := h (N+1) (by omega) (1/((N:ℝ)+1)) (mem_univ _)
    have p : ((N:ℝ)+1)*(1/(N+1)) = 1 := by field_simp
    rw [← Nat.cast_add_one, (p249_l08 (N+1) (by omega)).1] at e
    norm_num [abs_of_pos (by positivity : 0 < (N:ℝ)+1)] at e
    linarith [Nat.cast_nonneg (α := ℝ) N]
  · intro r hr
    apply smallOn (d := fun _ => 0) tendsto_const_nhds
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (2/r))] with n hn x hx
    rw [peakAway n x (((div_lt_iff₀ hr).mp hn).trans_le
      (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)))]
    simp

-- @249:20-26 TouchingRaysCoverTheLine
theorem p249_l20_counterexample (r : ℝ) :
    ¬UC peak (fun _ => 0) (Iic r ∪ Ici r) := by
  have h : Iic r ∪ Ici r = (univ : Set ℝ) := by
    ext x
    exact iff_of_true (le_total x r) (mem_univ x)
  rw [h]
  exact example_4_4_6.1

-- @249:20-26 VanishingPeakErrorOutsideSymmetricCore
theorem p249_l20_corrected (hr : 0 < r) :
    UC peak (fun _ => 0) (Iic (-r) ∪ Ici r) ∧
    ∀ n : ℕ, 2/r < n → p246_l35 (Iic (-r) ∪ Ici r) (peak n) = 0 := by
  have h : Iic (-r) ∪ Ici r = {x | r ≤ |x|} := by
    ext x
    change x ≤ -r ∨ r ≤ x ↔ r ≤ |x|
    rcases le_total x 0 with k|k
    · rw [abs_of_nonpos k,or_iff_left (by linarith : ¬ r ≤ x)]
      constructor <;> intro z <;> linarith
    · rw [abs_of_nonneg k,or_iff_right (by linarith : ¬ x ≤ -r)]
  rw [h]
  refine ⟨example_4_4_6.2 r hr,fun n hn => le_antisymm (mag_le fun x hx => ?_) bot_le⟩
  rw [peakAway n x (((div_lt_iff₀ hr).mp hn).trans_le
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n))),enorm_zero]

def endpoint (x : ℝ) : ℝ := if x = 1 then 1 else 0
-- @249:27-46 PowersLoseUniformityAtOne
theorem example_4_4_7 : PW (fun n x => x^n) endpoint (Icc 0 1) ∧
    ¬ UC (fun n x => x^n) endpoint (Icc 0 1) ∧
    ∀ r : ℝ, 0 ≤ r → r < 1 → UC (fun n x => x^n) endpoint (Icc 0 r) := by
  refine ⟨fun x hx => ?_,fun h => ?_,fun r hr hr' => ?_⟩
  · by_cases z : x = 1
    · subst x; simp [endpoint,Lim]
    simpa [endpoint,z] using tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (lt_of_le_of_ne hx.2 z)
  · obtain ⟨n,w⟩ := p229_l35.mp h (1/2) (by norm_num)
    have u : Tendsto (fun x : ℝ => x^n) (𝓝[<] 1) (𝓝 1) := by
      simpa [Pi.pow_def] using ((continuous_id.pow n).continuousWithinAt (x := (1:ℝ)) (s := Iio 1)).tendsto
    obtain ⟨x,⟨hx,hx'⟩,e⟩ := (((eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).and
        (u.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))).exists
    change x < 1 at hx
    have k := (abs_lt.mp (w n le_rfl x ⟨hx'.le,hx.le⟩)).2
    simp [endpoint,ne_of_lt hx] at k
    exact (not_lt.mpr e.le) (by simpa using k)
  · apply smallOn (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')
    filter_upwards with n x hx
    simp only [endpoint,if_neg (ne_of_lt (hx.2.trans_lt hr')),sub_zero,abs_pow,abs_of_nonneg hx.1]
    exact pow_le_pow_left₀ hx.1 hx.2 n

-- @249:34-44 ExactPowerErrorsWithAndWithoutEndpoint
theorem p249_l41 (n : ℕ) (hr : 0 ≤ r) (h : r < 1) :
    let d := fun x => x^n - endpoint x
    p246_l35 (Icc 0 1) d = 1 ∧ p246_l35 (Icc 0 r) d = ENNReal.ofReal (r^n) := by
  intro d
  have e (x : ℝ) (p : 0 ≤ x) (q : x < 1) : ‖d x‖ₑ = ENNReal.ofReal (x^n) := by
    simp [d,endpoint,q.ne,Real.enorm_eq_ofReal_abs,abs_of_nonneg p,ENNReal.ofReal_pow p]
  refine ⟨le_antisymm (mag_le fun x hx => ?_) ?_,
    le_antisymm (mag_le fun x hx => ?_) ?_⟩
  · rcases eq_or_lt_of_le hx.2 with rfl|q
    · simp [d,endpoint]
    rw [e x hx.1 q]
    simpa using ENNReal.ofReal_le_ofReal (pow_le_one₀ hx.1 hx.2 (n := n))
  · have t : Tendsto (fun x : ℝ => ENNReal.ofReal (x^n)) (𝓝[<] 1) (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal
        ((continuous_id.pow n).continuousWithinAt (x := (1:ℝ)) (s := Iio 1))
    apply le_of_tendsto t
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    rw [← e x hx.1.le hx.2]
    exact at_le_mag (mem_Icc.mpr ⟨hx.1.le,hx.2.le⟩) d
  · rw [e x hx.1 (hx.2.trans_lt h)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.1 hx.2 n)
  · rw [← e r hr h]
    exact at_le_mag (right_mem_Icc.mpr hr) d

-- @249:45-46 UniformPowersOnClosedSubsetsBelowOne
theorem p249_l45 (c : IsClosed S) (h : S ⊆ Ico 0 1) :
    UC (fun n x => x^n) endpoint S := by
  rcases S.eq_empty_or_nonempty with rfl|k
  · exact p229_l35.mpr fun _ _ => ⟨0,by simp⟩
  have m := isCompact_Icc.of_isClosed_subset c (h.trans Ico_subset_Icc_self)
  obtain ⟨r,hr,b⟩ := m.exists_isMaxOn k continuousOn_id
  exact (example_4_4_7.2.2 r (h hr).1 (h hr).2).mono fun x hx => ⟨(h hx).1,b hx⟩

-- @250:3-250:54 UniformCauchyCriterion
abbrev theorem_4_4_6 := Bruckner.ElementaryRealAnalysis.Chapter09.theorem_9_12
-- @251:3-42 ContractiveFamilyConvergence
theorem example_4_4_8 (d : Differentiable ℝ g) (p : r < 1)
    (h : ∀ x, |deriv g x| ≤ r) (q : ∀ x, |f x| ≤ b) :
    ∃ z, g z = z ∧ UC (fun n x => g^[n] (f x)) (fun _ => z) univ := by
  obtain ⟨z,hz,_⟩ := (example_4_1_14 d p h).1
  have u := (abs_nonneg _).trans (h 0)
  let l : ℝ≥0 := ⟨r,u⟩
  have c : LipschitzWith l g := lipschitzWith_of_nnnorm_deriv_le d (fun x => by
    change ‖deriv g x‖ ≤ r; simpa [Real.norm_eq_abs] using h x)
  refine ⟨z,hz,smallOn (d := fun n => r^n*(b+|z|)) (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one u p).mul_const (b+|z|)) ?_⟩
  filter_upwards with n x _
  have k := (c.iterate n).dist_le_mul (f x) z
  rw [show g^[n] z = z from Function.IsFixedPt.iterate hz n,Real.dist_eq,Real.dist_eq,
    NNReal.coe_pow] at k
  exact k.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add_left (q x) _)) (pow_nonneg u _))
-- @252:6-27 UniformPointContinuity
theorem theorem_4_4_7 (u : UC F f S) (ha : a ∈ S)
    (h : ∀ n, ContinuousWithinAt (F n) S a) : ContinuousWithinAt f S a := by
  refine Metric.continuousWithinAt_iff.mpr fun ε he => ?_
  obtain ⟨n,w⟩ := p229_l35.mp u (ε/3) (by linarith)
  obtain ⟨δ,hδ,d⟩ := Metric.continuousWithinAt_iff.mp (h n) (ε/3) (by linarith)
  refine ⟨δ,hδ,fun x hx e => ?_⟩
  have v := d hx e
  rw [Real.dist_eq] at v ⊢
  have l := abs_sub_le (f x) (F n x) (f a)
  rw [abs_sub_comm (f x) (F n x)] at l
  linarith [abs_sub_le (F n x) (F n a) (f a),w n le_rfl x hx,w n le_rfl a ha]
-- @252:28-31 UniformLimitContinuity
abbrev corollary_4_4_8 := @theorem_6_2_2
-- @252:32-253:5 UniformRiemannIntegralLimit
abbrev theorem_4_4_9 := @theorem_6_2_4
open Lebl.BasicAnalysis1.Chapter05 in
-- @253:3-4 UniformIntegrationOfContinuousFunctions
theorem p253_l03 (p : a ≤ b) (h : ∀ n, ContinuousOn (F n) (Icc a b))
    (u : UC F f (Icc a b)) :
    RI f a b ∧ Lim (fun n => area (F n) a b) (area f a b) :=
  theorem_6_2_4 (fun n => lemma_5_2_7 p (h n)) u

-- @253:8-11 UniformLimitIsIntegrable
abbrev theorem_4_4_10_a := @theorem_6_2_4
-- @253:12-17 BoundedPointwiseRiemannLimit
abbrev theorem_4_4_10_b := @p236_l56
-- @253:47-254:49 UniformDerivativeAndAnchor
abbrev theorem_4_4_11 := @theorem_6_2_10
-- @254:3-14 RecoverFunctionFromDerivative
abbrev p254_l03 := @p240_l03

-- @264:21-23 PreserveNondecreasingFunctions
theorem exercise_4_4_2 (u : PW F f S) (m : ∀ n, MonotoneOn (F n) S) : MonotoneOn f S :=
  fun _ hx _ hy h => le_of_tendsto_of_tendsto (u _ hx) (u _ hy)
    (Eventually.of_forall fun n => m n hx hy h)
-- @264:27-28 MagnitudeExercise
abbrev exercise_4_4_4 := lemma_4_4_2
-- @264:44-47 RestrictUniformity
abbrev exercise_4_4_6_a := @exercise_6_1_3
-- @264:48-51 FiniteUnionUniformity
theorem exercise_4_4_6_b {ι : Type*} [Finite ι] {T : ι → Set ℝ}
    (h : ∀ i, UC F f (T i)) : UC F f (⋃ i, T i) := by
  refine p229_l35.mpr fun ε he => eventually_atTop.mp ?_
  have e : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ T i, |F n x-f x| < ε :=
    eventually_all.mpr fun i => eventually_atTop.mpr (p229_l35.mp (h i) ε he)
  filter_upwards [e] with n hn x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact hn i x hi
-- @264:52-55 CountableUnionFailure
theorem exercise_4_4_6_c : ∃ T : ℕ → Set ℝ,
    (∀ i, UC peak (fun _ => 0) (T i)) ∧ ¬ UC peak (fun _ => 0) (⋃ i, T i) := by
  refine ⟨fun i => {x | 1/idx i ≤ |x|},fun i => example_4_4_6.2 _ (by positivity),fun h => ?_⟩
  apply example_4_4_6.1
  refine p229_l35.mpr fun ε he => ?_
  obtain ⟨N,w⟩ := p229_l35.mp h ε he
  refine ⟨N,fun n hn x _ => ?_⟩
  by_cases hx : x = 0
  · simpa [hx,peak] using he
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (abs_pos.mpr hx))).exists
  exact w n hn x (mem_iUnion.mpr ⟨i,hi.le⟩)
-- @264:69-71 SumOfUniformFunctionLimits
abbrev exercise_4_4_11 := @exercise_6_1_5
-- @264:72-265:2 ProductOfBoundedUniformLimits
theorem exercise_4_4_12_a (u : UC F f S) (v : UC G g S)
    (h : ∀ x ∈ S, |f x| ≤ a) (k : ∀ x ∈ S, |g x| ≤ b) :
    UC (fun n x => F n x*G n x) (fun x => f x*g x) S := by
  refine p229_l35.mpr fun ε he => ?_
  let d := min 1 (ε/(|a|+|b|+2))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,w⟩ := p229_l35.mp u d hd
  obtain ⟨M,z⟩ := p229_l35.mp v d hd
  refine ⟨max N M,fun n hn x hx => ?_⟩
  have l := w n (le_trans (le_max_left _ _) hn) x hx
  have m := z n (le_trans (le_max_right _ _) hn) x hx
  have j : |G n x| ≤ |b|+1 := by
    linarith [abs_sub_abs_le_abs_sub (G n x) (g x),k x hx,le_abs_self b,show d ≤ 1 from min_le_left _ _]
  rw [show F n x*G n x-f x*g x = (F n x-f x)*G n x+f x*(G n x-g x) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul]
  have e : d*(|a|+|b|+2) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith [mul_le_mul l.le j (abs_nonneg _) hd.le,
    mul_le_mul ((h x hx).trans (le_abs_self _)) m.le (abs_nonneg _) (abs_nonneg _)]
-- @265:3-5 UnboundedLimitProductFailure
abbrev exercise_4_4_12_b := exercise_6_1_6

abbrev PointwiseFunctionLimit := @definition_4_4_1 -- 244:47-52
abbrev DampedMaximumAtOne := @example_4_4_2 -- 244:79-245:16
abbrev DampedPowerDerivative := @p245_l08 -- 245:8-10
abbrev UniformExponentialDecay := @example_4_4_5 -- 247:30-248:6
abbrev ExplicitExponentialStrip := @p248_l03 -- 248:3-10
abbrev PairedSpikesPointwise := @example_4_4_3 -- 245:17-46
abbrev RationalDenominatorCutoff := @p245_l47 -- 245:47-53
abbrev RationalIndicatorLimit := @example_4_4_4 -- 245:47-246:10
abbrev ExtendedUniformMagnitude := @p246_l35 -- 246:35-40
abbrev ExtendedMagnitudeArithmetic := @lemma_4_4_2 -- 246:41-46
abbrev UniformFunctionLimit := @definition_4_4_3 -- 247:3-12
abbrev UniformGraphStrip := @p247_l13 -- 247:13-19
abbrev PointwiseEpsilonIndex := @theorem_4_4_4_a -- 248:14-21
abbrev SimultaneousEpsilonIndex := @theorem_4_4_4_b -- 248:22-32
abbrev UniformImpliesEachPoint := @theorem_4_4_5 -- 249:3-5
abbrev OppositePeaksAndExactMagnitude := @p249_l08 -- 249:8-19
abbrev SpikeFailureAndExteriorUniformity := @example_4_4_6 -- 249:6-19
abbrev TouchingRaysCoverTheLine := @p249_l20_counterexample -- 249:20-26
abbrev VanishingPeakErrorOutsideSymmetricCore := @p249_l20_corrected -- 249:20-26
abbrev PowersLoseUniformityAtOne := @example_4_4_7 -- 249:27-46
abbrev ExactPowerErrorsWithAndWithoutEndpoint := @p249_l41 -- 249:34-44
abbrev UniformPowersOnClosedSubsetsBelowOne := @p249_l45 -- 249:45-46
abbrev UniformCauchyCriterion := @theorem_4_4_6 -- 250:3-250:54
abbrev ContractiveFamilyConvergence := @example_4_4_8 -- 251:3-42
abbrev UniformPointContinuity := @theorem_4_4_7 -- 252:6-27
abbrev UniformLimitContinuity := @corollary_4_4_8 -- 252:28-31
abbrev UniformRiemannIntegralLimit := @theorem_4_4_9 -- 252:32-253:5
abbrev UniformIntegrationOfContinuousFunctions := @p253_l03 -- 253:3-4
abbrev UniformLimitIsIntegrable := @theorem_4_4_10_a -- 253:8-11
abbrev BoundedPointwiseRiemannLimit := @theorem_4_4_10_b -- 253:12-17
abbrev UniformDerivativeAndAnchor := @theorem_4_4_11 -- 253:47-254:49
abbrev RecoverFunctionFromDerivative := @p254_l03 -- 254:3-14
abbrev PreserveNondecreasingFunctions := @exercise_4_4_2 -- 264:21-23
abbrev MagnitudeExercise := @exercise_4_4_4 -- 264:27-28
abbrev RestrictUniformity := @exercise_4_4_6_a -- 264:44-47
abbrev FiniteUnionUniformity := @exercise_4_4_6_b -- 264:48-51
abbrev CountableUnionFailure := @exercise_4_4_6_c -- 264:52-55
abbrev SumOfUniformFunctionLimits := @exercise_4_4_11 -- 264:69-71
abbrev ProductOfBoundedUniformLimits := @exercise_4_4_12_a -- 264:72-265:2
abbrev UnboundedLimitProductFailure := @exercise_4_4_12_b -- 265:3-5

end Trench.IntroductionToRealAnalysis.Chapter04
