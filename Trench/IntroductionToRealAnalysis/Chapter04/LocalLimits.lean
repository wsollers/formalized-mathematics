import Trench.IntroductionToRealAnalysis.Chapter04.Domains
import Trench.IntroductionToRealAnalysis.Chapter03.Envelopes

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open FunctionSums (PointwiseLimitOn PointwiseSeriesOn UniformLimitOn UniformSeriesOn FunctionPartialSum
  SinePowerTerm HarmonicSineTerm)
open scoped Topology
variable {u : ℕ → ℝ} {a b r : ℝ} {S : Set ℝ}

open Lebl.BasicAnalysis1.Chapter05 in
-- @264:24-26 FiniteDenominatorIndicatorsAndDirichletLimit
theorem exercise_4_4_3 (e : a < b) :
    (∀ n, RI (denominatorFlag n) a b) ∧ PW denominatorFlag dirichlet univ ∧ ¬RI dirichlet a b := by
  classical
  refine ⟨fun n => ?_,?_,fun h => ?_⟩
  · obtain ⟨M,k⟩ := exists_nat_gt (max (-a) b)
    have d := Lebl.BasicAnalysis1.Chapter03.boundedSmallDen (n+1) M
    apply (proposition_5_2_10 (g := denominatorFlag n)
      (lemma_5_2_7 (f := fun _ => 0) e.le continuousOn_const) d ?_).1
    rintro x ⟨hx,v⟩
    refine (if_neg ?_).symm
    rintro ⟨q,w,l⟩
    exact v ⟨⟨by linarith [le_max_left (-a) b,hx.1],by linarith [le_max_right (-a) b,hx.2]⟩,
      q,w,Nat.lt_succ_of_le l⟩
  · intro x hx
    have d := example_4_4_4 x hx
    by_cases p : x ∈ range ((↑) : ℚ → ℝ)
    · simpa [dirichlet,show ¬Irrational x from fun h => h p,indicator_of_mem p] using d
    simpa [dirichlet,show Irrational x from p,indicator_of_notMem p] using d
  · obtain ⟨_,l,t⟩ := Chapter03.example_3_1_5 e.le
    linarith [h.2.2]

-- @566:21-21 ReciprocalPowerRatioSeparatedAtBothUnitPoints
theorem answer_4_4_7_e (p : 0 < r) (q : r < 1)
    (h : ∀ x ∈ S, |x| ≤ r ∨ 1/r ≤ |x| ∨ x = 1) :
    UC (fun n x => (1+x^n)/(1+x^(2*n))) (fun x => if |x| ≤ 1 then 1 else 0) S := by
  have t := (example_4_1_8 r).1 (by rwa [abs_of_pos p])
  apply smallOn (by simpa using t.add (t.pow 2) : Lim (fun n => r^n+(r^n)^2) 0)
  filter_upwards with n x hx
  rw [show x^(2*n) = (x^n)^2 by rw [← pow_mul,mul_comm n]]
  have b (y : ℝ) (w : |y| ≤ r^n) :
      (|y|+|y|^2)/(1+y^2) ≤ r^n+(r^n)^2 :=
    (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))).trans (by gcongr)
  rcases h x hx with e|e|e
  · rw [if_pos (e.trans q.le),div_sub_one (by positivity),add_sub_add_left_eq_sub,abs_div,
      abs_of_pos (by positivity : 0 < 1+(x^n)^2)]
    apply le_trans _ (b (x^n) (by rw [abs_pow]; gcongr))
    exact div_le_div_of_nonneg_right (by rw [← abs_pow]; exact abs_sub _ _)
      (by positivity)
  · have l : 1 < |x| := lt_of_lt_of_le (one_lt_one_div p q) e
    have v := abs_pos.mp (one_pos.trans l)
    rw [if_neg l.not_ge,sub_zero,
      show (1+x^n)/(1+(x^n)^2) = ((x^n)⁻¹+((x^n)⁻¹)^2)/(1+((x^n)⁻¹)^2) by field_simp; ring,
      abs_div,abs_of_pos (by positivity : 0 < 1+((x^n)⁻¹)^2)]
    have d : |(x^n)⁻¹| ≤ r^n := by
      rw [abs_inv,abs_pow,← inv_pow]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ (by positivity) p).mpr
        (by simpa using e)) _
    apply le_trans _ (b _ d)
    exact div_le_div_of_nonneg_right (by rw [← abs_pow]; exact abs_add_le _ _) (by positivity)
  subst x; simp; positivity

-- @566:26-27 UnboundedProductDespiteUniformSineDecay
theorem answer_4_4_12_b :
    UC (fun n x => sin (x/n)) (fun _ => 0) (Ioc (0:ℝ) 1) ∧
    ∀ n : ℕ, 0 < n → ¬BddAbove ((fun x : ℝ => sin (x/n)*(1/x^2)) '' Ioc 0 1) := by
  constructor
  · apply smallOn invN
    filter_upwards [eventually_gt_atTop 0] with n hn x hx
    rw [sub_zero]
    apply abs_sin_le_abs.trans
    rw [abs_of_pos (div_pos hx.1 (by positivity))]
    exact div_le_div_of_nonneg_right hx.2 (by positivity)
  intro n hn
  have t : Tendsto (fun x : ℝ => x/n) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id.div_const (n:ℝ)).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have k := ((continuous_sinc.tendsto 0).comp t).div_const (n:ℝ)
  rw [sinc_zero] at k
  have z := tendsto_inv_nhdsGT_zero.atTop_mul_pos (by positivity : 0 < 1/(n:ℝ)) k
  rintro ⟨M,h⟩
  obtain ⟨x,hx,d⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and
    (z.eventually (eventually_gt_atTop M))).exists
  have w := hx.1
  apply (not_lt_of_ge (h (mem_image_of_mem _ hx)))
  convert d using 1
  simp only [Function.comp_apply,sinc_of_ne_zero (by positivity : x/(n:ℝ) ≠ 0)]
  field_simp

def localSum (F : ℕ → ℝ → ℝ) (x : ℝ) :=
  limUnder atTop (fun n => FunctionPartialSum F n x)

lemma fourierContinuity {A : ℕ → ℝ → ℝ} (h : Monotone u ∨ Antitone u) (t : Lim u 0)
    (c : ∀ i, Continuous (A i))
    (b : ∀ n x, sin (x/2) ≠ 0 → |FunctionPartialSum A n x| ≤ 1/|sin (x/2)|) :
    ∀ x, sin (x/2) ≠ 0 →
      let F := fun n x => A n x*u n
      OrderedSum (fun n => F n x) (localSum F x) ∧ ContinuousAt (localSum F) x := by
  intro x p F
  let s := {y : ℝ | |sin (x/2)|/2 < |sin (y/2)|}
  have w : s ∈ 𝓝 x := (show Continuous (fun y : ℝ => |sin (y/2)|) by fun_prop).continuousAt
    (x := x) |>.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr p)))
  have l : UC (fun i _ => u i) (fun _ => 0) s :=
    p229_l35.mpr fun ε he => by
      obtain ⟨N,d⟩ := definition_2_1_2.mp t ε he
      exact ⟨N,fun n hn _ _ => d n hn⟩
  obtain ⟨f,j⟩ := FunctionSums.monotoneFactors (A := A) (M := 1/(|sin (x/2)|/2))
    (fun n y hy => (b n y (abs_pos.mp ((half_pos (abs_pos.mpr p)).trans hy))).trans
      (one_div_le_one_div_of_le (half_pos (abs_pos.mpr p)) (le_of_lt hy))) (fun _ _ => h) l
  have v : UniformSeriesOn F (localSum F) s :=
    j.congr_right fun y hy => (j.tendsto_at hy).limUnder_eq.symm
  exact ⟨v.tendsto_at (mem_of_mem_nhds w),
    (theorem_4_4_18 v (mem_of_mem_nhds w) fun n =>
      ((c n).mul continuous_const).continuousWithinAt).continuousAt w⟩

-- @266:13-25 MonotoneFourierSeriesOffPeriodLattice
theorem exercise_4_4_24 (h : Monotone u ∨ Antitone u) (t : Lim u 0) :
    ∀ g ∈ ({sin,cos} : Set (ℝ → ℝ)), ∀ x, sin (x/2) ≠ 0 →
      let F := fun n x => g (idx n*x)*u n
      OrderedSum (fun n => F n x) (localSum F x) ∧ ContinuousAt (localSum F) x := by
  intro g hg
  refine fourierContinuity (A := fun n x => g (idx n*x)) h t ?_ ?_
  · simp only [mem_insert_iff,mem_singleton_iff] at hg
    rcases hg with rfl|rfl <;> intro n <;> fun_prop
  intro n x hx
  have z : 0 < |sin (x/2)| := abs_pos.mpr hx
  have e : 1/|sin (x/2)| = 2/|2*sin (x/2)| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; field_simp
  rw [e,le_div_iff₀ (abs_pos.mpr (mul_ne_zero two_ne_zero hx)),← abs_mul]
  simp only [mem_insert_iff,mem_singleton_iff] at hg
  rcases hg with rfl|rfl
  · change |(∑ i ∈ Finset.range n, sin (((i:ℝ)+1)*x))*(2*sin (x/2))| ≤ _
    rw [FunctionSums.sineSum _ _ hx,
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx)]
    exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (x/2),abs_cos_le_one ((2*n+1)*x/2)])
  change |prefixSum (fun i => cos (idx i*x)) n*(2*sin (x/2))| ≤ _
  rw [cosineTelescope]
  exact (abs_sub _ _).trans (by linarith [abs_sin_le_one (x/2),abs_sin_le_one ((n+1/2:ℝ)*x)])

-- @261:7-14 HarmonicSineContinuityAwayFromPeriods
theorem p261_l07 (x : ℝ) (h : sin (x/2) ≠ 0) :
    let F := fun n x => sin (idx n*x)*reciprocal n
    OrderedSum (fun n => F n x) (localSum F x) ∧ ContinuousAt (localSum F) x :=
  exercise_4_4_24 (.inr (fun _ _ k => one_div_le_one_div_of_le (idxPos _) (idxMono k)))
    example_2_1_4 sin (by simp) x h

abbrev FiniteDenominatorIndicatorsAndDirichletLimit := @exercise_4_4_3 -- 264:24-26
abbrev ReciprocalPowerRatioSeparatedAtBothUnitPoints := @answer_4_4_7_e -- 566:21-21
abbrev UnboundedProductDespiteUniformSineDecay := @answer_4_4_12_b -- 566:26-27
abbrev MonotoneFourierSeriesOffPeriodLattice := @exercise_4_4_24 -- 266:13-25
abbrev HarmonicSineContinuityAwayFromPeriods := @p261_l07 -- 261:7-14

end Trench.IntroductionToRealAnalysis.Chapter04
