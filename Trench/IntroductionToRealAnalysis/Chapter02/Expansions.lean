import Trench.IntroductionToRealAnalysis.Chapter02.Convolution
import Trench.IntroductionToRealAnalysis.Chapter02.SeriesModels

/-! §2.5. Alternating logarithmic coefficients and real binomial coefficients. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Real Finset
variable {n : ℕ} {x : ℝ}

theorem logTower (n : ℕ) (p : 0 < x) :
    iteratedDeriv (n+1) log x = (-1:ℝ)^n*n.factorial/x^(n+1) ∧
    DifferentiableAt ℝ (iteratedDeriv n log) x := by
  induction n generalizing x with
  | zero => simpa [deriv_log,one_div] using (hasDerivAt_log p.ne').differentiableAt
  | succ n ih =>
    have t := (hasDerivAt_const x ((-1:ℝ)^n*n.factorial)).fun_div
      (hasDerivAt_pow (n+1) x) (pow_ne_zero _ p.ne')
    have d := t.congr_of_eventuallyEq (show iteratedDeriv (n+1) log =ᶠ[𝓝 x]
        (fun t => (-1:ℝ)^n*n.factorial/t^(n+1)) from
      eventuallyEq_of_mem (Ioi_mem_nhds p) fun _ hx => (ih hx).1)
    refine ⟨?_,d.differentiableAt⟩
    rw [iteratedDeriv_succ,d.deriv,Nat.factorial_succ]
    simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp; ring

theorem logPoint (n : ℕ) (p : 0 < x) : p082_l40 n log x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    exact ⟨(show ∀ᶠ y in 𝓝 x, 0 < y from Ioi_mem_nhds p).mono fun _ h => ih h,(logTower n p).2⟩

def logPrefix (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, (-1:ℝ)^i/((i:ℝ)+1)*(x-1)^(i+1)

-- @110:40-53 LogTaylorAtOne
theorem example_2_5_2 (n : ℕ) :
    (∀ x > 0, iteratedDeriv (n+1) log x = (-1:ℝ)^n*n.factorial/x^(n+1)) ∧
    p108_l19 log n 1 = logPrefix n := by
  refine ⟨fun _ h => (logTower _ h).1,?_⟩
  funext y
  rw [(p108_l27 ..).1,p107_l35,sum_range_succ']
  simp only [jet,iteratedDeriv_zero,log_one,zero_div,zero_mul,add_zero,logPrefix]
  refine sum_congr rfl fun i _ => ?_
  rw [(logTower _ one_pos).1,Nat.factorial_succ]
  push_cast; field_simp; simp

-- @110:53-62 LogRemainderWithDividedCoefficients
theorem p110_l53_corrected (n : ℕ) :
    Tendsto (fun x => (log x-logPrefix (n+1) x)/(x-1)^(n+1)) (𝓝[≠] 1) (𝓝 0) := by
  rw [← (example_2_5_2 _).2]
  exact theorem_2_5_1 (logPoint _ zero_lt_one)

-- @110:53-62 LogSecondOrderMismatch
theorem p110_l53_counterexample :
    Tendsto (fun x => (log x-((x-1)-2*(x-1)^2))/(x-1)^2) (𝓝[≠] 1) (𝓝 (3/2)) := by
  have t := (p110_l53_corrected 1).add_const (3/2)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 1)
  norm_num [logPrefix,sum_range_succ]
  field_simp [sub_ne_zero.mpr h]; ring

-- @111:3-17 RealBinomialCoefficient
def p111_l03 (q : ℝ) (n : ℕ) := (∏ i ∈ range n, (q-i))/(n.factorial:ℝ)

def binomialModel (q : ℝ) (x : ℝ) := (1+x)^q

theorem binomialTower (q : ℝ) (n : ℕ) (p : -1 < x) :
    iteratedDeriv n (binomialModel q) x = (∏ i ∈ range n, (q-i))*(1+x)^(q-n) ∧
    DifferentiableAt ℝ (iteratedDeriv n (binomialModel q)) x := by
  have eq (k : ℕ) (y : ℝ) (h : -1 < y) :
      iteratedDeriv k (binomialModel q) y = (∏ i ∈ range k, (q-i))*(1+y)^(q-k) := by
    induction k generalizing y with
    | zero => simp [binomialModel]
    | succ k ih =>
      have e : iteratedDeriv k (binomialModel q) =ᶠ[𝓝 y] fun z =>
          (∏ i ∈ range k, (q-i))*(1+z)^(q-k) :=
        eventuallyEq_of_mem (Ioi_mem_nhds h) fun _ hz => ih _ hz
      have d := (((hasDerivAt_id' y).const_add 1).rpow_const
        (p := q-k) (.inl (by linarith : 1+y ≠ 0))).const_mul (∏ i ∈ range k, (q-i))
      rw [iteratedDeriv_succ,(d.congr_of_eventuallyEq e).deriv,prod_range_succ]
      push_cast; rw [← sub_sub]; ring
  refine ⟨eq n x p,?_⟩
  have d := (((hasDerivAt_id' x).const_add 1).rpow_const
    (p := q-n) (.inl (by linarith : 1+x ≠ 0))).const_mul (∏ i ∈ range n, (q-i))
  exact (d.congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioi_mem_nhds p) fun _ hx => eq n _ hx)).differentiableAt

-- @110:63-111:51 RealPowerExpansion
theorem example_2_5_3 (q : ℝ) (n : ℕ) :
    (∀ x > -1, iteratedDeriv n (binomialModel q) x = (∏ i ∈ range n, (q-i))*(1+x)^(q-n)) ∧
    p108_l19 (binomialModel q) n 0 = p107_l35 (p111_l03 q) n 0 ∧
    Tendsto (fun x => ((1+x)^q - p107_l35 (p111_l03 q) n 0 x)/x^n) (𝓝[≠] 0) (𝓝 0) := by
  have point (j : ℕ) (x : ℝ) (p : -1 < x) : p082_l40 j (binomialModel q) x := by
    induction j generalizing x with
    | zero => trivial
    | succ j ih =>
      exact ⟨(eventually_mem_set.mpr (Ioi_mem_nhds p)).mono fun _ h => ih _ h,
        (binomialTower q j p).2⟩
  have e : p108_l19 (binomialModel q) n 0 = p107_l35 (p111_l03 q) n 0 := by
    rw [(p108_l27 ..).1]
    have k : jet (binomialModel q) 0 = p111_l03 q := by
      funext i; simp [jet,p111_l03,(binomialTower q i (by norm_num : (-1:ℝ) < 0)).1]
    rw [k]
  refine ⟨fun _ h => (binomialTower q n h).1,e,?_⟩
  rw [← e]
  cases n with
  | zero =>
    simpa [p108_l19,binomialModel] using
      (continuousAt_iff_punctured_nhds.mp
        (binomialTower q 0 (by norm_num : (-1:ℝ) < 0)).2.continuousAt).sub_const 1
  | succ n => simpa [binomialModel] using theorem_2_5_1 (point (n+1) 0 (by norm_num))

-- @111:52-60 IntegralPowersTerminate
theorem p111_l52 (m n : ℕ) :
    p111_l03 m n = m.choose n ∧
    (m ≤ n → ∀ x : ℝ, p108_l19 (binomialModel m) n 0 x = (1+x)^m) := by
  have coeff (k : ℕ) : p111_l03 m k = m.choose k := by
    have eq (j : ℕ) : (∏ i ∈ range j, ((m:ℝ)-i)) = m.descFactorial j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [prod_range_succ,ih,Nat.descFactorial_succ]
        by_cases h : j ≤ m
        · rw [Nat.cast_mul,Nat.cast_sub h,mul_comm]
        · have z : m.descFactorial j = 0 := Nat.eq_zero_of_not_pos
            (mt Nat.descFactorial_pos.mp h)
          simp [z]
    rw [p111_l03,eq,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
      mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨coeff n,fun h x => ?_⟩
  rw [(example_2_5_3 m n).2.1,p107_l35,show p111_l03 m = fun k => (m.choose k : ℝ)
    from funext coeff,add_comm (1:ℝ),add_pow]
  rw [← sum_subset (range_mono (Nat.succ_le_succ h)) (f := fun i => (m.choose i:ℝ)*(x-0)^i)
    (by intro i _ hi; simp only [Finset.mem_range] at hi; simp [Nat.choose_eq_zero_of_lt (by omega : m < i)])]
  simp [mul_comm]

abbrev LogTaylorAtOne := @example_2_5_2
abbrev LogRemainderWithDividedCoefficients := @p110_l53_corrected
abbrev LogSecondOrderMismatch := @p110_l53_counterexample
abbrev RealBinomialCoefficient := @p111_l03
abbrev RealPowerExpansion := @example_2_5_3
abbrev IntegralPowersTerminate := @p111_l52

end
end Trench.IntroductionToRealAnalysis.Chapter02
