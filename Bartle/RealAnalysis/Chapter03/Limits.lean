import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! §3.1. Index zero is padding, never one of the listed terms. -/
namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Set Topology

-- 65:9-11 SequenceIn
abbrev p065_l09 (S : Type*) := ℕ+ → S

-- 65:13-15 RealSequence
abbrev definition_3_1_1 := ℕ+ → ℝ

abbrev SeqR := ℕ → ℝ
abbrev Lim (u : SeqR) (a : ℝ) := Tendsto u atTop (𝓝 a)

-- 65:17-23 PositiveLabels
theorem p065_l17 (u : definition_3_1_1) :
    ∃ v : SeqR, ∀ i : ℕ+, v i = u i :=
  ⟨fun n => if h : 0 < n then u ⟨n,h⟩ else 0, fun ⟨n, hn⟩ => by simp [hn]⟩

-- 65:28-34 AlternatingRange
theorem p065_l28 :
    (fun n : ℕ => (-1 : ℝ)^n) '' Ici 1 = {-1,1} := by
  ext x
  constructor
  · rintro ⟨n,_,rfl⟩
    rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [h]
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩

-- 65:36-50 EvenReciprocals
theorem p065_l36 : [1,2,3,4].map (fun n : ℕ => 1/(2*(n:ℝ))) = [1/2,1/4,1/6,1/8] := by
  norm_num

-- 65:52-55 RecursionFromPrefix
theorem p065_l52 (a : ℝ) (F : ∀ n : ℕ, (Fin (n+1) → ℝ) → ℝ) :
    ∃ u : SeqR, u 1 = a ∧ ∀ n, u (n+2) = F n (fun i => u (i.val+1)) := by
  let f : SeqR := WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    match n with
    | 0 => a
    | k+1 => F k fun i => rec i.val i.isLt
  refine ⟨fun n => f (n-1), ?_, fun n => ?_⟩
  · change f 0 = a
    unfold f
    rw [WellFounded.fix_eq]
  · change f (n+1) = F n (fun i => f i.val)
    unfold f
    rw [WellFounded.fix_eq]

-- 65:57-59 ConstantTerms
abbrev example_3_1_2_a (b : ℝ) : SeqR := fun _ => b

-- 66:3-7 HalvingPowers
theorem example_3_1_2_b (b : ℝ) (n : ℕ) :
    b^(n+1) = b^n*b ∧ (1/2 : ℝ)^n = 1/2^n := ⟨pow_succ _ _, by rw [div_pow,one_pow]⟩

-- 66:8-14 EvenRecurrences
theorem example_3_1_2_c (u : SeqR) (h : u 1 = 2)
    (s : ∀ n ≥ 1, u (n+1) = u n + 2 ∨ u (n+1) = u 1 + u n) :
    ∀ n ≥ 1, u n = 2*n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ k hk ih => rcases s k hk with e|e <;> push_cast <;> linarith

-- 66:15-18 FibonacciStart
theorem example_3_1_2_d :
    (∀ n, Nat.fib (n+2) = Nat.fib n + Nat.fib (n+1)) ∧
    (List.range 10).map (fun i => Nat.fib (i+1)) = [1,1,2,3,5,8,13,21,34,55] :=
  ⟨fun _ => Nat.fib_add_two, by decide⟩

variable {u v : SeqR} {a b : ℝ}

-- 66:27-29 EpsilonLimit
theorem definition_3_1_3 : Lim u a ↔
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, |u n-a| < ε := by
  simp only [Lim, Metric.tendsto_nhds, Real.dist_eq, eventually_atTop]
  constructor
  · intro h ε he
    obtain ⟨k,hk⟩ := h ε he
    exact ⟨k+1, by omega, fun n hn => hk n (by omega)⟩
  · intro h ε he
    obtain ⟨k,_,hk⟩ := h ε he
    exact ⟨k,hk⟩

-- 66:31-32 Converges
abbrev p066_l31 (u : SeqR) := ∃ a, Lim u a

-- 66:31-32 Diverges
abbrev p066_l32 (u : SeqR) := ¬ p066_l31 u

-- 66:44-55 UniqueLimit
theorem theorem_3_1_4 (h : Lim u a) (g : Lim u b) : a = b := tendsto_nhds_unique h g

-- 67:10-28 EquivalentLimitTests
theorem theorem_3_1_5 :
    (Lim u a ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, a-ε < u n ∧ u n < a+ε) ∧
    (Lim u a ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, u n ∈ Metric.ball a ε) := by
  have H (x ε : ℝ) : |x-a| < ε ↔ a-ε < x ∧ x < a+ε := by
    rw [abs_lt]; constructor <;> intro h <;> constructor <;> linarith
  constructor
  · simp only [definition_3_1_3,H]
  · simp only [definition_3_1_3,Metric.mem_ball,Real.dist_eq]

-- 67:30-33 FiniteExceptions
theorem p067_l30 : Lim u a ↔ ∀ ε : ℝ, 0 < ε → {n | u n ∉ Metric.ball a ε}.Finite := by
  simp only [Lim,Metric.tendsto_nhds,Metric.mem_ball,← eventually_cofinite,Nat.cofinite_eq_atTop]

-- 67:35-41 ArbitraryContinuation
theorem p067_l35 (u : SeqR) (N : ℕ) (a : ℝ) :
    ∃ v : SeqR, (∀ n ≤ N, v n = u n) ∧ Lim v a :=
  ⟨fun n => if n ≤ N then u n else a, fun n h => if_pos h,
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop N] with n hn using
      (if_neg hn.not_ge).symm)⟩

-- 67:47-60 ReciprocalLimit
theorem example_3_1_6_a : Lim (fun n => 1/(n : ℝ)) 0 :=
  tendsto_one_div_atTop_nhds_zero_nat

theorem smallError (h : Lim v 0) (e : ∀ᶠ n in atTop, |u n-a| ≤ v n) : Lim u a := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [e,h.eventually (gt_mem_nhds he)] with n hn hn'
  rw [Real.dist_eq]
  exact hn.trans_lt hn'

-- 68:3-19 ReciprocalQuadratic
theorem example_3_1_6_b : Lim (fun n => 1/((n:ℝ)^2+1)) 0 := by
  apply smallError example_3_1_6_a
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [sub_zero,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by linarith) (by nlinarith)

-- 68:21-51 RatioThree
theorem example_3_1_6_c : Lim (fun n => (3*(n:ℝ)+2)/(n+1)) 3 := by
  apply smallError example_3_1_6_a
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show (3*(n:ℝ)+2)/(n+1)-3 = -(1/(n+1)) by field_simp; ring, abs_neg,
    abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

-- 68:52-82 LogPowerThreshold
theorem example_3_1_6_d (hb : 0 < b) (hb' : b < 1) :
    (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, b^n < ε ↔ Real.log ε / Real.log b < n) ∧
    Lim (fun n => b^n) 0 := by
  refine ⟨fun ε h n => ?_, tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb'⟩
  rw [← Real.log_lt_log_iff (pow_pos hb n) h,Real.log_pow,
    div_lt_iff_of_neg (Real.log_neg hb hb')]

-- 68:84-85 SharpPowerCutoff
theorem p068_l84 : (0.01:ℝ) ≤ 0.8^20 ∧ ∀ n : ℕ, 21 ≤ n → (0.8:ℝ)^n < 0.01 :=
  ⟨by norm_num, fun _ h => (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.8)
    (by norm_num) h).trans_lt (by norm_num)⟩

-- 68:87-95 StrictCutoffGame
theorem p068_l87 : Lim u a ↔ ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ n > K, |u n-a| < ε := by
  rw [definition_3_1_3]
  constructor <;> intro h ε he <;> obtain ⟨k,hk,e⟩ := h ε he
  · exact ⟨k,hk,fun n hn => e n hn.le⟩
  · exact ⟨k+1,by omega,fun n hn => e n hn⟩

-- 68:97-100 DefeatingALimit
theorem p068_l97 : ¬ Lim u a ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ∃ n ≥ k, ε ≤ |u n-a| := by
  simp only [Lim, Metric.tendsto_nhds, Real.dist_eq, eventually_atTop]
  push Not
  rfl

-- 69:3-11 EvenChallenge
theorem example_3_1_7 : ¬ Lim (fun n => 1 + (-1:ℝ)^n) 0 := by
  refine p068_l97.mpr ⟨1,one_pos,fun k => ⟨2*(k+1),by omega,?_⟩⟩
  norm_num [pow_mul]

-- 69:23-26 Tail
abbrev definition_3_1_8 (u : SeqR) (m : ℕ) : SeqR := fun n => u (n+m)

-- 69:28-29 ThirdTail
theorem p069_l28 (n : ℕ) : definition_3_1_8 (fun i => 2*i) 3 n = 2*(n:ℝ)+6 := by
  simp [definition_3_1_8]; ring

-- 69:31-45 DropPrefix
theorem theorem_3_1_9 (m : ℕ) : Lim (definition_3_1_8 u m) a ↔ Lim u a :=
  tendsto_add_atTop_iff_nat m

-- 69:47-52 Ultimately
theorem p069_l47 (P : ℝ → Prop) :
    (∀ᶠ n in atTop, P (u n)) ↔ ∃ m : ℕ, 1 ≤ m ∧ ∀ n ≥ 1, P (definition_3_1_8 u m n) := by
  rw [eventually_atTop]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m+1,by omega,fun n _ => h _ (by omega)⟩
  · rintro ⟨m,_,h⟩
    refine ⟨m+1,fun n hn => ?_⟩
    simpa [definition_3_1_8,Nat.sub_add_cancel (show m ≤ n by omega)] using h (n-m) (by omega)

-- 69:48-50 EventuallyConstantExamples
theorem p069_l48 :
    (∀ᶠ n : ℕ in atTop, min (n+2) 5 = 5) ∧
    ¬ ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, (if n%2 = 0 then 5 else 3) = c := by
  constructor
  · filter_upwards [eventually_ge_atTop 3] with n hn; omega
  · rintro ⟨c,h⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp h
    have h₁ := hk (2*k) (by omega)
    have h₂ := hk (2*k+1) (by omega)
    split_ifs at h₁ h₂ <;> omega

-- 70:3-15 ErrorComparison
theorem theorem_3_1_10 (h : Lim v 0) (_ : ∀ n ≥ 1, 0 < v n)
    {C : ℝ} (_ : 0 < C) {m : ℕ} (_ : 1 ≤ m) (s : ∀ n ≥ m, |u n-a| ≤ C*v n) : Lim u a :=
  smallError (v := fun n => C*v n) (by simpa using h.const_mul C) (eventually_atTop.mpr ⟨m,s⟩)

-- 70:19-42 LinearReciprocal
theorem example_3_1_11_a (ha : 0 < a) : Lim (fun n => 1/(1+n*a)) 0 := by
  apply smallError (tendsto_const_div_atTop_nhds_zero_nat (1/a))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sub_zero,abs_of_pos (by positivity)]
  field_simp
  linarith

-- 70:43-55 BernoulliPowerDecay
theorem example_3_1_11_b (h : 0 < b) (g : b < 1) : Lim (fun n => b^n) 0 := by
  have p : 0 < 1/b - 1 := by rw [sub_pos,lt_div_iff₀ h]; simpa
  apply smallError (example_3_1_11_a p)
  filter_upwards with n
  rw [sub_zero,abs_of_pos (pow_pos h _)]
  have t := one_add_mul_le_pow (show -2 ≤ 1/b-1 by linarith) n
  rw [show 1+(1/b-1) = 1/b by ring, div_pow, one_pow] at t
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp t

-- 70:57-60 ConservativeCutoff
theorem p070_l57 (n : ℕ) (hn : n ≥ 400) : 1/(1+(n:ℝ)*0.25) < 0.01 ∧ (0.8:ℝ)^n < 0.01 := by
  have h : (400:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith),p068_l84.2 n (by omega)⟩

-- 70:62-71:26 FixedBaseRoots
theorem example_3_1_11_c (ha : 0 < a) : Lim (fun n => a^(1/(n:ℝ))) 1 := by
  simpa [Function.comp_def] using (Real.continuousAt_const_rpow (b := 0) ha.ne').tendsto.comp
    example_3_1_6_a

-- 71:28-44 SelfRoots
theorem example_3_1_11_d : Lim (fun n => (n:ℝ)^(1/(n:ℝ))) 1 :=
  tendsto_rpow_div.comp tendsto_natCast_atTop_atTop

abbrev SequenceIn := @p065_l09
abbrev RealSequence := @definition_3_1_1
abbrev PositiveLabels := @p065_l17
abbrev AlternatingRange := @p065_l28
abbrev EvenReciprocals := @p065_l36
abbrev RecursionFromPrefix := @p065_l52
abbrev ConstantTerms := @example_3_1_2_a
abbrev HalvingPowers := @example_3_1_2_b
abbrev EvenRecurrences := @example_3_1_2_c
abbrev FibonacciStart := @example_3_1_2_d
abbrev EpsilonLimit := @definition_3_1_3
abbrev Converges := @p066_l31
abbrev Diverges := @p066_l32
abbrev UniqueLimit := @theorem_3_1_4
abbrev EquivalentLimitTests := @theorem_3_1_5
abbrev FiniteExceptions := @p067_l30
abbrev ArbitraryContinuation := @p067_l35
abbrev ReciprocalLimit := @example_3_1_6_a
abbrev ReciprocalQuadratic := @example_3_1_6_b
abbrev RatioThree := @example_3_1_6_c
abbrev LogPowerThreshold := @example_3_1_6_d
abbrev SharpPowerCutoff := @p068_l84
abbrev StrictCutoffGame := @p068_l87
abbrev DefeatingALimit := @p068_l97
abbrev EvenChallenge := @example_3_1_7
abbrev Tail := @definition_3_1_8
abbrev ThirdTail := @p069_l28
abbrev DropPrefix := @theorem_3_1_9
abbrev Ultimately := @p069_l47
abbrev EventuallyConstantExamples := @p069_l48
abbrev ErrorComparison := @theorem_3_1_10
abbrev LinearReciprocal := @example_3_1_11_a
abbrev BernoulliPowerDecay := @example_3_1_11_b
abbrev ConservativeCutoff := @p070_l57
abbrev FixedBaseRoots := @example_3_1_11_c
abbrev SelfRoots := @example_3_1_11_d

end
end Bartle.RealAnalysis.Chapter03
