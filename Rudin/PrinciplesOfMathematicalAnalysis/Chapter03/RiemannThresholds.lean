import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannShuffle
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false

noncomputable def helper_prefix (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n,p i
noncomputable abbrev RealSequenceExclusivePrefixSum := @helper_prefix

theorem helper_prefix_shift (p : ℕ → ℝ) (k n : ℕ) :
    helper_prefix p (k+n)=helper_prefix p k+helper_prefix (fun i => p (k+i)) n := Finset.sum_range_add p k n
abbrev PrefixSumSplitsIntoInitialAndShiftedBlocks := @helper_prefix_shift

theorem helper_unbounded_shift (p : ℕ → ℝ) (hp : Tendsto (helper_prefix p) atTop atTop) (k : ℕ) :
    Tendsto (helper_prefix (fun i => p (k+i))) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have ht := hp.comp (tendsto_add_atTop_nat k)
  filter_upwards [ht.eventually_ge_atTop (b+helper_prefix p k)] with n hn
  change b+helper_prefix p k ≤ helper_prefix p (n+k) at hn
  rw [Nat.add_comm n k,helper_prefix_shift] at hn
  linarith
abbrev RemovingAFinitePrefixPreservesDivergenceToInfinity := @helper_unbounded_shift

def helper_riemann_transition (p q : ℕ → ℝ) (A B : ℝ) (s t : ℕ × ℕ) : Prop :=
  s.1 < t.1 ∧ s.2 < t.2 ∧
  B < helper_prefix p t.1-helper_prefix q s.2 ∧
  helper_prefix p t.1-helper_prefix q s.2 ≤
    max (helper_prefix p s.1-helper_prefix q s.2) B + p (t.1-1) ∧
  helper_prefix p t.1-helper_prefix q t.2 < A ∧
  min (helper_prefix p t.1-helper_prefix q s.2) A-q (t.2-1) ≤
    helper_prefix p t.1-helper_prefix q t.2
abbrev QuantitativeBoundsForOneAlternatingRiemannBlockPair := @helper_riemann_transition

theorem helper_riemann_transition_exists (p q : ℕ → ℝ)
    (hp : Tendsto (helper_prefix p) atTop atTop) (hq : Tendsto (helper_prefix q) atTop atTop)
    (A B : ℝ) (s : ℕ × ℕ) : ∃ t,helper_riemann_transition p q A B s t := by
  let c := helper_prefix p s.1-helper_prefix q s.2
  obtain ⟨m,hm0,hm,hmerr⟩ := helper_first_crossing (fun i => p (s.1+i)) (helper_unbounded_shift p hp s.1)
    c (max c B) (le_max_left _ _)
  let U := helper_prefix p (s.1+m)-helper_prefix q s.2
  have hU : U=c+helper_prefix (fun i => p (s.1+i)) m := by dsimp [U,c];rw [helper_prefix_shift];ring
  have hUB : B < U := (le_max_right c B).trans_lt (by simpa only [hU,helper_prefix] using hm)
  have hUerr : U ≤ max c B+p (s.1+m-1) := by
    have he : s.1+(m-1)=s.1+m-1 := by omega
    have hh := (le_abs_self (c+helper_prefix (fun i => p (s.1+i)) m-max c B)).trans hmerr
    rw [he] at hh
    linarith [hU]
  obtain ⟨n,hn0,hn,hnerr⟩ := helper_first_crossing (fun i => q (s.2+i)) (helper_unbounded_shift q hq s.2)
    (-U) (max (-U) (-A)) (le_max_left _ _)
  have hL : helper_prefix p (s.1+m)-helper_prefix q (s.2+n) = U-helper_prefix (fun i => q (s.2+i)) n := by
    dsimp [U]
    rw [helper_prefix_shift q]
    ring
  have hLA : helper_prefix p (s.1+m)-helper_prefix q (s.2+n) < A := by
    have h := le_max_right (-U) (-A)
    change max (-U) (-A) < -U+helper_prefix (fun i => q (s.2+i)) n at hn
    linarith [hL]
  have hLerr : min U A-q (s.2+n-1) ≤ helper_prefix p (s.1+m)-helper_prefix q (s.2+n) := by
    have he : s.2+(n-1)=s.2+n-1 := by omega
    have hh := (le_abs_self (-U+helper_prefix (fun i => q (s.2+i)) n-max (-U) (-A))).trans hnerr
    rw [he] at hh
    have hm : max (-U) (-A) = -min U A := by
      rcases le_total U A with h | h
      · rw [min_eq_left h,max_eq_left (by linarith)]
      · rw [min_eq_right h,max_eq_right (by linarith)]
    rw [hm] at hh
    linarith [hL]
  exact ⟨(s.1+m,s.2+n),by dsimp [helper_riemann_transition];exact ⟨by omega,by omega,hUB,hUerr,hLA,hLerr⟩⟩
abbrev FinitePositiveAndNegativeBlocksReachAnyTwoRealThresholds := @helper_riemann_transition_exists

noncomputable def helper_riemann_states (p q A B : ℕ → ℝ)
    (hp : Tendsto (helper_prefix p) atTop atTop) (hq : Tendsto (helper_prefix q) atTop atTop) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => Classical.choose (helper_riemann_transition_exists p q hp hq (A n) (B n) (helper_riemann_states p q A B hp hq n))
noncomputable abbrev RecursiveEndpointsOfThresholdCrossingBlocks := @helper_riemann_states

theorem helper_riemann_states_step (p q A B : ℕ → ℝ)
    (hp : Tendsto (helper_prefix p) atTop atTop) (hq : Tendsto (helper_prefix q) atTop atTop) (n : ℕ) :
    helper_riemann_transition p q (A n) (B n) (helper_riemann_states p q A B hp hq n)
      (helper_riemann_states p q A B hp hq (n+1)) :=
  Classical.choose_spec (helper_riemann_transition_exists p q hp hq (A n) (B n) (helper_riemann_states p q A B hp hq n))
abbrev RecursiveBlockEndpointsSatisfyTheCrossingBounds := @helper_riemann_states_step

theorem helper_riemann_states_strict (p q A B : ℕ → ℝ)
    (hp : Tendsto (helper_prefix p) atTop atTop) (hq : Tendsto (helper_prefix q) atTop atTop) :
    StrictMono (fun n => (helper_riemann_states p q A B hp hq n).1) ∧
    StrictMono (fun n => (helper_riemann_states p q A B hp hq n).2) := by
  constructor
  · exact strictMono_nat_of_lt_succ (fun n => (helper_riemann_states_step p q A B hp hq n).1)
  · exact strictMono_nat_of_lt_succ (fun n => (helper_riemann_states_step p q A B hp hq n).2.1)
abbrev ThresholdCrossingBlocksConsumeEveryPositiveAndNegativeIndex := @helper_riemann_states_strict
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
