import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Tao.Analysis2.Chapter05.PolynomialApproximation
import Tao.Analysis2.Chapter04.ExpansionDerivative
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! PDF 107. The square root at zero cannot have an analytic extension.
Remark 5.0.1 reports a historical assertion. The unrestricted pointwise
reading would even cover the periodic indicator of the irrationals.
A Baire argument rules this out for any sequence of continuous partial sums. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Set Filter Topology
open scoped Classical

/-- Even agreement with the square root just to the right of zero,
including zero itself, rules out any local power series expansion. -/
theorem noSquareRootExpansion {E : Set ℝ} {f : ℝ → ℝ}
    (agrees : f =ᶠ[𝓝[Ici 0] 0] Real.sqrt) : ¬ RealAnalyticAt E f 0 := by
  rintro ⟨r, c, expansion⟩
  have center : (0 : ℝ) ∈ centered 0 r := memCentered.mpr (by simpa using expansion.1)
  have derivative := expansion.derivative center
  have atZero : f 0 = 0 := (agrees.eq_of_nhdsWithin self_mem_Ici).trans Real.sqrt_zero
  have productRule : HasDerivWithinAt (fun x : ℝ => f x * f x) 0 (Ici 0) 0 := by
    have square := derivative.mul derivative
    rw [atZero, mul_zero, zero_mul, zero_add] at square
    exact square.hasDerivWithinAt
  have identityRule : HasDerivWithinAt (fun x : ℝ => f x * f x) 1 (Ici 0) 0 := by
    apply (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [agrees, self_mem_nhdsWithin] with x squareRoot nonnegative
    rw [squareRoot, Real.mul_self_sqrt nonnegative]
  exact zero_ne_one ((uniqueDiffWithinAt_Ici 0).eq_deriv _ productRule identityRule)

theorem p107_l11 {f : ℝ → ℝ} (hf : ∀ x ≥ 0, f x = Real.sqrt x) :
    ¬ RealAnalyticAt univ f 0 := by
  apply noSquareRootExpansion
  filter_upwards [self_mem_nhdsWithin] with x nonnegative
  exact hf x nonnegative

abbrev SquareRootNoExpansionAtZero := @p107_l11

def irrationalIndicator (x : ℝ) : ℝ := if Irrational x then 1 else 0

theorem remark_5_0_1_periodic : Function.Periodic irrationalIndicator 1 := by
  intro x
  have he : Irrational (x+1) ↔ Irrational x := by
    simpa using (irrational_add_natCast_iff (x := x) (n := 1))
  simp only [irrationalIndicator,he]

abbrev IrrationalIndicatorPeriodic := remark_5_0_1_periodic

theorem remark_5_0_1 : ¬ ∃ F : ℕ → ℝ → ℝ, (∀ n, Continuous (F n)) ∧
    ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (irrationalIndicator x)) := by
  rintro ⟨F,hc,ht⟩
  let A (p : Bool × ℕ) := ⋂ k ≥ p.2,
    if p.1 then {x | (2:ℝ)/3 ≤ F k x} else {x | F k x ≤ (1:ℝ)/3}
  have closed (p : Bool × ℕ) : IsClosed (A p) := by
    apply isClosed_iInter
    intro k
    apply isClosed_iInter
    intro _
    split
    · exact isClosed_le continuous_const (hc k)
    · exact isClosed_le (hc k) continuous_const
  have cover : (⋃ p, A p) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : Irrational x
    · have h := ht x
      rw [irrationalIndicator,if_pos hx] at h
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (h.eventually (lt_mem_nhds (show (2:ℝ)/3 < 1 by norm_num)))
      exact mem_iUnion.mpr ⟨(true,N),mem_iInter₂.mpr (fun k hk => (hN k hk).le)⟩
    · have h := ht x
      rw [irrationalIndicator,if_neg hx] at h
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (h.eventually (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num)))
      exact mem_iUnion.mpr ⟨(false,N),mem_iInter₂.mpr (fun k hk => (hN k hk).le)⟩
  obtain ⟨⟨b,N⟩,hN⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  cases b with
  | false =>
    obtain ⟨y,hy⟩ := hN
    obtain ⟨x,hx,hi⟩ := mem_closure_iff.mp (dense_irrational y) _ isOpen_interior hy
    have hb : ∀ᶠ k in atTop, F k x ≤ (1:ℝ)/3 :=
      eventually_atTop.mpr ⟨N,fun k hk => mem_iInter₂.mp (interior_subset hx) k hk⟩
    have h := le_of_tendsto (ht x) hb
    norm_num [irrationalIndicator,show Irrational x from hi] at h
  | true =>
    have hd : Dense (range (fun q : ℚ => (q:ℝ))) := Rat.denseRange_cast
    obtain ⟨y,hy⟩ := hN
    obtain ⟨x,hx,hi⟩ := mem_closure_iff.mp (hd y) _ isOpen_interior hy
    have hb : ∀ᶠ k in atTop, (2:ℝ)/3 ≤ F k x :=
      eventually_atTop.mpr ⟨N,fun k hk => mem_iInter₂.mp (interior_subset hx) k hk⟩
    have h := ge_of_tendsto (ht x) hb
    have hn : ¬Irrational x := fun h => h hi
    norm_num [irrationalIndicator,hn] at h

abbrev HistoricalPointwiseClaimFails := remark_5_0_1

end

end Tao.Analysis2.Chapter05
