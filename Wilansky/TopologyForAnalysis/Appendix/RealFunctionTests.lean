import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Wilansky.TopologyForAnalysis.Chapter04.PointwiseLimits
import Wilansky.TopologyForAnalysis.Chapter04.Tower
import Wilansky.TopologyForAnalysis.Chapter05.Connectedness
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Topology.ContinuousMap.Algebra

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology Chapter04 Chapter05

theorem p357_l47 {X : Type*} [TopologicalSpace X]
    (represent : ∀ g : X → EReal, LowerSemicontinuousExtended g →
      ∃ family : Set C(X,ℝ), ∀ x, g x = ⨆ f : family, (f.val x : EReal)) :
    CompletelyRegularSpace X := by
  apply problem_4_3_1.mpr
  intro x U near
  obtain ⟨V,inside,opened,hit⟩ := mem_nhds_iff.mp near
  obtain ⟨family,supremum⟩ := represent _ (problem_4_2_201_b opened)
  have positive : (↑(0 : ℝ) : EReal) < ⨆ f : family, (f.val x : EReal) := by
    rw [← supremum]
    exact EReal.coe_lt_coe_iff.mpr (by
      change (0 : ℝ) < V.indicator (fun _ => (1 : ℝ)) x
      rw [indicator_of_mem hit]; exact zero_lt_one)
  obtain ⟨f,above⟩ := lt_iSup_iff.mp positive
  apply problem_4_3_102 (EReal.coe_lt_coe_iff.mp above) f.val
  · intro y outside
    have bound := le_iSup (fun h : family => (h.val y : EReal)) f
    rw [← supremum] at bound
    have missing : y ∉ V := fun member => outside (inside member)
    have zero : RealIndicator V y = 0 := indicator_of_notMem missing _
    rw [zero] at bound
    exact EReal.coe_le_coe_iff.mp bound
  · rintro _ rfl; exact le_rfl
abbrev LowerSemicontinuousSupremaForceCompleteRegularity := @p357_l47

theorem p357_l50 : @T3Space Tower.Point Tower.topology ∧
    ¬ @CompletelyRegularSpace Tower.Point Tower.topology := by
  letI := Tower.topology
  haveI : T3Space Tower.Point := p081_l31_t3.1
  exact ⟨inferInstance,fun regular => p081_l31_t3.2 (p081_l13.mpr ⟨regular,inferInstance⟩)⟩
abbrev RegularTowerNotCompletelyRegular := p357_l50

theorem p358_l49 {f : ℝ → ℝ} (smooth : Differentiable ℝ f)
    {S : Set ℝ} (connected : IsPreconnected S) : IsPreconnected (deriv f '' S) := by
  apply (example_5_2_3 _).mpr
  apply ordConnected_of_Ioo
  rintro _ ⟨a,first,rfl⟩ _ ⟨b,second,rfl⟩ _ m ⟨lower,upper⟩
  rcases le_total a b with le | le
  · obtain ⟨c,between,value⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt
      (f' := deriv f) le (fun x _ => (smooth x).hasDerivAt.hasDerivWithinAt) lower upper
    exact ⟨c,connected.ordConnected.out first second (Ioo_subset_Icc_self between),value⟩
  · obtain ⟨c,between,value⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt
      (f' := deriv f) le (fun x _ => (smooth x).hasDerivAt.hasDerivWithinAt) upper lower
    exact ⟨c,connected.ordConnected.out second first (Ioo_subset_Icc_self between),value⟩
abbrev DerivativePreservesConnectedRealSets := @p358_l49

-- A maximal ideal is real when every residue class contains a constant.
theorem p373_l16 {X : Type*} [TopologicalSpace X] [T35Space X]
    (real : ∀ M : Ideal C(X,ℝ), M.IsMaximal → ∀ f : C(X,ℝ),
      ∃ c : ℝ, f - ContinuousMap.const X c ∈ M) : Pseudocompact X := by
  by_contra failure
  obtain ⟨f,unbounded⟩ := Chapter10.p212_l45 failure
  let tails : Ideal C(X,ℝ) := {
    carrier := {g | ∃ a : ℝ, ∀ x, a < f x → g x = 0}
    zero_mem' := ⟨0,fun _ _ => rfl⟩
    add_mem' := by
      rintro g h ⟨a,first⟩ ⟨b,second⟩
      refine ⟨max a b,fun x large => ?_⟩
      rw [ContinuousMap.add_apply,first x (max_lt_iff.mp large).1,
        second x (max_lt_iff.mp large).2,add_zero]
    smul_mem' := by
      rintro g h ⟨a,zero⟩
      refine ⟨a,fun x large => ?_⟩
      change g x * h x = 0
      rw [zero x large,mul_zero] }
  have proper : tails ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one tails).mpr
    rintro ⟨a,zero⟩
    obtain ⟨x,large⟩ := unbounded a
    exact one_ne_zero (show (1 : ℝ) = 0 from zero x large)
  obtain ⟨M,maximal,extendsTails⟩ := Ideal.exists_le_maximal tails proper
  obtain ⟨c,member⟩ := real M maximal f
  let d := f - ContinuousMap.const X c
  let g : C(X,ℝ) := ⟨fun x => (max 1 (d x))⁻¹,
    (continuous_const.max d.continuous).inv₀ fun x =>
      (zero_lt_one.trans_le (le_max_left (1 : ℝ) (d x))).ne'⟩
  -- Above c + 1 the truncated reciprocal is a genuine inverse modulo tails.
  have inverse : 1 - g * d ∈ tails := by
    refine ⟨c + 1,fun x large => ?_⟩
    have positive : 1 < d x := by change 1 < f x - c; linarith
    change 1 - (max 1 (d x))⁻¹ * d x = 0
    rw [max_eq_right positive.le,inv_mul_cancel₀ (zero_lt_one.trans positive).ne',sub_self]
  apply (Ideal.ne_top_iff_one M).mp maximal.ne_top
  have product : g * d ∈ M := M.mul_mem_left g member
  simpa only [sub_add_cancel] using M.add_mem (extendsTails inverse) product
abbrev RealMaximalIdealsForcePseudocompactness := @p373_l16

end Wilansky.TopologyForAnalysis.Appendix
