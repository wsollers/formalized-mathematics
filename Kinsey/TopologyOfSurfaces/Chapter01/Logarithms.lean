import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter01
open Complex

lemma lift_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (x₀ : X) (f : X → ℂ) (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) : ∃ L : C(X, ℂ), ∀ x, exp (L x) = f x := by
  obtain ⟨L, ⟨-, hl⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (⟨f, hf⟩ : C(X, ℂ)) (a₀ := x₀) (e₀ := log (f x₀)) (exp_log (hn x₀)) hn
  exact ⟨L, fun x => congrFun hl x⟩

/-- Compare two lifts along a full turn, one periodic and one affine. -/
lemma no_power_log (n : ℕ) (hn : n ≠ 0) (g : Circle → ℂ) (hg : Continuous g)
    (h : ∀ z, exp (g z) = (z : ℂ) ^ n) : False := by
  let f (t : ℝ) := g (Circle.exp t)
  let k (t : ℝ) := g 1 + (n : ℂ) * ((t : ℂ) * I)
  have h₁ : exp (g 1) = 1 := by simpa using h 1
  have hk : Continuous k := by unfold k; fun_prop
  have he : f = k := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (hg.comp Circle.exp.continuous) hk ?_ 0 ?_
    · funext t
      apply Subtype.ext
      change exp (g (Circle.exp t)) = exp (g 1 + (n : ℂ) * ((t : ℂ) * I))
      rw [h, exp_add, h₁, one_mul, exp_nat_mul, Circle.coe_exp]
    · simp [f, k]
  have hp := congrFun he (2 * Real.pi)
  have hz : (n : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) = 0 := by
    apply add_left_cancel (a := g 1)
    simpa only [f, k, Circle.exp_two_pi, add_zero] using hp.symm
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn)
    (mul_ne_zero (ofReal_ne_zero.mpr Real.two_pi_pos.ne') I_ne_zero) hz

abbrev Disc := ↥(Metric.closedBall (0 : ℂ) 1)

def rim (z : Circle) : Disc := ⟨z, by simp [Metric.mem_closedBall, z.norm_coe]⟩

lemma rim_continuous : Continuous rim :=
  (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).subtype_mk _

lemma disk_log (f : Disc → ℂ) (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ L : C(Disc, ℂ), ∀ x, exp (L x) = f x := by
  letI : ContractibleSpace Disc := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  letI : LocallyPathConnectedSpace Disc :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  exact lift_log (rim 1) f hf hn

lemma annulus_not_disc : ¬ Nonempty ((Circle × unitInterval) ≃ₜ Disc) := by
  rintro ⟨e⟩
  let f (x : Disc) : ℂ := (e.symm x).1
  have hc : Continuous f :=
    (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).comp
      e.symm.continuous.fst
  obtain ⟨L, hl⟩ := disk_log f hc (fun x => Circle.coe_ne_zero _)
  refine no_power_log 1 one_ne_zero (fun z => L (e (z, 0))) (by fun_prop) ?_
  intro z
  rw [hl, pow_one]
  simp [f]

end Kinsey.TopologyOfSurfaces.Chapter01
