import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Kuratowski

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace BoundedContinuousFunction lp
open scoped ENNReal
variable {M : Type*} [PseudoMetricSpace M]

theorem p165_l05 {X : Type*} [TopologicalSpace X] (f g : X →ᵇ ℝ) :
    ‖f‖ = ⨆ x, |f x| ∧ dist f g = ‖f - g‖ := by
  exact ⟨by simpa [Real.norm_eq_abs] using f.norm_eq_iSup_norm,dist_eq_norm _ _⟩
abbrev SupremumNormAndMetric := @p165_l05

def example_8_2_1_def (z x : M) : M →ᵇ ℝ :=
  mkOfBound ⟨fun t => dist x t - dist t z,by fun_prop⟩ (2 * dist x z) (by
    intro s t
    have bound (y : M) : |dist x y - dist y z| ≤ dist x z := by
      rw [dist_comm y z]; exact abs_dist_sub_le x z y
    change dist (dist x s - dist s z) (dist x t - dist t z) ≤ _
    rw [Real.dist_eq,two_mul]
    exact (abs_sub _ _).trans (add_le_add (bound s) (bound t)))
abbrev DistanceProfile := @example_8_2_1_def

theorem example_8_2_1 (z x y : M) :
    dist (DistanceProfile z x) (DistanceProfile z y) = dist x y := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro t
    change dist (dist x t - dist t z) (dist y t - dist t z) ≤ _
    rw [Real.dist_eq,sub_sub_sub_cancel_right]
    exact abs_dist_sub_le _ _ _
  · have atY := dist_coe_le_dist (f := DistanceProfile z x) (g := DistanceProfile z y) y
    change dist (dist x y - dist y z) (dist y y - dist y z) ≤ _ at atY
    simpa [Real.dist_eq,sub_sub_sub_cancel_right,abs_of_nonneg dist_nonneg] using atY
abbrev DistanceProfilesPreserveDistances := @example_8_2_1

theorem p165_l23 {X : Type*} [MetricSpace X] (z : X) :
    Isometry (DistanceProfile z) ∧ Function.Injective (DistanceProfile z) :=
  let law := Isometry.of_dist_eq (example_8_2_1 z)
  ⟨law,law.injective⟩
abbrev MetricProfilesIsometricallyEmbed := @p165_l23

theorem problem_8_2_103 :
    ∃ M : Type, ∃ _ : PseudoMetricSpace M, ∃ z : M,
      Isometry (DistanceProfile z) ∧ ¬ Function.Injective (DistanceProfile z) := by
  letI : PseudoMetricSpace Bool := PseudoMetricSpace.induced (fun _ => (0:ℝ)) inferInstance
  refine ⟨Bool,inferInstance,true,Isometry.of_dist_eq (example_8_2_1 true),fun injective => ?_⟩
  exact Bool.false_ne_true (injective (dist_eq_zero.mp
    ((example_8_2_1 true false true).trans (dist_self (0:ℝ)))))
abbrev SemimetricProfilesCanCoincide := problem_8_2_103

def problem_8_2_104_def (D : Set M) (z x : M) : D →ᵇ ℝ :=
  mkOfBound ⟨fun t => DistanceProfile z x t.val,
    (DistanceProfile z x).continuous.comp continuous_subtype_val⟩
    (2 * ‖DistanceProfile z x‖) (fun s t => (DistanceProfile z x).dist_le_two_norm _ _)
abbrev RestrictedProfile := @problem_8_2_104_def

theorem problem_8_2_104 {D : Set M} (dense : Dense D) (z x y : M) :
    dist (RestrictedProfile D z x) (RestrictedProfile D z y) = dist x y := by
  rw [← example_8_2_1 z x y]
  apply le_antisymm
  · exact (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t =>
      dist_coe_le_dist (f := DistanceProfile z x) (g := DistanceProfile z y) t.val
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    let bound := dist (RestrictedProfile D z x) (RestrictedProfile D z y)
    have closed := isClosed_le ((DistanceProfile z x).continuous.dist
      (DistanceProfile z y).continuous) (continuous_const (y := bound))
    exact fun t => closure_minimal (fun s member => dist_coe_le_dist
      (f := RestrictedProfile D z x) (g := RestrictedProfile D z y) ⟨s,member⟩) closed (dense t)
abbrev DenseSamplesDetermineProfileDistances := @problem_8_2_104

theorem problem_8_2_105 (X : Type*) [MetricSpace X] [SeparableSpace X] :
    ∃ f : X → ℓ^∞(ℕ, ℝ), Isometry f ∧ Function.Injective f :=
  ⟨kuratowskiEmbedding X,kuratowskiEmbedding.isometry X,(kuratowskiEmbedding.isometry X).injective⟩
abbrev SeparableMetricsEmbedInBoundedSequences := problem_8_2_105

end Wilansky.TopologyForAnalysis.Chapter08
