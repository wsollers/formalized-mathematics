import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Separation.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Metric Chapter05

theorem problem_9_3_203_boundary {center : ℕ → ℂ} {radius : ℕ → ℝ} {z : ℂ} {r : ℝ}
    (apart : Pairwise fun i j => Disjoint (ball (center i) (radius i)) (ball (center j) (radius j)))
    (inside : (⋃ i, ball (center i) (radius i)) ⊆ closedBall z r)
    (n : ℕ) (positive : 0 < radius n) :
    ∃ x ∈ sphere (center n) (radius n), x ∈ closedBall z r \ ⋃ i, ball (center i) (radius i) := by
  obtain ⟨x, boundary⟩ := (NormedSpace.sphere_nonempty (x := center n)).mpr positive.le
  have adherent : x ∈ closure (ball (center n) (radius n)) := by
    rw [closure_ball _ positive.ne']
    exact sphere_subset_closedBall boundary
  refine ⟨x, boundary, closure_minimal ((subset_iUnion _ n).trans inside)
    isClosed_closedBall adherent, ?_⟩
  intro removed
  obtain ⟨i, hit⟩ := mem_iUnion.mp removed
  by_cases same : i = n
  · subst i
    exact (mem_ball.mp hit).ne (mem_sphere.mp boundary)
  obtain ⟨_, first, second⟩ := mem_closure_iff.mp adherent _ isOpen_ball hit
  exact disjoint_left.mp (apart same) first second
abbrev PositiveCellHasSurvivingCircumference := @problem_9_3_203_boundary

private theorem innerTangency {c z : ℂ} {s r : ℝ} (positive : 0 < s)
    (inside : closedBall c s ⊆ closedBall z r) (different : c ≠ z) :
    (sphere z r ∩ sphere c s).Subsingleton := by
  have length : 0 < ‖c - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr different)
  let scale := s / ‖c - z‖
  have nonneg : 0 ≤ scale := div_nonneg positive.le length.le
  have product : scale * ‖c - z‖ = s := div_mul_cancel₀ _ length.ne'
  have bound : s + ‖c - z‖ ≤ r := by
    have far : scale • (c - z) + c ∈ closedBall c s := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul_of_nonneg nonneg, product]
    have estimate := inside far
    rw [mem_closedBall, dist_eq_norm, add_sub_assoc] at estimate
    have radial : scale • (c - z) + (c - z) = (scale + 1) • (c - z) := by
      rw [add_smul, one_smul]
    rw [radial, norm_smul_of_nonneg (add_nonneg nonneg zero_le_one), add_mul, product,
      one_mul] at estimate
    exact estimate
  have direction {x : ℂ} (hit : x ∈ sphere z r ∩ sphere c s) :
      ‖c-z‖ • (x-c) = s • (c-z) := by
    have outer := mem_sphere.mp hit.1
    have inner := mem_sphere.mp hit.2
    rw [dist_eq_norm] at outer inner
    have aligned : ‖(x-c)+(c-z)‖ = ‖x-c‖ + ‖c-z‖ := by
      refine le_antisymm (norm_add_le ..) ?_
      rw [sub_add_sub_cancel, outer, inner]
      exact bound
    simpa only [inner] using norm_add_eq_iff_real.mp aligned
  intro x first y second
  exact sub_left_inj.mp ((smul_right_inj length.ne').mp
    ((direction first).trans (direction second).symm))

theorem problem_9_3_203_away {center : ℕ → ℂ} {radius : ℕ → ℝ} {z : ℂ} {r : ℝ}
    (positive : ∀ i, 0 < radius i) (outerPositive : 0 < r)
    (apart : Pairwise fun i j => Disjoint (ball (center i) (radius i)) (ball (center j) (radius j)))
    (inside : (⋃ i, ball (center i) (radius i)) ⊆ closedBall z r) :
    ∃ x ∈ closedBall z r \ ⋃ i, ball (center i) (radius i), ∀ i, x ∉ sphere (center i) (radius i) := by
  have strictlyInside (i : ℕ) : ball (center i) (radius i) ⊆ ball z r := by
    rw [← interior_closedBall _ outerPositive.ne']
    exact interior_maximal ((subset_iUnion _ i).trans inside) isOpen_ball
  let contact (i : ℕ) := sphere z r ∩ sphere (center i) (radius i)
  have unique (i : ℕ) : (contact i).Subsingleton := by
    by_cases same : center i = z
    · intro x hit
      have equal : radius i = r := by
        have inner := mem_sphere.mp hit.2
        rw [same] at inner
        exact inner.symm.trans (mem_sphere.mp hit.1)
      have member := mem_ball_self (x := center (i+1)) (positive (i+1))
      have other := strictlyInside (i+1) member
      rw [← same, ← equal] at other
      exact (disjoint_left.mp (apart (Nat.ne_of_lt (Nat.lt_succ_self i))) other member).elim
    · apply innerTangency (positive i) _ same
      rw [← closure_ball _ (positive i).ne']
      exact closure_minimal ((subset_iUnion _ i).trans inside) isClosed_closedBall
  have large : ¬ (sphere z r).Countable := by
    intro small
    have single := small.isTotallyDisconnected _ Subset.rfl (isPreconnected_sphere (by simp) z r)
    have right : z + (r:ℂ) ∈ sphere z r := by
      simp [mem_sphere, dist_eq_norm, abs_of_pos outerPositive]
    have left : z + (-(r:ℂ)) ∈ sphere z r := by
      simp [mem_sphere, dist_eq_norm, abs_of_pos outerPositive]
    have opposed := congrArg Complex.re (add_left_cancel (single right left))
    simp only [Complex.ofReal_re, Complex.neg_re] at opposed
    linarith
  obtain ⟨x, boundary, avoids⟩ := not_subset.mp (show ¬ sphere z r ⊆ ⋃ i, contact i from
    fun covers => large ((countable_iUnion fun i => (unique i).countable).mono covers))
  refine ⟨x, ⟨sphere_subset_closedBall boundary, ?_⟩, fun i hits =>
    avoids (mem_iUnion.mpr ⟨i, boundary, hits⟩)⟩
  intro removed
  obtain ⟨i, member⟩ := mem_iUnion.mp removed
  exact (mem_ball.mp (strictlyInside i member)).ne (mem_sphere.mp boundary)
abbrev OuterPointAvoidsEveryInnerCircumference := @problem_9_3_203_away

-- The chapter 2 convention allows a cell of radius zero.
theorem problem_9_3_203_counterexample :
    ∃ (center : ℕ → ℂ) (radius : ℕ → ℝ),
      Pairwise (fun i j => Disjoint (ball (center i) (radius i)) (ball (center j) (radius j))) ∧
      (⋃ i, ball (center i) (radius i)) ⊆ closedBall (0:ℂ) 1 ∧
      closure (⋃ i, ball (center i) (radius i)) = closedBall (0:ℂ) 1 ∧
      Homogeneous (↥(closedBall (0:ℂ) 1 \ ⋃ i, ball (center i) (radius i))) := by
  let radius (n : ℕ) : ℝ := if n = 0 then 1 else 0
  have fills : (⋃ n, ball (0:ℂ) (radius n)) = ball (0:ℂ) 1 := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro n
      apply ball_subset_ball
      unfold radius
      split <;> norm_num
    · exact subset_iUnion (fun n => ball (0:ℂ) (radius n)) 0
  refine ⟨fun _ => 0, radius, ?_, by rw [fills]; exact ball_subset_closedBall,
    by rw [fills, closure_ball _ one_ne_zero], ?_⟩
  · intro i j different
    by_cases first : i = 0
    · subst i; simp [radius, Ne.symm different]
    · simp [radius, first]
  · rw [fills, closedBall_sdiff_ball]
    change Homogeneous Circle
    intro x y
    refine ⟨Homeomorph.mulLeft (y * x⁻¹), ?_⟩
    change y * x⁻¹ * x = y
    simp [mul_assoc]
abbrev EmptyCellsCanLeaveAHomogeneousCircle := problem_9_3_203_counterexample

end Wilansky.TopologyForAnalysis.Chapter09
