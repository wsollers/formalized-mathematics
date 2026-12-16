import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Projections
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.LocalInverse
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.ConvexBound

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {s : Set X} {a : X} {f : X → Y} {A : X →L[ℝ] Y} {P : Y →L[ℝ] Y}

theorem theorem_9_32_zero (hs : IsOpen s) (ha : a ∈ s)
    (h : ∀ x ∈ s, HasFDerivAt f (0 : X →L[ℝ] Y) x) : ∀ᶠ x in 𝓝 a, f x = f a := by
  obtain ⟨r,p,m⟩ := Metric.isOpen_iff.mp hs a ha
  filter_upwards [Metric.ball_mem_nhds a p] with x hx
  exact corollary_9_19 (convex_ball a r) (fun z hz => (h z (m hz)).differentiableAt)
    (fun z hz => (h z (m hz)).fderiv) (Metric.mem_ball_self p) hx
noncomputable abbrev RankZeroLocal := @theorem_9_32_zero

theorem theorem_9_32_section
    (r : LinearMap.range P.toLinearMap = LinearMap.range A.toLinearMap) :
    ∃ S : Y →L[ℝ] X, ∀ y, A (S y) = P y := by
  let D := A.toLinearMap
  obtain ⟨L, hL⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let Q := P.toLinearMap.codRestrict (LinearMap.range D) (fun y => by
    change P y ∈ LinearMap.range A.toLinearMap
    rw [← r]
    exact ⟨y,rfl⟩)
  exact ⟨(L.comp Q).toContinuousLinearMap, fun y =>
    congrArg Subtype.val (DFunLike.congr_fun hL (Q y))⟩
noncomputable abbrev RangeSection := @theorem_9_32_section

def helper_rank_change (A : X →L[ℝ] Y) (S : Y →L[ℝ] X) (f : X → Y) (x : X) :=
  x + S (f x - A x)
noncomputable abbrev RankReparametrization := @helper_rank_change

theorem theorem_9_32_change {S : Y →L[ℝ] X} (D : HasFDerivAt f A a)
    (h : ∀ y, A (S y) = P y) (p : ∀ x, P (A x) = A x) :
    HasFDerivAt (helper_rank_change A S f) (ContinuousLinearEquiv.refl ℝ X : X →L[ℝ] X) a ∧
    ∀ x, A (helper_rank_change A S f x) = P (f x) := by
  constructor
  · have q := (hasFDerivAt_id (𝕜 := ℝ) a).add (S.hasFDerivAt.comp a (D.sub A.hasFDerivAt))
    simp only [sub_self, ContinuousLinearMap.comp_zero, add_zero] at q
    exact q
  · intro x
    rw [helper_rank_change, map_add, h, map_sub, p, add_comm, sub_add_cancel]
noncomputable abbrev RankCoordinateChange := @theorem_9_32_change

theorem helper_kernel (D : X →L[ℝ] Y) (H : X →L[ℝ] X)
    (r : finrank ℝ (LinearMap.range D.toLinearMap) = finrank ℝ (LinearMap.range A.toLinearMap))
    (e : ∀ x, P (D (H x)) = A x) {v : X} (z : A v = 0) : D (H v) = 0 := by
  let B := D.toLinearMap.comp H.toLinearMap
  have t : LinearMap.range B ≤ LinearMap.range D.toLinearMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨H x,rfl⟩
  have q : LinearMap.ker B ≤ LinearMap.ker A.toLinearMap := by
    intro x hx
    change A x = 0
    change D (H x) = 0 at hx
    rw [← e, hx, map_zero]
  have E : LinearMap.ker B = LinearMap.ker A.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le q
    have b := B.finrank_range_add_finrank_ker
    have a := A.toLinearMap.finrank_range_add_finrank_ker
    have l := Submodule.finrank_mono t
    omega
  change v ∈ LinearMap.ker B
  rw [E]
  exact z
noncomputable abbrev KernelByRankNullity := @helper_kernel

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
