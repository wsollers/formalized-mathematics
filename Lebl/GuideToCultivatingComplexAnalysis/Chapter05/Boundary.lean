import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Inverses
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Modulus

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Metric Complex Bornology Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {f : ℂ → ℂ} {U S : Set ℂ}

theorem exercise_5_4_4 (s : closedBall (0:ℂ) 1 ⊆ U) (h : WithPoles f U S)
    (b : sphere (0:ℂ) 1 ⊆ Good f) (p : ∀ z ∈ sphere (0:ℂ) 1, 0 < (f z).re)
    (n : (0:ℂ) ∉ S) (e : f 0 = 0) : ∃ z ∈ ball (0:ℂ) 1, z ∈ S := by
  by_contra! a
  have d (z) (hz : z ∈ closedBall (0:ℂ) 1) : DifferentiableAt ℂ f z := by
    rcases (mem_closedBall.mp hz).lt_or_eq with l|l
    · exact h.2.2.2.1 z ⟨s hz,a z l⟩
    exact (b (mem_sphere.mpr l)).1.differentiableAt
  have D : DifferentiableOn ℂ (fun z => exp (-f z)) (closedBall 0 1) :=
    fun z hz => (d z hz).neg.cexp.differentiableWithinAt
  obtain ⟨z,hz,m⟩ := corollary_3_3_7 isBounded_ball ⟨0,mem_ball_self one_pos⟩
    (show DiffContOnCl ℂ (fun z => exp (-f z)) (ball 0 1) from
      ⟨D.mono ball_subset_closedBall,D.continuousOn.mono closure_ball_subset_closedBall⟩)
  rw [frontier_ball _ one_ne_zero] at hz
  have H := m 0 (subset_closure (mem_ball_self one_pos))
  rw [e,neg_zero,exp_zero,norm_one,norm_exp,neg_re] at H
  exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (p z hz))).not_ge H
abbrev PositiveBoundaryForcesPole := @exercise_5_4_4

theorem exercise_5_5_5 (o : IsOpen U) (c : IsConnected U) (b : IsBounded U)
    (d : Holomorphic f U) (n : ¬∃ w, ∀ z ∈ U, f z = w)
    (l : ∀ p ∈ frontier U, Tendsto (fun z => ‖f z‖) (𝓝[U] p) (𝓝 1)) :
    f '' U = ball 0 1 := by
  have D := (p027_l15 o).mp d
  have A (z) (hz : z ∈ U) : ‖f z‖ ≤ 1 :=
    exercise_3_3_19 o D (fun p hp _ h => (l p hp).eventually (gt_mem_nhds h))
      (fun j => (j b).elim) hz
  have M (z) (hz : z ∈ U) : ‖f z‖ < 1 := by
    refine lt_of_le_of_ne (A z hz) fun e => n ⟨f z,theorem_3_3_6 o c.isPreconnected D hz ?_⟩
    filter_upwards [o.mem_nhds hz] with w hw
    exact (A w hw).trans_eq e.symm
  refine Subset.antisymm (mapsTo_iff_image_subset.mp fun z hz => mem_ball_zero_iff.mpr (M z hz)) ?_
  intro w hw
  obtain ⟨p,hp⟩ := c.nonempty
  let r := max ‖f p‖ ‖w‖
  have H : r < 1 := max_lt (M p hp) (mem_ball_zero_iff.mp hw)
  let K := {z ∈ U | ‖f z‖ ≤ r}
  have E : closure K ⊆ U := by
    intro z hz
    by_contra j
    have V : z ∈ frontier U := ⟨closure_mono (show K ⊆ U from fun _ h => h.1) hz,
      fun h => j (interior_subset h)⟩
    haveI : NeBot (𝓝[K] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have L := (l z V).mono_left (nhdsWithin_mono z (show K ⊆ U from fun _ h => h.1))
    exact H.not_ge (le_of_tendsto L ((eventually_mem_set.mpr self_mem_nhdsWithin).mono
      fun _ h => h.2))
  have C := (b.subset (show K ⊆ U from fun _ h => h.1)).isCompact_closure.image_of_continuousOn
    ((proposition_2_1_3 d).mono E)
  have O := theorem_5_5_1 o c.isPreconnected d n U Subset.rfl o
  have sub : f '' closure K ⊆ f '' U := image_mono E
  have cover : closedBall (0:ℂ) r ⊆ (f '' closure K) ∪ (f '' U)ᶜ := by
    intro z hz
    refine or_iff_not_imp_right.mpr fun h => ?_
    obtain ⟨x,hx,rfl⟩ := not_not.mp h
    exact ⟨x,subset_closure ⟨hx,mem_closedBall_zero_iff.mp hz⟩,rfl⟩
  rcases isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_closedBall |>.mp
      (convex_closedBall (0:ℂ) r).isPreconnected _ _ C.isClosed O.isClosed_compl cover
      (Set.disjoint_left.mpr fun _ j k => k (sub j)) with u|u
  · exact sub (u (mem_closedBall_zero_iff.mpr (le_max_right _ _)))
  exact (u (mem_closedBall_zero_iff.mpr (le_max_left _ _)) (mem_image_of_mem _ hp)).elim
abbrev UnitBoundaryLimitSurjection := @exercise_5_5_5

lemma imNonnegDisc (d : Differentiable ℂ f) (m : ∀ z ∈ sphere (0:ℂ) 1, (f z).im = 0) :
    ∀ z ∈ ball (0:ℂ) 1, 0 ≤ (f z).im := by
  have D : Differentiable ℂ (fun z => exp (I*f z)) := by fun_prop
  obtain ⟨p,hp,a⟩ := corollary_3_3_7 isBounded_ball
    (show (ball (0:ℂ) 1).Nonempty from ⟨0,mem_ball_self one_pos⟩)
    ⟨D.differentiableOn,D.continuous.continuousOn⟩
  rw [frontier_ball _ one_ne_zero] at hp
  intro z hz
  have H := a z (subset_closure hz)
  simpa [norm_exp,mul_re,m p hp] using H

theorem exercise_5_5_6_circle (d : Differentiable ℂ f) (m : ∀ z ∈ sphere (0:ℂ) 1, (f z).im = 0) :
    ∃ w, ∀ z, f z = w := by
  by_contra n
  have u := theorem_5_5_1 isOpen_univ isPreconnected_univ (f := f) (fun z _ => d z)
    (fun h => n (by obtain ⟨w,b⟩ := h; exact ⟨w,fun z => b z trivial⟩))
    (ball 0 1) (subset_univ _) isOpen_ball
  obtain ⟨r,h,s⟩ := Metric.isOpen_iff.mp u _ (mem_image_of_mem f (mem_ball_self one_pos))
  have L := imNonnegDisc d m
  have N := imNonnegDisc (f := -f) d.neg (by intro z hz; simp [m z hz])
  obtain ⟨z,hz,e⟩ := s (show f 0 + (↑(r/2:ℝ))*I ∈ ball (f 0) r by
    simp [mem_ball,dist_eq_norm,norm_mul,abs_of_pos h,abs_of_pos (half_pos h),half_lt_self h])
  have v := N z hz
  simp [e,mul_im] at v
  linarith [L 0 (mem_ball_self one_pos)]
abbrev RealCircleEntireConstant := @exercise_5_5_6_circle

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
