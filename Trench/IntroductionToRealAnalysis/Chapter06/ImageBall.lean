import Trench.IntroductionToRealAnalysis.Chapter06.Invertibility
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Metric Matrix
open scoped Topology RealInnerProductSpace
open Chapter05 (E)
variable {n : ℕ} {a x y : E n} {S : Set (E n)} {F : E n → E n} {ρ m : ℝ}

theorem p419_l16_counterexample (v : E n) (h : 1 < ‖v‖) :
    Regular (fun x => x+v) (ball (0:E n) 1) ∧
      (0:E n) ∈ ball (0:E n) 1 ∧ (0:E n) ∉ (fun x => x+v) '' ball (0:E n) 1 := by
  refine ⟨⟨isOpen_ball,fun _ _ _ _ e => add_right_cancel e,by fun_prop,fun x _ => ?_⟩,
    mem_ball_self one_pos,?_⟩
  · have d : D (fun x => x+v) x = 1 :=
      valueOfDerivative (by rw [act_one]; exact (hasFDerivAt_id _).add_const _)
    simp [J,p394_l40,d]
  · rintro ⟨x,m,e⟩
    rw [mem_ball,dist_zero_right,add_eq_zero_iff_eq_neg.mp e,norm_neg] at m
    exact h.not_ge m.le

theorem p416_l06 [NeZero n] (r : Regular F S) (p : 0 < ρ) (s : closedBall a ρ ⊆ S) :
    ∃ z ∈ sphere a ρ, 0 < ‖F z-F a‖ ∧ ∀ w ∈ sphere a ρ, ‖F z-F a‖ ≤ ‖F w-F a‖ := by
  have b : sphere a ρ ⊆ S := sphere_subset_closedBall.trans s
  obtain ⟨z,hz,l⟩ := (isCompact_sphere a ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr p.le)
    ((r.2.2.1.continuousOn.mono b).sub continuousOn_const).norm (f := fun z => ‖F z-F a‖)
  refine ⟨z,hz,norm_pos_iff.mpr (sub_ne_zero.mpr ?_),fun _ h => l h⟩
  intro h
  have e := r.2.1 (b hz) (s (mem_closedBall_self p.le)) h
  exact p.ne (by simpa [e] using mem_sphere.mp hz)

theorem p416_l19 (r : Regular F S) (p : 0 < ρ) (s : closedBall a ρ ⊆ S)
    (l : ∀ w ∈ sphere a ρ, m ≤ ‖F w-F a‖) (k : ‖y-F a‖ < m/2) :
    (∀ w ∈ sphere a ρ, m^2/4 ≤ ‖F w-y‖^2) ∧
    ∃ x ∈ ball a ρ, IsLocalMin (fun z => ‖F z-y‖^2) x := by
  have h (w) (hw : w ∈ sphere a ρ) : m^2/4 ≤ ‖F w-y‖^2 := by
    have t := norm_add_le (F w-y) (y-F a)
    rw [sub_add_sub_cancel] at t
    nlinarith [l w hw,norm_nonneg (y-F a)]
  refine ⟨h,Metric.exists_isLocalMin_mem_ball
    (((r.2.2.1.continuousOn.mono s).sub continuousOn_const).norm.pow 2)
    (mem_closedBall_self p.le) (fun w hw => lt_of_lt_of_le ?_ (h w hw))⟩
  rw [norm_sub_rev]; nlinarith [norm_nonneg (y-F a)]

theorem p417_l03 (r : Regular F S) (h : x ∈ S)
    (l : IsLocalMin (fun z => ‖F z-y‖^2) x) : F x = y := by
  obtain ⟨L,d⟩ := asEquiv ((r.2.2.1.contDiffAt (r.1.mem_nhds h)).differentiableAt one_ne_zero)
    (r.2.2.2 x h)
  have e := l.hasFDerivAt_eq_zero (d.sub_const y).norm_sq
  have z := congrArg (fun A : E n →L[ℝ] ℝ => A (L.symm (F x-y))) e
  simp [real_inner_self_eq_norm_sq] at z
  rw [← inner_sub_left,real_inner_self_eq_norm_sq] at z
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (F x-y)]))

theorem p417_l21 (r : Regular F S) (p : 0 < ρ) (s : closedBall a ρ ⊆ S)
    (l : ∀ w ∈ sphere a ρ, m ≤ ‖F w-F a‖) :
    ball (F a) (m/2) ⊆ F '' ball a ρ := by
  intro y hy
  rw [mem_ball,dist_eq_norm] at hy
  obtain ⟨x,hx,e⟩ := (p416_l19 r p s l hy).2
  exact ⟨x,hx,p417_l03 r (s (ball_subset_closedBall hx)) e⟩

theorem p419_l21 {G : E n → E n} (r : Regular F S) (l : LeftInvOn G F S) (h : x ∈ S)
    (i j : Fin n) : D G (F x) i j =
      ((D F x).updateCol i (fun k => (1 : Mat n n) k j)).det / J F x := by
  have e : D F x * D G (F x) = 1 := by
    rw [(theorem_6_3_3 r l).2 x h]
    exact (D F x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (r.2.2.2 x h))
  exact (theorem_6_1_14 (D F x) (r.2.2.2 x h) (fun k => D G (F x) k j) _).mp
    (funext fun k => congrArg (fun A : Mat n n => A k j) e) i

abbrev SourcePointOutsideTheInverseDomain := @p419_l16_counterexample -- 419:12-16
abbrev PositiveMinimumOnTheBoundingSphere := @p416_l06 -- 416:6-18
abbrev InteriorMinimumOfSquaredResidual := @p416_l19 -- 416:19-52
abbrev StationaryResidualMustVanish := @p417_l03 -- 417:3-21
abbrev QuantitativeBallInsideTheImage := @p417_l21 -- 417:21-23
abbrev EntriesOfTheInverseByColumnReplacement := @p419_l21 -- 419:21-30

end Trench.IntroductionToRealAnalysis.Chapter06
