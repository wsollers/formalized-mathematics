import Kinsey.TopologyOfSurfaces.Chapter03.Quotients
import Kinsey.TopologyOfSurfaces.Chapter01.Globe
import Mathlib.Tactic.FieldSimp

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Chapter01 Set Function Metric Topology Complex
noncomputable section

private lemma disc_bound (x : Disc) : normSq x.val ≤ 1 := by
  have h := x.property
  rw [mem_closedBall,dist_zero_right] at h
  exact le_of_not_gt fun k => h.not_gt (Complex.one_lt_normSq_iff.mp k)

def shrink (x : Disc) : ℝ := Real.sqrt (1 - normSq x.val)

lemma shrink_sq (x : Disc) : shrink x * shrink x = 1 - normSq x.val :=
  Real.mul_self_sqrt (sub_nonneg.mpr (disc_bound x))

def collapse (x : Disc) : Globe :=
  ⟨(((2 * shrink x : ℝ) : ℂ) * x.val,1 - 2 * normSq x.val), by
    change normSq (((2 * shrink x : ℝ) : ℂ) * x.val) + (1 - 2 * normSq x.val) ^ 2 = 1
    rw [normSq_mul,normSq_ofReal]
    nlinarith [congrArg (fun t : ℝ => 4 * t * normSq x.val) (shrink_sq x)]⟩

lemma collapse_cont : Continuous collapse := by
  have hn : Continuous (fun x : Disc => normSq x.val) :=
    continuous_normSq.comp continuous_subtype_val
  have hs : Continuous shrink := (continuous_const.sub hn).sqrt
  exact (((continuous_ofReal.comp (continuous_const.mul hs)).mul continuous_subtype_val).prodMk
    (continuous_const.sub (continuous_const.mul hn))).subtype_mk _

def sameAfterCollapse (x y : Disc) :=
  x = y ∨ (normSq x.val = 1 ∧ normSq y.val = 1)

lemma collapse_fiber (x y : Disc) : collapse x = collapse y ↔ sameAfterCollapse x y := by
  constructor
  · intro h
    have hv := congrArg (fun z : Globe => z.val.2) h
    change 1 - 2 * normSq x.val = 1 - 2 * normSq y.val at hv
    have hn : normSq x.val = normSq y.val := by linarith
    by_cases e : normSq x.val = 1
    · exact Or.inr ⟨e,hn.symm.trans e⟩
    have hp : 0 < shrink x := Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne (disc_bound x) e))
    have he : shrink y = shrink x := by unfold shrink; rw [hn]
    have hu := congrArg (fun z : Globe => z.val.1) h
    change ((2 * shrink x : ℝ) : ℂ) * x.val = ((2 * shrink y : ℝ) : ℂ) * y.val at hu
    rw [he] at hu
    exact Or.inl (Subtype.ext (mul_left_cancel₀ (ofReal_ne_zero.mpr (by positivity)) hu))
  · rintro (rfl | ⟨hx,hy⟩)
    · rfl
    · apply Subtype.ext
      simp [collapse,shrink,hx,hy]

lemma collapse_surj : Surjective collapse := by
  rintro ⟨⟨z,t⟩,h⟩
  change normSq z + t ^ 2 = 1 at h
  have heightBound : -1 ≤ t := by nlinarith [normSq_nonneg z]
  by_cases southPole : t = -1
  · subst t
    have hz : z = 0 := normSq_eq_zero.mp (by linarith)
    subst z
    refine ⟨rim 1,Subtype.ext ?_⟩
    norm_num [collapse,shrink,rim]
  let scale := Real.sqrt ((1 + t) / 2)
  have radicandPositive : 0 < (1 + t) / 2 := by
    linarith [lt_of_le_of_ne heightBound (Ne.symm southPole)]
  have scalePositive : 0 < scale := Real.sqrt_pos.mpr radicandPositive
  have scaleSquared : scale * scale = (1 + t) / 2 := Real.mul_self_sqrt radicandPositive.le
  let w : ℂ := z / ((2 * scale : ℝ) : ℂ)
  have radiusSquared : normSq w = (1 - t) / 2 := by
    dsimp only [w]
    rw [normSq_div,normSq_ofReal]
    apply (div_eq_iff (by positivity)).mpr
    nlinarith [congrArg (fun u : ℝ => 2 * (1 - t) * u) scaleSquared]
  have inDisc : w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,← not_lt,← one_lt_normSq_iff]
    linarith
  let x : Disc := ⟨w,inDisc⟩
  have recoverScale : shrink x = scale := by
    change Real.sqrt (1 - normSq w) = scale
    rw [show 1 - normSq w = (1+t)/2 by linarith]
  refine ⟨x,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change ((2 * shrink x : ℝ) : ℂ) * w = z
    rw [recoverScale]
    exact mul_div_cancel₀ z (ofReal_ne_zero.mpr (by positivity))
  · change 1 - 2 * normSq w = t
    linarith

theorem exercise_3_33_3 :
    (∀ x y, (Setoid.ker collapse).r x y ↔ sameAfterCollapse x y) ∧
    Nonempty (Quotient (Setoid.ker collapse) ≃ₜ Globe) :=
  ⟨collapse_fiber,⟨compactModel collapse_cont collapse_surj⟩⟩
abbrev DiscWithCollapsedRim := exercise_3_33_3

theorem exercise_3_34_3 (x : Disc) (U : Set Globe) :
    U ∈ 𝓝 (collapse x) ↔
      ∀ y, sameAfterCollapse y x → ∃ r > 0, ball y r ⊆ collapse ⁻¹' U := by
  simp_rw [model_nhds collapse_cont collapse_surj,collapse_fiber]
abbrev WholeRimNeighborhoods := exercise_3_34_3

end
end Kinsey.TopologyOfSurfaces.Chapter03
