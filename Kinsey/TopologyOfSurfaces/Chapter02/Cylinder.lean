import Kinsey.TopologyOfSurfaces.Chapter02.Relative
import Mathlib.Tactic.FieldSimp

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set
noncomputable section

-- Height runs from -1 to 1. A radius-one ball at (1,0,t) is cut by the cylinder.
def patch (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1^2 + p.2.1^2 = 1 ∧ p.2.2 ∈ Icc (-1) 1 ∧
    (p.1 - 1)^2 + p.2.1^2 + (p.2.2 - t)^2 < 1}

def planar (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1^2 + p.2^2 < 1 ∧ t + p.2 ∈ Icc (-1) 1}

private def warp (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - p.1^2/2, p.1 * Real.sqrt (1 - p.1^2/4), t + p.2)

private def flatten (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.2.1 / Real.sqrt ((1+p.1)/2), p.2.2 - t)

private lemma positiveRoot {t : ℝ} (p : patch t) : 0 < (1 + p.val.1)/2 := by
  obtain ⟨h,_,k⟩ := p.property
  nlinarith [sq_nonneg (p.val.2.2 - t)]

private lemma fromPatch {t : ℝ} (p : patch t) :
    (flatten t p).1^2 = 2 * (1 - p.val.1) := by
  have h := positiveRoot p
  have e := p.property.1
  change p.val.1^2 + p.val.2.1^2 = 1 at e
  change (p.val.2.1 / Real.sqrt ((1+p.val.1)/2))^2 = _
  rw [div_pow, Real.sq_sqrt h.le, div_eq_iff h.ne']
  nlinarith

private def cylinderChart (t : ℝ) : planar t ≃ₜ patch t where
  toFun p := ⟨warp t p, by
    obtain ⟨hp,ht⟩ := p.property
    have h : 0 ≤ 1 - p.val.1^2 / 4 := by nlinarith [sq_nonneg p.val.2]
    simp only [patch, mem_setOf_eq, warp, mul_pow, Real.sq_sqrt h]
    exact ⟨by ring, ht, by linarith⟩⟩
  invFun p := ⟨flatten t p, by
    obtain ⟨hc,ht,hb⟩ := p.property
    refine ⟨?_, by simpa [flatten] using ht⟩
    rw [fromPatch]
    change 2 * (1 - p.val.1) + (p.val.2.2 - t)^2 < 1
    linarith⟩
  left_inv p := by
    have h : 0 < 1 - p.val.1^2 / 4 := by nlinarith [p.property.1, sq_nonneg p.val.2]
    apply Subtype.ext
    change flatten t (warp t p) = p.val
    simp [flatten, warp, show (1 + (1 - p.val.1^2 / 2))/2 = 1 - p.val.1^2/4 by ring,
      (Real.sqrt_pos.2 h).ne']
  right_inv p := by
    apply Subtype.ext
    change warp t (flatten t p) = p.val
    have e := fromPatch p
    have k : 1 - (flatten t p).1^2/4 = (1+p.val.1)/2 := by linarith
    unfold warp
    rw [k]
    refine Prod.ext (by dsimp; linarith) (Prod.ext ?_ ?_)
    · exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (positiveRoot p)).ne'
    · simp [flatten]
  continuous_toFun := by unfold warp; fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold flatten
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun p => (Real.sqrt_pos.2 (positiveRoot p)).ne')).prodMk (by fun_prop)

theorem figure_2_9 :
    Nonempty (↥{p : ℝ × ℝ | p.1^2 + p.2^2 < 1} ≃ₜ patch 0) ∧
    Nonempty (↥{p : ℝ × ℝ | p.1^2 + p.2^2 < 1 ∧ p.2 ≤ 0} ≃ₜ patch 1) := by
  have h (p : ℝ × ℝ) (hp : p.1^2 + p.2^2 < 1) : -1 < p.2 ∧ p.2 < 1 := by
    constructor <;> nlinarith [sq_nonneg p.1]
  have e : planar 0 = {p : ℝ × ℝ | p.1^2 + p.2^2 < 1} := by
    ext p
    exact ⟨fun hp => hp.1, fun hp => ⟨hp, by
      rw [zero_add]; exact ⟨(h p hp).1.le,(h p hp).2.le⟩⟩⟩
  have k : planar 1 = {p : ℝ × ℝ | p.1^2 + p.2^2 < 1 ∧ p.2 ≤ 0} := by
    ext p
    simp only [planar, mem_setOf_eq, mem_Icc]
    exact and_congr_right fun hp => ⟨fun hh => by linarith [hh.2],
      fun hh => by constructor <;> linarith [(h p hp).1]⟩
  rw [← e, ← k]
  exact ⟨⟨cylinderChart 0⟩, ⟨cylinderChart 1⟩⟩
abbrev CylinderDiscAndHalfDisc := figure_2_9

end
end Kinsey.TopologyOfSurfaces.Chapter02
