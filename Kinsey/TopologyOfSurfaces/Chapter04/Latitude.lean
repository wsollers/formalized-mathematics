import Kinsey.TopologyOfSurfaces.Chapter04.Sums
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function Metric Complex
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev S := Chapter01.Globe

/-- At height t the horizontal radius is the nonnegative square root. -/
def latitude (t : ℝ) := Real.sqrt (1-t^2)

def zone (p : Cylinder) : S :=
  let t := p.2.val - 1/2
  ⟨((latitude t : ℂ) * p.1,t),by
    change normSq ((latitude t : ℂ) * p.1) + t^2 = 1
    rw [normSq_mul,normSq_ofReal,Circle.normSq_coe,mul_one]
    have ht : 0 ≤ 1-t^2 := by
      dsimp [t]
      nlinarith [p.2.property.1,p.2.property.2]
    unfold latitude
    rw [Real.mul_self_sqrt ht]
    ring⟩

lemma zone_inj : Injective zone := by
  rintro ⟨u,s⟩ ⟨v,t⟩ he
  have h : s.val - 1/2 = t.val - 1/2 := congrArg (fun x : S => x.val.2) he
  have hs : s = t := Subtype.ext (by linarith)
  subst t
  have hpos : 0 < latitude (s.val - 1/2) := Real.sqrt_pos.mpr (by
    nlinarith [s.property.1,s.property.2])
  exact Prod.ext (Circle.coe_injective (mul_left_cancel₀
    (ofReal_ne_zero.mpr hpos.ne') (congrArg (fun x : S => x.val.1) he))) rfl

def upper (a : ℝ) : Set S := {p | a < p.val.2}
def lower (a : ℝ) : Set S := {p | p.val.2 < -a}

lemma polar_cap (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (s : ℝ) (hs : s^2 = 1) :
    Nonempty (↥{p : S | a < s*p.val.2} ≃ₜ ↥(ball (0 : ℂ) (latitude a))) := by
  have hlat : latitude a ^ 2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  have hpos : 0 < latitude a := Real.sqrt_pos.mpr (by nlinarith)
  let f (p : ↥{p : S | a < s*p.val.2}) : ↥(ball (0 : ℂ) (latitude a)) :=
    ⟨p.val.val.1,by
      have h : normSq p.val.val.1 + p.val.val.2 ^ 2 = 1 := p.val.property
      rw [normSq_eq_norm_sq] at h
      have ht : a < s*p.val.val.2 := p.property
      have ht' : a^2 < (s*p.val.val.2)^2 := by nlinarith
      rw [mul_pow,hs] at ht'
      rw [mem_ball,dist_zero_right]
      nlinarith⟩
  have bound (z : ↥(ball (0 : ℂ) (latitude a))) : a^2 < 1 - normSq z.val := by
    have hz : ‖z.val‖ < latitude a := mem_ball_zero_iff.mp z.property
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z.val]
  let g (z : ↥(ball (0 : ℂ) (latitude a))) : ↥{p : S | a < s*p.val.2} :=
    ⟨⟨(z.val,s*Real.sqrt (1-normSq z.val)),by
      change normSq z.val + (s*Real.sqrt (1-normSq z.val))^2 = 1
      rw [mul_pow,hs,Real.sq_sqrt (by nlinarith [bound z])]
      ring⟩,by
      change a < s*(s*Real.sqrt (1-normSq z.val))
      rw [← mul_assoc,← sq,hs,one_mul]
      nlinarith [Real.sqrt_nonneg (1-normSq z.val),bound z,
        Real.sq_sqrt (show 0 ≤ 1-normSq z.val by nlinarith [bound z])]⟩
  refine ⟨⟨⟨f,g,?_,fun z => rfl⟩,?_,?_⟩⟩
  · intro p
    have ht : a < s*p.val.val.2 := p.property
    have h : normSq p.val.val.1 + p.val.val.2 ^ 2 = 1 := p.val.property
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change s * Real.sqrt (1-normSq p.val.val.1) = p.val.val.2
    rw [show 1-normSq p.val.val.1 = (s*p.val.val.2)^2 by rw [mul_pow,hs]; linarith,
      Real.sqrt_sq (by linarith),← mul_assoc,← sq,hs,one_mul]
  · change Continuous f
    unfold f
    fun_prop
  · change Continuous g
    unfold g
    exact ((continuous_subtype_val.prodMk
      (continuous_const.mul (continuous_const.sub (continuous_normSq.comp
        continuous_subtype_val)).sqrt)).subtype_mk _).subtype_mk _

theorem exercise_4_20_cylinder :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      Nonempty (U ≃ₜ ↥(ball (0 : ℂ) (latitude (1/2)))) ∧
      Nonempty (V ≃ₜ ↥(ball (0 : ℂ) (latitude (1/2)))) ∧
      Nonempty (Cylinder ≃ₜ ↥((U ∪ V)ᶜ)) := by
  refine ⟨upper (1/2),lower (1/2),isOpen_lt continuous_const (by fun_prop),
    isOpen_lt (by fun_prop) continuous_const,disjoint_left.mpr ?_,?_,?_,?_⟩
  · intro p hp hq
    change 1/2 < p.val.2 at hp
    change p.val.2 < -(1/2) at hq
    linarith
  · have upperCap : upper (1/2) = {p : S | 1/2 < (1 : ℝ)*p.val.2} := by
      ext p
      simp [upper]
    rw [upperCap]
    exact polar_cap _ (by norm_num) (by norm_num) _ (by norm_num)
  · have h : lower (1/2) = {p : S | 1/2 < -1*p.val.2} := by
      ext p
      simp only [lower,mem_setOf_eq]
      constructor <;> intro h <;> linarith
    rw [h]
    exact polar_cap _ (by norm_num) (by norm_num) _ (by norm_num)
  · have hc : Continuous zone := by
      have heightContinuous : Continuous (fun p : Cylinder => p.2.val - 1/2) := by fun_prop
      have radiusContinuous : Continuous (fun p : Cylinder => latitude (p.2.val - 1/2)) :=
        (continuous_const.sub (heightContinuous.pow 2)).sqrt
      have directionContinuous : Continuous (fun p : Cylinder => (p.1 : ℂ)) :=
        continuous_subtype_val.comp continuous_fst
      exact (((continuous_ofReal.comp radiusContinuous).mul directionContinuous).prodMk
        heightContinuous).subtype_mk _
    refine ⟨(hc.isClosedEmbedding zone_inj).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr ?_)⟩
    ext p
    constructor
    · rintro ⟨⟨u,t⟩,rfl⟩
      simp only [zone,upper,lower,mem_compl_iff,mem_union,mem_setOf_eq]
      push Not
      constructor <;> linarith [t.property.1,t.property.2]
    · intro hp
      simp only [upper,lower,mem_compl_iff,mem_union,mem_setOf_eq] at hp
      push Not at hp
      let t : unitInterval := ⟨p.val.2+1/2,by constructor <;> linarith [hp.1,hp.2]⟩
      refine ⟨(Circle.exp p.val.1.arg,t),Subtype.ext (Prod.ext ?_ ?_)⟩
      · have hn : latitude (t.val-1/2) = ‖p.val.1‖ := by
          have h : normSq p.val.1 + p.val.2^2 = 1 := p.property
          unfold latitude
          rw [show t.val-1/2 = p.val.2 by dsimp [t]; ring,
            show 1-p.val.2^2 = normSq p.val.1 by linarith,normSq_eq_norm_sq,
            Real.sqrt_sq (norm_nonneg _)]
        change ((latitude (t.val-1/2) : ℝ) : ℂ) * (Circle.exp p.val.1.arg : ℂ) = _
        rw [hn]
        exact norm_mul_exp_arg_mul_I _
      · change t.val-1/2 = p.val.2
        dsimp [t]; ring
abbrev CylinderIsTwicePuncturedSphere := exercise_4_20_cylinder

end
end Kinsey.TopologyOfSurfaces.Chapter04
