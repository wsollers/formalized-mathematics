import Kinsey.TopologyOfSurfaces.Chapter03.Wrapping
import Kinsey.TopologyOfSurfaces.Chapter10.Schoenflies
import Kinsey.TopologyOfSurfaces.Chapter11.DiscDomains
import Kinsey.TopologyOfSurfaces.Chapter11.TurnDegree
import Kinsey.TopologyOfSurfaces.Chapter11.WindingNumbers

/-! A simple closed curve winds once around each point it encloses, in one direction or
the other, and not at all around the points outside. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Green
open Chapter02 Chapter03 Chapter07 Chapter08 Chapter10 Chapter10.Tiling Octahedra Counting TurnDegree
open Complex Metric Set MeasureTheory Filter Topology Function
open scoped Real
noncomputable section

/-- A closed piecewise smooth curve which does not meet itself. -/
structure SimpleCurve (γ : ℝ → ℂ) : Prop extends ClosedCurve γ where
  simple : InjOn γ (Ico 0 1)

variable {γ : ℝ → ℂ}

/-- The curve as a map of the circle. -/
theorem SimpleCurve.circle (h : SimpleCurve γ) : ∃ f : Circle → ℂ, Continuous f ∧ Injective f ∧
    (∀ t : unitInterval, f (loopMap t) = γ t) ∧ range f = trace γ := by
  have q : IsQuotientMap loopMap := IsQuotientMap.of_surjective_continuous loop_surj loop_cont
  have same {s t : unitInterval} (e : ends s t) : γ s = γ t := by
    rcases e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [rfl,h.closed,h.closed.symm]
  let f (z : Circle) : ℂ := γ (surjInv loop_surj z).val
  have hf (t : unitInterval) : f (loopMap t) = γ t :=
    same ((loop_ker _ _).mp (surjInv_eq loop_surj _))
  refine ⟨f,q.continuous_iff.mpr ((h.cont.comp continuous_subtype_val).congr fun t => (hf t).symm),
    ?_,hf,?_⟩
  · have round (z : Circle) : ∃ t : unitInterval, loopMap t = z ∧ t.val ∈ Ico (0:ℝ) 1 := by
      obtain ⟨t,rfl⟩ := loop_surj z
      by_cases e : t = 1
      · exact ⟨0,(loop_ker _ _).mpr (.inr (.inl ⟨rfl,e⟩)),by simp⟩
      · exact ⟨t,rfl,t.2.1,t.2.2.lt_of_ne fun k => e (Subtype.ext k)⟩
    intro z w e
    obtain ⟨s,rfl,hs⟩ := round z
    obtain ⟨t,rfl,ht⟩ := round w
    rw [hf,hf] at e
    exact congrArg _ (Subtype.ext (h.simple hs ht e))
  · ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_,(surjInv loop_surj w).2,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨loopMap ⟨t,ht⟩,hf ⟨t,ht⟩⟩

lemma SimpleCurve.loop (h : SimpleCurve γ) : Loop (trace γ) := by
  obtain ⟨f,hc,hi,-,e⟩ := h.circle
  exact e ▸ loop_of_map hc hi

private abbrev J : ℂ ≃ₗᵢ[ℝ] Space 0 := Complex.orthonormalBasisOneI.repr

private lemma J_around (t : unitInterval) : J.symm (around t).val = Chapter11.loop t := by
  refine J.injective ((J.apply_symm_apply _).trans ?_)
  ext i; fin_cases i <;> rfl

/-- The degree of the direction of a planar field counts its turns. -/
private lemma spin_turns {u : Rim 0 → Space 0} (hu : Continuous u) (u0 : ∀ x, u x ≠ 0) {k : ℤ}
    (hk : Turns (fun t => J.symm (u (around t))) k) : spin u = k := by
  let v : C(Rim 0,ℂ) := ⟨fun x => J.symm (u x),J.symm.continuous.comp hu⟩
  have hv (x) : v x ≠ 0 := fun e => u0 x (J.symm.map_eq_zero_iff.mp e)
  have d := p230_l31 (octahedron 1) (topCount 0).symm v hv hk
  have same : haircut v hv = Direction ⟨u,hu⟩ u0 := by
    ext x i
    have n : ‖v x‖ = ‖u x‖ := J.symm.norm_map _
    have e (i : Fin 2) : u x i = ![(v x).re,(v x).im] i := by
      have := J.apply_symm_apply (u x)
      exact (congrFun (congrArg WithLp.ofLp this) i).symm
    change (WithLp.toLp 2 ![(v x/(‖v x‖ : ℂ)).re,(v x/(‖v x‖ : ℂ)).im] : Space 0) i = ‖u x‖⁻¹ * u x i
    rw [n,e]
    fin_cases i
    · change (v x/(‖u x‖ : ℂ)).re = _ * (v x).re
      rw [Complex.div_ofReal_re,div_eq_inv_mul]
    · change (v x/(‖u x‖ : ℂ)).im = _ * (v x).im
      rw [Complex.div_ofReal_im,div_eq_inv_mul]
  rw [same] at d
  exact (spin_eq hu u0).trans d

/-- Around the points it encloses a simple closed curve turns once, one way or the other. -/
theorem SimpleCurve.inside_wind (h : SimpleCurve γ) :
    (∀ z ∈ inside (trace γ), wind γ z = 1) ∨ ∀ z ∈ inside (trace γ), wind γ z = -1 := by
  obtain ⟨f,hc,hi,hf,hr⟩ := h.circle
  obtain ⟨F,hF,onto⟩ := schoenflies hc hi
  rw [hr] at onto
  let g (y : Ball 0) : Space 0 := J (F (J.symm y.val))
  have gc : Continuous g := by fun_prop
  have gi : Injective g := fun x y e =>
    Subtype.ext (J.symm.injective (F.injective (J.injective e)))
  have mid : F 0 ∈ inside (trace γ) := onto ▸ ⟨0,mem_ball_self one_pos,rfl⟩
  have off {z : ℂ} (hz : z ∈ inside (trace γ)) : z ∉ trace γ := hz.1
  obtain ⟨k,hk,ek⟩ := h.turns (off mid)
  have c0 : (clip (0 : Space 0)).val = 0 := clip_small (by rw [norm_zero]; exact zero_le_one)
  have val (t : unitInterval) : J.symm (g (includeSkin (around t)) - g (clip 0)) = γ t - F 0 := by
    rw [map_sub]
    change J.symm (J (F (J.symm (around t).val))) - J.symm (J (F (J.symm (clip 0).val))) = _
    rw [J.symm_apply_apply,J.symm_apply_apply,c0,map_zero,J_around]
    have e : Chapter11.loop t = (loopMap t : ℂ) := by
      change _ = ((Circle.exp (2*π*t) : Circle) : ℂ)
      rw [Circle.coe_exp,Chapter11.loop,period]
      push_cast; ring_nf
    rw [e,hF,hf]
  have s : turn g = k := by
    refine spin_turns ((gc.comp (by unfold includeSkin; fun_prop)).sub continuous_const)
      (fun x e => ?_) (Eq.mpr (congrArg (Turns · k) (funext val)) hk)
    have a := congrArg Subtype.val (gi (sub_eq_zero.mp e))
    rw [c0] at a
    have b : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    change x.val = 0 at a
    rw [a,norm_zero] at b
    exact zero_ne_one b
  have same (z) (hz : z ∈ inside (trace γ)) : wind γ z = k :=
    (h.wind_const (inside_connected h.loop).isPreconnected (fun _ => off) hz mid).trans ek
  rcases turn_sign gc gi with e | e
  · exact .inl fun z hz => by rw [same z hz,← s,e,Int.cast_one]
  · exact .inr fun z hz => by rw [same z hz,← s,e]; simp

/-- Outside there are no turns. -/
theorem SimpleCurve.outside_wind (h : SimpleCurve γ) {z : ℂ} (hz : z ∈ outside (trace γ)) :
    wind γ z = 0 := by
  obtain ⟨R,hR⟩ := h.wind_far
  have big : ∃ w ∈ outside (trace γ), R < ‖w‖ := by
    by_contra! k
    exact outside_unbounded h.loop
      (isBounded_closedBall.subset fun w hw => mem_closedBall_zero_iff.mpr (k w hw))
  obtain ⟨w,hw,far⟩ := big
  rw [h.wind_const (outside_connected h.loop).isPreconnected
    (fun x hx k => hx (.inr k)) hz hw,(hR w far).2]

/-- The curve runs counterclockwise: it winds once, in the positive direction, around the
points it encloses. -/
def Counterclockwise (γ : ℝ → ℂ) : Prop := ∀ z ∈ inside (trace γ), wind γ z = 1

lemma SimpleCurve.back (h : SimpleCurve γ) : SimpleCurve (back γ) := by
  refine ⟨h.toClosedCurve.back,fun s hs t ht e => ?_⟩
  have key {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (e : γ (1-s) = γ (1-t))
      (s0 : s = 0) : t = 0 := by
    by_contra t0
    have p : 0 < t := ht.1.lt_of_ne (Ne.symm t0)
    rw [s0,sub_zero,← h.closed] at e
    have := h.simple (by simp) ⟨by linarith [ht.2],by linarith⟩ e
    linarith [ht.2]
  by_cases s0 : s = 0
  · rw [s0,key hs ht e s0]
  by_cases t0 : t = 0
  · rw [t0,key ht hs e.symm t0]
  have a := hs.1.lt_of_ne (Ne.symm s0)
  have b := ht.1.lt_of_ne (Ne.symm t0)
  have := h.simple ⟨by linarith [hs.2],by linarith⟩ ⟨by linarith [ht.2],by linarith⟩ e
  linarith

/-- Every simple closed curve runs counterclockwise in exactly one of its directions. -/
theorem SimpleCurve.oriented (h : SimpleCurve γ) :
    Xor (Counterclockwise γ) (Counterclockwise (Green.back γ)) := by
  obtain ⟨z,hz⟩ := inside_nonempty h.loop
  have two : (1:ℂ) ≠ -1 := by norm_num
  unfold Counterclockwise
  rw [back_trace]
  simp_rw [back_wind]
  rcases h.inside_wind with k | k
  · exact .inl ⟨k,fun q => two (by have := q z hz; rw [k z hz] at this; exact this.symm)⟩
  · exact .inr ⟨fun w hw => by rw [k w hw,neg_neg],
      fun q => two ((q z hz).symm.trans (k z hz))⟩

end
end Kinsey.TopologyOfSurfaces.Chapter11.Green
