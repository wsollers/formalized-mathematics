import Bruckner.ElementaryRealAnalysis.Chapter13.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! §13.6, Exercises 40–41. Connectedness and paths; the real axis. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Metric Filter Chapter11
open scoped Real Topology

variable {X : Type*} [MetricSpace X]

theorem exercise_13_6_40_definition (a b : X) :
    Joined a b ↔ ∃ f : unitInterval → X, Continuous f ∧ f 0 = a ∧ f 1 = b := by
  constructor
  · rintro ⟨γ⟩
    exact ⟨γ, γ.continuous, γ.source, γ.target⟩
  · rintro ⟨f, hf, ha, hb⟩
    exact ⟨{ toFun := f, continuous_toFun := hf, source' := ha, target' := hb }⟩

abbrev JoinedByAContinuousCurve := @exercise_13_6_40_definition

theorem exercise_13_6_40 [Nonempty X] (h : ∀ a b : X, Joined a b) :
    ConnectedSpace X := by
  letI : PathConnectedSpace X := ⟨inferInstance, h⟩
  infer_instance

abbrev CurvesBetweenAllPointsImplyConnectedness := @exercise_13_6_40

private def oscillatingGraph (x : ℝ) : Rn 2 := !₂[x, Real.sin (1 / x)]

/-- The right endpoint is excluded, as in Note 325. -/
def note_325_set : Set (Rn 2) :=
  oscillatingGraph '' Ioo 0 1 ∪ (fun y : ℝ => (!₂[0, y] : Rn 2)) '' Icc (-1) 1

abbrev OpenEndedSineCurveWithVerticalSegment := note_325_set

private theorem smallSineLevel {y δ : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hδ : 0 < δ) :
    ∃ x ∈ Ioo 0 δ, Real.sin (1 / x) = y := by
  obtain ⟨u, _, hu⟩ := Real.surjOn_sin hy
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / δ - u) / (2 * π))
  let t := u + n * (2 * π)
  have ht : 1 / δ < t := by
    dsimp [t]
    linarith [(div_lt_iff₀ (show 0 < 2 * π by positivity)).mp hn]
  have hp := (one_div_pos.mpr hδ).trans ht
  refine ⟨1 / t, ⟨one_div_pos.mpr hp, (one_div_lt hp hδ).mpr ht⟩, ?_⟩
  rw [one_div_one_div]
  exact (Real.sin_add_nat_mul_two_pi u n).trans hu

private theorem sineCurveConnected : IsConnected note_325_set := by
  have hs : ContinuousOn (fun x : ℝ => 1 / x) (Ioo 0 1) :=
    continuousOn_const.div continuousOn_id fun _ hx => hx.1.ne'
  have hc : ContinuousOn oscillatingGraph (Ioo 0 1) :=
    ConnectedAux.pair.comp_continuousOn
      (continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn' hs))
  refine ((isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1)).image oscillatingGraph hc).subset_closure
    subset_union_left ?_
  rintro _ (hx | ⟨y, hy, rfl⟩)
  · exact subset_closure hx
  rw [_root_.mem_closure_iff]
  intro U hU hyU
  have h : Continuous (fun x : ℝ => (!₂[x, y] : Rn 2)) :=
    ConnectedAux.pair.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage h).mem_nhds (x := 0) hyU)
  obtain ⟨x, hx, hxy⟩ := smallSineLevel hy (lt_min hδ zero_lt_one)
  have hb : x ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact (lt_min_iff.mp hx.2).1
  refine ⟨!₂[x, y], hsub hb, x, ⟨hx.1, (lt_min_iff.mp hx.2).2⟩, ?_⟩
  rw [oscillatingGraph, hxy]

/-- The zero set of the horizontal coordinate along a curve is open: any
small interval escaping the axis would have to traverse both extreme heights. -/
private theorem openAxisTimes (f : ℝ → Rn 2) (hc : Continuous f)
    (hf : ∀ t, f t ∈ note_325_set) : IsOpen {t | f t 0 = 0} := by
  have h₀ : Continuous (fun t => f t 0) := (ConnectedAux.coord 0).comp hc
  have h₁ : Continuous (fun t => f t 1) := (ConnectedAux.coord 1).comp hc
  rw [isOpen_iff_mem_nhds]
  intro t ht
  change f t 0 = 0 at ht
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.preimage h₁).mem_nhds (x := t)
      (mem_ball_self (x := f t 1) zero_lt_one))
  refine mem_of_superset (ball_mem_nhds t hδ) ?_
  intro u hu
  change f u 0 = 0
  by_contra hu₀
  have hpos : 0 < f u 0 := by
    rcases hf u with ⟨x, hx, he⟩ | ⟨y, _, he⟩
    · rw [← he]
      exact hx.1
    · exact (hu₀ (congrArg (fun p : Rn 2 => p 0) he.symm)).elim
  have level (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : |y - f t 1| < 1 := by
    obtain ⟨x, hx, hxy⟩ := smallSineLevel hy hpos
    obtain ⟨s, hs, hsx⟩ := (convex_ball t δ).isPreconnected.intermediate_value
      (mem_ball_self hδ) hu h₀.continuousOn
      (show x ∈ Icc (f t 0) (f u 0) from ⟨ht.le.trans hx.1.le, hx.2.le⟩)
    change f s 0 = x at hsx
    have hsy : f s 1 = y := by
      rcases hf s with ⟨a, _, ha⟩ | ⟨b, _, hb⟩
      · rw [← ha] at hsx ⊢
        change a = x at hsx
        change Real.sin (1 / a) = y
        rw [hsx, hxy]
      · rw [← hb] at hsx
        exact (hx.1.ne hsx).elim
    have hb : f s 1 ∈ ball (f t 1) 1 := hsub hs
    rwa [mem_ball, Real.dist_eq, hsy] at hb
  linarith [(abs_lt.mp (level 1 (by constructor <;> norm_num))).2,
    (abs_lt.mp (level (-1) (by constructor <;> norm_num))).1]

theorem note_325 : IsConnected note_325_set ∧ ¬ IsPathConnected note_325_set := by
  refine ⟨sineCurveConnected, fun hp => ?_⟩
  obtain ⟨γ, hγ⟩ := hp.joinedIn !₂[0, 0]
    (Or.inr ⟨0, by constructor <;> norm_num, rfl⟩) (oscillatingGraph (1 / 2))
    (Or.inl ⟨1 / 2, by constructor <;> norm_num, rfl⟩)
  have hr : ∀ t : ℝ, γ.extend t ∈ note_325_set := by
    intro t
    have hm : γ.extend t ∈ range γ := by
      rw [← γ.extend_range]
      exact mem_range_self t
    obtain ⟨s, hs⟩ := hm
    exact hs ▸ hγ s
  have hcl : IsClopen {t : ℝ | γ.extend t 0 = 0} :=
    ⟨isClosed_eq ((ConnectedAux.coord 0).comp γ.continuous_extend) continuous_const,
      openAxisTimes γ.extend γ.continuous_extend hr⟩
  have h : γ.extend 1 0 = 0 := by
    change (1 : ℝ) ∈ {t : ℝ | γ.extend t 0 = 0}
    rw [hcl.eq_univ ⟨0, show γ.extend 0 0 = 0 by rw [γ.extend_zero] <;> rfl⟩]
    trivial
  rw [γ.extend_one] at h
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0) h

abbrev SineCurveConnectedButNotPathConnected := note_325

theorem exercise_13_6_40_converse :
    ∃ S : Set (Rn 2), ConnectedSpace S ∧ ¬ ∀ a b : S, Joined a b := by
  refine ⟨note_325_set, isConnected_iff_connectedSpace.mp note_325.1, fun h => ?_⟩
  exact note_325.2 (isPathConnected_iff_pathConnectedSpace.mpr
    ⟨note_325.1.nonempty.to_subtype, h⟩)

abbrev ConnectedPlaneSubspaceCanLackCurves := exercise_13_6_40_converse

/-- Note 326. The preimage of the axis is closed. Its parametrization is a
strictly monotone real function, so every point is interior to that preimage. -/
theorem note_326 (e : ℝ ≃ₜ Rn 2) :
    e ⁻¹' {p : Rn 2 | p 1 = 0} = univ := by
  let g := fun t : ℝ => e.symm !₂[t, 0]
  have hg : Continuous g := e.symm.continuous.comp
    (ConnectedAux.pair.comp (continuous_id.prodMk continuous_const))
  have hi : Function.Injective g := by
    intro a b h
    exact congrArg (fun p : Rn 2 => p 0) (e.symm.injective h)
  have he : range g = e ⁻¹' {p : Rn 2 | p 1 = 0} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      change e (e.symm !₂[t, 0]) 1 = 0
      exact congrArg (fun p : Rn 2 => p 1) (e.apply_symm_apply !₂[t, 0])
    · intro hx
      change e x 1 = 0 at hx
      refine ⟨e x 0, ?_⟩
      change e.symm !₂[e x 0, 0] = x
      rw [← hx, ConnectedAux.eta, e.symm_apply_apply]
  have hclosed : IsClosed (range g) := by
    rw [he]
    exact (isClosed_eq (ConnectedAux.coord 1) continuous_const).preimage e.continuous
  have hopen : IsOpen (range g) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, rfl⟩
    have h (a b : ℝ) (ha : g a < g t) (hb : g t < g b) : range g ∈ 𝓝 (g t) :=
      Filter.mem_of_superset (Icc_mem_nhds ha hb) (intermediate_value_univ a b hg)
    rcases hg.strictMono_of_inj hi with hm | hm
    · exact h (t - 1) (t + 1) (hm (by linarith)) (hm (by linarith))
    · exact h (t + 1) (t - 1) (hm (by linarith)) (hm (by linarith))
  rw [← he]
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty g)

abbrev AxisPreimageWouldExhaustTheLine := note_326

theorem exercise_13_6_41 : ¬ Nonempty (ℝ ≃ₜ Rn 2) := by
  rintro ⟨e⟩
  have h : e.symm !₂[0, 1] ∈ e ⁻¹' {p : Rn 2 | p 1 = 0} := by
    rw [note_326]
    trivial
  change e (e.symm !₂[0, 1]) 1 = 0 at h
  rw [e.apply_symm_apply] at h
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h

abbrev RealLineAndPlaneNotHomeomorphic := exercise_13_6_41

end Bruckner.ElementaryRealAnalysis.Chapter13
