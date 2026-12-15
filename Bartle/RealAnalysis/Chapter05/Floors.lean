import Bartle.RealAnalysis.Chapter05.Continuity
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Real.Pi.Bounds

/-! The floor and three modifications. At a sine minimum only the right-hand floor value occurs. -/
namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Real

abbrev p136_l29 (x : ℝ) : ℝ := ⌊x⌋
abbrev stepFloor := p136_l29

theorem p136_l30 (x : ℝ) : IsGreatest {z : ℤ | (z:ℝ) ≤ x} ⌊x⌋ ∧
    ⌊(8.3:ℝ)⌋ = 8 ∧ ⌊π⌋ = 3 ∧ ⌊-π⌋ = -4 := by
  refine ⟨⟨Int.floor_le x,fun _ hz => Int.le_floor.mpr hz⟩,?_,?_,?_⟩ <;>
    rw [Int.floor_eq_iff] <;> norm_num <;> constructor <;> linarith [pi_gt_three,pi_lt_four]

theorem exercise_5_1_4_a (c : ℝ) : ContinuousAt stepFloor c ↔ c ≠ stepFloor c := by
  constructor
  · intro h e
    have H : ContinuousAt stepFloor (⌊c⌋:ℝ) := (congrArg (ContinuousAt stepFloor) e).mp h
    have t := tendsto_nhds_unique (H.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_floor_left' (α := ℝ) ⌊c⌋)
    simp [stepFloor,p136_l29] at t
    linarith
  · intro h
    exact (continuousOn_floor ⌊c⌋).continuousAt
      (Ico_mem_nhds ((Int.floor_le c).lt_of_ne h.symm) (Int.lt_floor_add_one _))

theorem exercise_5_1_4_b (c : ℝ) : ContinuousAt (fun x => x*stepFloor x) c ↔
    c = 0 ∨ c ≠ stepFloor c := by
  by_cases e : c = 0
  · subst c
    refine iff_of_true (Metric.continuousAt_iff.mpr ?_) (Or.inl rfl)
    intro ε he
    refine ⟨min 1 (ε/2),by positivity,fun x hx => ?_⟩
    simp only [Real.dist_eq,sub_zero,lt_min_iff,zero_mul] at hx ⊢
    rw [abs_mul]
    have B : |stepFloor x| ≤ 2 := by
      unfold stepFloor p136_l29
      rw [abs_le]; constructor <;> linarith [abs_lt.mp hx.1 |>.1, abs_lt.mp hx.1 |>.2,
        Int.floor_le x,Int.lt_floor_add_one x]
    nlinarith [mul_le_mul_of_nonneg_left B (abs_nonneg x),hx.2]
  rw [or_iff_right e,← exercise_5_1_4_a]
  refine ⟨fun h => ?_,fun h => continuousAt_id.mul h⟩
  apply (h.div continuousAt_id e).congr
  filter_upwards [eventually_ne_nhds e] with x hx
  change x * stepFloor x / x = stepFloor x
  field_simp

theorem floorDrop {f : ℝ → ℝ} {c : ℝ} (e : f c = stepFloor (f c))
    (h : ∀ d > 0, ∃ x, |x-c| < d ∧ f x < f c) : ¬ ContinuousAt (stepFloor ∘ f) c := by
  intro t
  obtain ⟨d,hd,H⟩ := Metric.continuousAt_iff.mp t 1 zero_lt_one
  obtain ⟨x,hx,l⟩ := h d hd
  have k := H (show dist x c < d by rwa [Real.dist_eq])
  have z : ⌊f x⌋ < ⌊f c⌋ := Int.floor_lt.mpr (l.trans_eq e)
  have p : (⌊f x⌋:ℝ)+1 ≤ ⌊f c⌋ := by exact_mod_cast (show ⌊f x⌋+1 ≤ ⌊f c⌋ by omega)
  simp only [Real.dist_eq,Function.comp_apply,stepFloor,p136_l29,abs_lt] at k
  linarith

theorem exercise_5_1_4_c (c : ℝ) : ContinuousAt (stepFloor ∘ sin) c ↔
    sin c ≠ 0 ∧ sin c ≠ 1 := by
  constructor
  · intro t
    have small (d : ℝ) (hd : 0 < d) : ∃ u, 0 < u ∧ u < d ∧ 0 < sin u ∧ cos u < 1 := by
      obtain ⟨u,l,r⟩ := exists_between (lt_min hd pi_pos)
      have p := sin_pos_of_pos_of_lt_pi l (lt_min_iff.mp r).2
      exact ⟨u,l,(lt_min_iff.mp r).1,p,by nlinarith [sin_sq_add_cos_sq u]⟩
    constructor
    · intro z
      refine floorDrop (f := sin) (c := c) (by simp [z,stepFloor,p136_l29]) ?_ t
      intro d hd
      obtain ⟨u,l,r,p,_⟩ := small d hd
      rcases sin_eq_zero_iff_cos_eq.mp z with q|q
      · exact ⟨c-u,by simpa [abs_of_pos l] using r,by rw [sin_sub,z,q]; linarith⟩
      · exact ⟨c+u,by simpa [abs_of_pos l] using r,by rw [sin_add,z,q]; linarith⟩
    · intro z
      refine floorDrop (f := sin) (c := c) (by simp [z,stepFloor,p136_l29]) ?_ t
      intro d hd
      obtain ⟨u,l,r,_,q⟩ := small d hd
      have e : cos c = 0 := by nlinarith [sin_sq_add_cos_sq c]
      exact ⟨c+u,by simpa [abs_of_pos l] using r,by rw [sin_add,z,e]; linarith⟩
  · rintro ⟨z,o⟩
    rcases z.lt_or_gt with l|r
    · have h : ∀ᶠ x in 𝓝 c, stepFloor (sin x) = -1 := by
        filter_upwards [continuous_sin.continuousAt.eventually (gt_mem_nhds l)] with x hx
        have e : ⌊sin x⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨neg_one_le_sin _,hx⟩)
        simp [stepFloor,p136_l29,e]
      exact tendsto_nhds_of_eventually_eq (h.mono fun _ hx => hx.trans h.self_of_nhds.symm)
    · have e : ⌊sin c⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨r.le,(sin_le_one _).lt_of_ne o⟩)
      exact ((exercise_5_1_4_a _).mpr (by simp [stepFloor,p136_l29,e,z])).comp continuous_sin.continuousAt

theorem exercise_5_1_4_d (c : ℝ) (hc : c ≠ 0) :
    ContinuousWithinAt (fun x => stepFloor (1/x)) {0}ᶜ c ↔ 1/c ≠ stepFloor (1/c) := by
  rw [← exercise_5_1_4_a]
  have H (z : ℝ) (hz : z ≠ 0) : ContinuousAt (fun x => 1/x) z := continuousAt_const.div continuousAt_id hz
  refine ⟨fun t => ?_,fun t => (t.comp (H _ hc)).continuousWithinAt⟩
  have k := t.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hc)
  have u := k
  rw [← one_div_one_div c] at u
  simpa [Function.comp_def] using u.comp (H _ (one_div_ne_zero hc))

abbrev GreatestInteger := @p136_l29
abbrev FloorSamples := @p136_l30
abbrev FloorContinuity := @exercise_5_1_4_a
abbrev WeightedFloor := @exercise_5_1_4_b
abbrev FloorOfSine := @exercise_5_1_4_c
abbrev ReciprocalFloor := @exercise_5_1_4_d

end
end Bartle.RealAnalysis.Chapter05
