import Lebl.BasicAnalysis1.Chapter03.Infinity
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Filter Set Real
open scoped Topology

def stretch (t : ℝ) := 2*t/(1-t^2)
def compress (x : ℝ) := x/(√(x^2+1)+1)

theorem compressMem (x : ℝ) : compress x ∈ Ioo (-1) 1 := by
  have h : |x| < √(x^2+1) := (Real.lt_sqrt (abs_nonneg _)).mpr (by
    rw [sq_abs]; linarith)
  have d : 0 < √(x^2+1)+1 := by positivity
  rw [mem_Ioo,← abs_lt,compress,abs_div,abs_of_pos d]
  exact (div_lt_iff₀ d).mpr (by linarith)

theorem stretchDen {t : ℝ} (h : t ∈ Ioo (-1) 1) : 0 < 1-t^2 := by
  nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]

theorem unstretch {t : ℝ} (h : t ∈ Ioo (-1) 1) : compress (stretch t) = t := by
  have d := stretchDen h
  have r : √((stretch t)^2+1) = (1+t^2)/(1-t^2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    unfold stretch
    field_simp
    ring
  unfold compress
  rw [r]
  unfold stretch
  have p : 0 < (1+t^2)/(1-t^2)+1 := by positivity
  rw [div_eq_iff p.ne']
  field_simp
  ring

theorem restretch (x : ℝ) : stretch (compress x) = x := by
  have d := stretchDen (compressMem x)
  rw [stretch,div_eq_iff d.ne']
  have q : 0 < √(x^2+1)+1 := by positivity
  unfold compress
  field_simp
  linear_combination -x * Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)

theorem exercise_3_5_9_a (f : ℝ → ℝ) (_ : Function.Periodic f 2) :
    compress 0 = 0 ∧ (∀ x ≠ 0, compress x = (√(x^2+1)-1)/x) ∧
    BijOn stretch (Ioo (-1) 1) univ ∧ InvOn compress stretch (Ioo (-1) 1) univ ∧
    ∀ t ∈ Ioo (-1) 1, (f ∘ compress) (stretch t) = f t := by
  refine ⟨by simp [compress],?_,⟨fun _ _ => trivial,fun _ ha _ hb e => by
    rw [← unstretch ha,← unstretch hb,e],fun x _ => ⟨_,compressMem x,restretch x⟩⟩,
    ⟨fun _ h => unstretch h,fun x _ => restretch x⟩,fun _ h => congrArg f (unstretch h)⟩
  intro x hx
  have p : 0 < √(x^2+1)+1 := by positivity
  rw [compress,div_eq_div_iff p.ne' hx]
  nlinarith [Real.sq_sqrt (show 0 ≤ x^2+1 by positivity)]
abbrev PeriodicCoordinateChange := exercise_3_5_9_a

theorem stretchMono : StrictMonoOn stretch (Ioo (-1) 1) := by
  intro a ha b hb h
  have m : 0 < 1+a*b := by
    nlinarith [mul_pos (sub_pos.mpr ha.1) (sub_pos.mpr hb.1),
      mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2),
      mul_pos (sub_pos.mpr ha.1) (sub_pos.mpr hb.2),
      mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.1)]
  apply (div_lt_div_iff₀ (stretchDen ha) (stretchDen hb)).mpr
  nlinarith [mul_pos (sub_pos.mpr h) m]

theorem compressMono : StrictMono compress := by
  intro x y e
  by_contra! h
  have m := stretchMono.monotoneOn (compressMem y) (compressMem x) h
  rw [restretch,restretch] at m
  exact e.not_ge m

theorem compressTails : Tendsto compress atTop (𝓝 1) ∧ Tendsto compress atBot (𝓝 (-1)) := by
  constructor
  · refine tendsto_order.mpr ⟨fun b h => ?_,fun _ h => Eventually.of_forall fun x =>
      (compressMem x).2.trans h⟩
    obtain ⟨t,l,r⟩ := exists_between (max_lt h (by norm_num : (-1:ℝ) < 1))
    obtain ⟨a,d⟩ := max_lt_iff.mp l
    filter_upwards [eventually_gt_atTop (stretch t)] with x hx
    have w := compressMono hx
    rw [unstretch ⟨d,r⟩] at w
    exact a.trans w
  · refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun x =>
      h.trans (compressMem x).1,fun b h => ?_⟩
    obtain ⟨t,l,r⟩ := exists_between (lt_min h (by norm_num : (-1:ℝ) < 1))
    obtain ⟨a,d⟩ := lt_min_iff.mp r
    filter_upwards [eventually_lt_atBot (stretch t)] with x hx
    have w := compressMono hx
    rw [unstretch ⟨l,d⟩] at w
    exact w.trans a

theorem stretchEnds : Tendsto stretch (𝓝[<] 1) atTop ∧ Tendsto stretch (𝓝[>] (-1)) atBot := by
  constructor
  · refine strictTop.mpr fun b => ?_
    filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds (compressMem b).2 :
      Ioi (compress b) ∈ 𝓝 1) |> mem_nhdsWithin_of_mem_nhds] with x h l
    simpa [restretch] using stretchMono (compressMem b) ⟨(compressMem b).1.trans l,h⟩ l
  · refine strictBot.mpr fun b => ?_
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (compressMem b).1 :
      Iio (compress b) ∈ 𝓝 (-1)) |> mem_nhdsWithin_of_mem_nhds] with x h l
    simpa [restretch] using stretchMono ⟨h,l.trans (compressMem b).2⟩ (compressMem b) l

theorem exercise_3_5_9_b (f : ℝ → ℝ) (p : Function.Periodic f 2) :
    Continuous f ↔ Continuous (f ∘ compress) ∧
      Tendsto (f ∘ compress) atTop (𝓝 (f 1)) ∧
      Tendsto (f ∘ compress) atBot (𝓝 (f (-1))) ∧ f 1 = f (-1) := by
  constructor
  · intro h
    have z : Continuous compress := continuous_id.div
      (((continuous_id.pow 2).add continuous_const).sqrt.add continuous_const) (fun x => by
        change √(x^2+1)+1 ≠ 0
        positivity)
    exact ⟨h.comp z,(h.continuousAt.tendsto.comp compressTails.1),
      (h.continuousAt.tendsto.comp compressTails.2),by convert p (-1) using 2; norm_num⟩
  rintro ⟨u,l,r,e⟩
  have eq : EqOn f ((f ∘ compress) ∘ stretch) (Ioo (-1) 1) :=
    fun _ h => (congrArg f (unstretch h)).symm
  have left : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
    apply (l.comp stretchEnds.1).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (-1:ℝ) < 1))] with x hx h
    exact (eq ⟨h,hx⟩).symm
  have right : Tendsto f (𝓝[>] (-1)) (𝓝 (f (-1))) := by
    apply (r.comp stretchEnds.2).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (-1:ℝ) < 1))] with x hx h
    exact (eq ⟨hx,h⟩).symm
  have atStart : ContinuousAt f (-1) := by
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_,right⟩
    have t : Tendsto (fun x : ℝ => x+2) (𝓝[<] (-1)) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have z : Tendsto (fun x : ℝ => x) (𝓝[<] (-1)) (𝓝 (-1)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [show (-1:ℝ)+2 = 1 by norm_num] using z.add_const (2:ℝ)
      · filter_upwards [self_mem_nhdsWithin] with x h
        change x < -1 at h
        change x+2 < 1
        linarith
    rw [e] at left
    exact (left.comp t).congr' (Eventually.of_forall fun x => p x)
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico (by norm_num : (0:ℝ) < 2) x (-1)
  have m : x-n • (2:ℝ) ∈ Ico (-1) 1 := by rwa [show (-1:ℝ)+2 = 1 by norm_num] at h
  have k : ContinuousAt f (x-n • (2:ℝ)) := by
    rcases m.1.eq_or_lt with a | a
    · exact a ▸ atStart
    have b : x-n • (2:ℝ) ∈ Ioo (-1) 1 := ⟨a,m.2⟩
    have z : ContinuousAt stretch (x-n • (2:ℝ)) := by
      unfold stretch
      exact (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) (stretchDen b).ne'
    exact (u.continuousAt.comp z).congr_of_eventuallyEq
      (mem_of_superset (isOpen_Ioo.mem_nhds b) fun _ w => eq w)
  exact (k.comp (f := fun y : ℝ => y - n • (2:ℝ)) (x := x) (by fun_prop)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => (p.sub_zsmul_eq (x := y) n).symm)
abbrev PeriodicContinuityAtInfinity := exercise_3_5_9_b

end Lebl.BasicAnalysis1.Chapter03
