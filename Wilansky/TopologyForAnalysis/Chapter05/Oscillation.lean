import Wilansky.TopologyForAnalysis.Chapter05.SmallSpaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology Chapter02 Chapter03

private def wave (x : ℝ) := (x, Real.sin x⁻¹)
private def axis : Set (ℝ × ℝ) := {0} ×ˢ Ioo (-1) 1
private def arm (side : Set ℝ) := wave '' side

def p094_l42 := (axis ∪ arm (Ioi 0)) ∪ (axis ∪ arm (Iio 0))
abbrev TwoSidedSineCurve := p094_l42

private def tooth (n : ℕ) : Set (ℝ × ℝ) :=
  (univ ×ˢ {1}) ∪ ({reciprocal n} ×ˢ univ)
def p094_l43 := insert ((0,0) : ℝ × ℝ) (⋃ n, tooth n)
abbrev InfiniteComb := p094_l43

private def phase (a : ℝ) (n : ℕ) : ℝ := a + (n : ℝ) * (2 * Real.pi)

private theorem phaseLimit (a : ℝ) : Tendsto (phase a) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
    (by positivity : 0 < 2 * Real.pi))

private theorem originInArm {side : Set ℝ} (sign : ℝ) (unit : |sign| = 1)
    (inside : ∀ r : ℝ, 0 < r → sign * r ∈ side) : (0,0) ∈ closure (arm side) := by
  have one : sign = 1 ∨ sign = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 unit
  have limit : Tendsto (fun n => (sign * (phase 0 n)⁻¹, (0:ℝ))) atTop (𝓝 (0,0)) := by
    simpa using ((tendsto_inv_atTop_zero.comp (phaseLimit 0)).const_mul sign).prodMk_nhds
      (tendsto_const_nhds (x := (0 : ℝ)))
  apply mem_closure_of_tendsto limit
  filter_upwards [(phaseLimit 0).eventually (eventually_gt_atTop 0)] with n positive
  refine ⟨_,inside _ (inv_pos.mpr positive),?_⟩
  have root : Real.sin (phase 0 n) = 0 := (Real.sin_add_nat_mul_two_pi 0 n).trans Real.sin_zero
  rcases one with rfl | rfl <;> simp [wave,root]

private theorem axisConnected {side : Set ℝ} (connected : IsPreconnected side)
    (away : ∀ x ∈ side, x ≠ 0) (limit : (0,0) ∈ closure (arm side)) :
    IsPreconnected (axis ∪ arm side) := by
  have curve : IsPreconnected (arm side) :=
    connected.image wave (continuousOn_id.prodMk
      (Real.continuous_sin.comp_continuousOn (continuousOn_id.inv₀ away)))
  have joined := curve.subset_closure (subset_insert (0,0) _)
    (insert_subset limit subset_closure)
  have atOrigin : ((0,0) : ℝ × ℝ) ∈ axis := by norm_num [axis]
  have vertical : IsPreconnected axis := isPreconnected_singleton.prod isPreconnected_Ioo
  have whole := vertical.union (0,0) atOrigin (mem_insert _ _) joined
  rwa [union_insert,insert_eq_of_mem (mem_union_left (arm side) atOrigin)] at whole

theorem problem_5_2_108_a : IsPreconnected TwoSidedSineCurve := by
  have atOrigin : ((0,0) : ℝ × ℝ) ∈ axis := by norm_num [axis]
  exact (axisConnected isPreconnected_Ioi (fun _ member => ne_of_gt member)
    (originInArm 1 (by norm_num) (fun r positive => by simpa using positive))).union
      (0,0) (.inl atOrigin) (.inl atOrigin)
      (axisConnected isPreconnected_Iio (fun _ member => ne_of_lt member)
        (originInArm (-1) (by norm_num) (fun r positive => by simpa using positive)))
abbrev SineCurveConnected := problem_5_2_108_a

theorem problem_5_2_108_b : IsPreconnected InfiniteComb := by
  have body : IsPreconnected (⋃ n, tooth n) := by
    refine isPreconnected_iUnion ⟨(0,1),mem_iInter.2 fun _ => .inl ⟨trivial,rfl⟩⟩ ?_
    exact fun n => (isPreconnected_univ.prod isPreconnected_singleton).union
      (reciprocal n,1) ⟨trivial,rfl⟩ ⟨rfl,trivial⟩ (isPreconnected_singleton.prod isPreconnected_univ)
  apply body.subset_closure (subset_insert _ _)
  refine insert_subset ?_ subset_closure
  apply mem_closure_of_tendsto (reciprocalLimit.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
  exact Eventually.of_forall fun n => mem_iUnion.2 ⟨n,.inr ⟨rfl,trivial⟩⟩
abbrev InfiniteCombConnected := problem_5_2_108_b

private structure Barrier (S : Set (ℝ × ℝ)) (cap : ℝ) : Prop where
  origin : (0,0) ∈ S
  above : 0 ≤ cap
  short : ∀ z ∈ S, z.1 = 0 → z.2 ≤ cap → |z.2| < 1
  capped : ∀ z ∈ S, z.1 = 0 → |z.2| < 1 → z.2 ≤ cap
  blocked : ∀ A ⊆ S, IsPreconnected A → (∀ z ∈ A, |z.2| < 1) →
    ∀ z ∈ A, z.1 = 0 → ∀ w ∈ A, w.1 = 0
  approach : (0,0) ∈ closure {z ∈ S | z.1 ≠ 0}

private theorem sineBarrier : Barrier TwoSidedSineCurve 1 := by
  refine ⟨by simp [TwoSidedSineCurve,p094_l42,axis],zero_le_one,?_,
    fun _ _ _ short => (abs_lt.mp short).2.le,?_,?_⟩
  · rintro z ((member | ⟨x,positive,rfl⟩) | (member | ⟨x,negative,rfl⟩)) zero _
    · exact abs_lt.2 member.2
    · exact ((ne_of_gt positive) zero).elim
    · exact abs_lt.2 member.2
    · exact ((ne_of_lt negative) zero).elim
  · intro A inside connected short z hz zero w hw
    by_contra nonzero
    obtain ⟨n,positive,small⟩ := (((phaseLimit (Real.pi/2)).eventually
      (eventually_gt_atTop 0)).and ((tendsto_inv_atTop_zero.comp (phaseLimit (Real.pi/2))).eventually
        (gt_mem_nhds (abs_pos.mpr nonzero)))).exists
    let a := phase (Real.pi/2) n
    obtain ⟨p,member,coordinate⟩ := (connected.image (fun p => |p.1|)
      continuous_fst.abs.continuousOn).ordConnected.out (mem_image_of_mem _ hz)
        (mem_image_of_mem _ hw) (show a⁻¹ ∈ Icc |z.1| |w.1| by
          rw [zero,abs_zero]; exact ⟨(inv_pos.mpr positive).le,small.le⟩)
    have height := short p member
    have peak : Real.sin a = 1 :=
      (Real.sin_add_nat_mul_two_pi (Real.pi/2) n).trans Real.sin_pi_div_two
    change |p.1| = a⁻¹ at coordinate
    have inversePositive : 0 < a⁻¹ := inv_pos.mpr positive
    have away : p.1 ≠ 0 := abs_pos.mp (inversePositive.trans_eq coordinate.symm)
    have graph : p.2 = Real.sin p.1⁻¹ := by
      rcases inside member with (onAxis | ⟨x,_,rfl⟩) | (onAxis | ⟨x,_,rfl⟩)
      · exact (away onAxis.1).elim
      · rfl
      · exact (away onAxis.1).elim
      · rfl
    rw [graph] at height
    rcases (abs_eq inversePositive.le).mp coordinate with eq | eq <;>
      simp [eq,peak] at height
  · apply closure_mono _ (originInArm (side := Ioi 0) 1 (by norm_num)
      (fun r positive => by simpa using positive))
    rintro _ ⟨x,positive,rfl⟩
    exact ⟨.inl (.inr ⟨_,positive,rfl⟩),ne_of_gt positive⟩

private theorem combBarrier : Barrier InfiniteComb 0 := by
  refine ⟨.inl rfl,le_rfl,?_,?_,?_,?_⟩
  · rintro p (rfl | body) zero cap
    · norm_num
    obtain ⟨n,across | up⟩ := mem_iUnion.1 body
    · norm_num [show p.2 = 1 from across.2] at cap
    · exact ((reciprocalPositive n).ne' ((show p.1 = reciprocal n from up.1).symm.trans zero)).elim
  · rintro p (rfl | body) zero short
    · exact le_rfl
    obtain ⟨n,across | up⟩ := mem_iUnion.1 body
    · simp [show p.2 = 1 from across.2] at short
    · exact ((reciprocalPositive n).ne' ((show p.1 = reciprocal n from up.1).symm.trans zero)).elim
  · intro A inside connected short z hz zero w hw
    have projects : Prod.fst '' A ⊆ ReciprocalSpace := by
      rintro _ ⟨p,member,rfl⟩
      rcases inside member with rfl | body
      · exact .inl rfl
      obtain ⟨n,across | up⟩ := mem_iUnion.1 body
      · have height := short p member
        simp [show p.2 = 1 from across.2] at height
      · exact .inr ⟨n,(show p.1 = reciprocal n from up.1).symm⟩
    exact (((countable_range reciprocal).insert (0:ℝ)).isTotallyDisconnected _ projects
      (connected.image _ continuous_fst.continuousOn) (mem_image_of_mem _ hw)
        (mem_image_of_mem _ hz)).trans zero
  · apply mem_closure_of_tendsto (reciprocalLimit.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
    exact Eventually.of_forall fun n =>
      ⟨.inr (mem_iUnion.2 ⟨n,.inr ⟨rfl,trivial⟩⟩),(reciprocalPositive n).ne'⟩

private theorem zeroFiberOpen {S : Set (ℝ × ℝ)} {cap : ℝ} (barrier : Barrier S cap)
    {Y : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    (f : Y → ℝ × ℝ) (regular : Continuous f) (inside : ∀ y, f y ∈ S) :
    IsOpen {y | (f y).1 = 0 ∧ (f y).2 ≤ cap} := by
  apply isOpen_iff_mem_nhds.2
  intro y zero
  obtain ⟨U,near,connected,short⟩ := p091_l43.1 inferInstance y _
    ((isOpen_lt regular.snd.abs continuous_const).mem_nhds
      (barrier.short _ (inside y) zero.1 zero.2))
  apply mem_of_superset near
  intro w member
  have fixed := barrier.blocked (f '' U) (image_subset_iff.2 fun t _ => inside t)
    (connected.image _ regular.continuousOn) (by rintro _ ⟨t,ht,rfl⟩; exact short ht)
    _ (mem_image_of_mem _ (mem_of_mem_nhds near)) zero.1 _ (mem_image_of_mem _ member)
  exact ⟨fixed,barrier.capped _ (inside w) fixed (short member)⟩

private theorem noArc {S : Set (ℝ × ℝ)} {cap : ℝ} (barrier : Barrier S cap)
    (f : unitInterval → ℝ × ℝ) (continuous : Continuous f)
    (inside : ∀ t, f t ∈ S) (start : f 0 = (0,0)) : (f 1).1 = 0 := by
  letI : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have closed : IsClopen {t | (f t).1 = 0 ∧ (f t).2 ≤ cap} :=
    ⟨(isClosed_eq continuous.fst continuous_const).inter
      (isClosed_le continuous.snd continuous_const),zeroFiberOpen barrier f continuous inside⟩
  exact ((Set.eq_univ_iff_forall.1 (closed.eq_univ ⟨0,by simp [start,barrier.above]⟩)) 1).1

theorem p094_l47_a (f : unitInterval → ℝ × ℝ) (regular : Continuous f)
    (inside : ∀ t, f t ∈ TwoSidedSineCurve) (start : f 0 = (0,0)) : (f 1).1 = 0 :=
  noArc sineBarrier f regular inside start
abbrev SineCurvePathFromOriginTrapped := p094_l47_a
theorem p094_l47_b (f : unitInterval → ℝ × ℝ) (regular : Continuous f)
    (inside : ∀ t, f t ∈ InfiniteComb) (start : f 0 = (0,0)) : (f 1).1 = 0 :=
  noArc combBarrier f regular inside start
abbrev CombPathFromOriginTrapped := p094_l47_b

private theorem notLocal {S : Set (ℝ × ℝ)} {cap : ℝ} (barrier : Barrier S cap) :
    ¬ LocallyConnectedSpace S := by
  intro localConnected
  obtain ⟨U,opened,equal⟩ := isOpen_induced_iff.1
    (zeroFiberOpen barrier (Subtype.val : S → ℝ × ℝ) continuous_subtype_val Subtype.property)
  have member : (0,0) ∈ U := by
    change (⟨(0,0),barrier.origin⟩ : S) ∈ Subtype.val ⁻¹' U
    rw [equal]; exact ⟨rfl,barrier.above⟩
  obtain ⟨p,inU,belongs,away⟩ := mem_closure_iff.1 barrier.approach U opened member
  apply away
  exact (show (⟨p,belongs⟩ : S) ∈ {z : S | z.val.1 = 0 ∧ z.val.2 ≤ cap} by
    rw [← equal]; exact inU).1

theorem problem_5_2_109_a : ¬ LocallyConnectedSpace ↥TwoSidedSineCurve := notLocal sineBarrier
abbrev SineCurveNotLocallyConnected := problem_5_2_109_a
theorem problem_5_2_109_b : ¬ LocallyConnectedSpace ↥InfiniteComb := notLocal combBarrier
abbrev CombNotLocallyConnected := problem_5_2_109_b
theorem problem_5_2_115 : (∀ x : InfiniteComb, IsClopen (connectedComponent x)) ∧
    ¬ LocallyConnectedSpace ↥InfiniteComb := by
  letI := isPreconnected_iff_preconnectedSpace.1 problem_5_2_108_b
  exact ⟨fun x => by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact isClopen_univ,
    problem_5_2_109_b⟩
abbrev ClopenComponentsDoNotImplyLocalConnectedness := problem_5_2_115

end Wilansky.TopologyForAnalysis.Chapter05
