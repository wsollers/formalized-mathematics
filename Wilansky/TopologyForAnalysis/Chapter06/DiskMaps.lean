import Wilansky.TopologyForAnalysis.Chapter06.Gluing
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Piecewise

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Metric Topology Filter Function Real

def boundaryPoint (z : Circle) : Disk :=
  ⟨z.val,by simp [Disk,mem_closedBall,Circle.norm_coe]⟩

private theorem continuousBoundary : Continuous boundaryPoint :=
  (show Continuous fun z : Circle => (z : ℂ) from continuous_subtype_val).subtype_mk _

abbrev separatedPieces := Disk ∪ sphere (3:ℂ) 1
def outerCopy (z : Circle) : separatedPieces :=
  ⟨(z : ℂ) + 3,Or.inr (by simp [mem_sphere,dist_eq_norm,Circle.norm_coe])⟩

private theorem piecesApart {x : ℂ} (inside : x ∈ Disk) (outside : x ∈ sphere (3:ℂ) 1) :
    False := by
  have gap := dist_triangle (0:ℂ) x 3
  rw [dist_comm 0 x,show dist x 3 = 1 from outside] at gap
  have radius : dist x 0 ≤ 1 := inside
  have length : dist (0:ℂ) 3 = 3 := by norm_num
  linarith

theorem problem_6_5_6 : ∃ S : Set separatedPieces, Chapter04.Retract S ∧ Nonempty (S ≃ₜ Circle) := by
  classical
  let U : Set separatedPieces := Subtype.val ⁻¹' sphere (3:ℂ) 1
  have complementary : Uᶜ = Subtype.val ⁻¹' Disk := by
    ext x
    exact ⟨fun absent => x.property.resolve_right absent,fun member => piecesApart member⟩
  have both : IsClopen U := ⟨isClosed_sphere.preimage continuous_subtype_val,
    isClosed_compl_iff.mp (by rw [complementary]; exact isClosed_closedBall.preimage continuous_subtype_val)⟩
  let move (x : separatedPieces) : ℂ := if x ∈ U then x.val - 3 else -1
  have regular : Continuous move := Continuous.if
    (by change ∀ x ∈ frontier U, _; rw [both.frontier_eq]; simp)
    (continuous_subtype_val.sub continuous_const) continuous_const
  have onCircle (x : separatedPieces) : move x ∈ sphere (0:ℂ) 1 := by
    by_cases member : x ∈ U
    · have unit : dist x.val 3 = 1 := member
      simpa [move,member,mem_sphere,dist_eq_norm] using unit
    simp [move,member,mem_sphere]
  refine Chapter04.problem_4_2_32.mpr ⟨fun x => ⟨move x,onCircle x⟩,outerCopy,
    regular.subtype_mk _,(continuous_subtype_val.add continuous_const).subtype_mk _,?_⟩
  intro z
  have member : outerCopy z ∈ U := by
    change dist ((z : ℂ) + 3) 3 = 1
    simp [dist_eq_norm,Circle.norm_coe]
  apply Subtype.ext
  have translated : move (outerCopy z) = (outerCopy z).val - 3 := if_pos member
  exact translated.trans (add_sub_cancel_right (z : ℂ) 3)
abbrev TranslatedCircleRetract := problem_6_5_6

theorem problem_6_5_207 {f : Disk → Circle} (regular : Continuous f) :
    ∃ turns : Disk → ℝ, Continuous turns ∧ ∀ z, Circle.exp (2 * π * turns z) = f z := by
  let center : Disk := ⟨0,by simp [Disk]⟩
  have convex : Convex ℝ Disk := convex_closedBall _ _
  letI := convex.contractibleSpace ⟨center.val,center.property⟩
  letI := convex.locallyPathConnectedSpace
  obtain ⟨angle,atCenter⟩ := Circle.exp_surjective (f center)
  obtain ⟨lift,⟨_,projects⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨f,regular⟩ : C(Disk,Circle)) center angle atCenter
  refine ⟨fun z => lift z / (2 * π),lift.continuous.div_const _,fun z => ?_⟩
  rw [mul_div_cancel₀ _ (show (2:ℝ) * π ≠ 0 by positivity)]
  exact congrFun projects z
abbrev ContinuousAngleOnDisk := @problem_6_5_207

theorem problem_6_5_208 {f : Disk → Circle} (regular : Continuous f) :
    ∃ z : Circle, f (boundaryPoint z) = f (boundaryPoint (-z)) := by
  obtain ⟨turns,continuous,lifts⟩ := problem_6_5_207 regular
  let difference (z : Circle) := turns (boundaryPoint z) - turns (boundaryPoint (-z))
  have varying : Continuous difference :=
    (continuous.comp continuousBoundary).sub (continuous.comp (continuousBoundary.comp continuous_neg))
  have bothSigns : difference (-1) = -difference 1 := by simp [difference]
  have crosses : ∃ z ∈ (univ : Set Circle), difference z = 0 := by
    rcases le_total (difference 1) 0 with low | high
    · exact isPreconnected_univ.intermediate_value (mem_univ 1) (mem_univ (-1))
        varying.continuousOn ⟨low,by linarith⟩
    exact isPreconnected_univ.intermediate_value (mem_univ (-1)) (mem_univ 1)
      varying.continuousOn ⟨by linarith,high⟩
  obtain ⟨z,_,zero⟩ := crosses
  have equal : turns (boundaryPoint z) = turns (boundaryPoint (-z)) := sub_eq_zero.mp zero
  exact ⟨z,by rw [← lifts,← lifts,equal]⟩
abbrev AntipodalBoundaryAgreement := @problem_6_5_208

private def direction (w : ℂ) (nz : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    simp [norm_div,abs_of_nonneg (norm_nonneg w),div_self (norm_ne_zero_iff.mpr nz)])⟩

private theorem commonDirection {g : Disk → ℂ} (regular : Continuous g)
    (avoids : ∀ x, g x ≠ 0) :
    ∃ z : Circle, direction (g (boundaryPoint z)) (avoids _) =
      direction (g (boundaryPoint (-z))) (avoids _) := by
  apply problem_6_5_208 (f := fun x => direction (g x) (avoids x))
  exact (regular.div (Complex.continuous_ofReal.comp regular.norm)
    fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (avoids x))).subtype_mk _

abbrev roundSphere := {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}
def opposite (p : roundSphere) : roundSphere :=
  ⟨-p.val,by
    change ‖-p.val.1‖ ^ 2 + (-p.val.2) ^ 2 = 1
    rw [norm_neg,neg_sq]
    exact p.property⟩

private theorem diskNorm (x : Disk) : ‖x.val‖ ≤ 1 := by
  simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.property

private def upper (x : Disk) : roundSphere :=
  ⟨(x.val,√(1 - ‖x.val‖ ^ 2)),by
    change ‖x.val‖ ^ 2 + (√(1 - ‖x.val‖ ^ 2)) ^ 2 = 1
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg x.val,diskNorm x])]; ring⟩

theorem problem_6_5_209 (f : roundSphere → ℂ) (regular : Continuous f) :
    ∃ p, f p = f (opposite p) := by
  by_contra! different
  have continuousUpper : Continuous upper := by
    exact (continuous_subtype_val.prodMk
      (continuous_const.sub (continuous_subtype_val.norm.pow 2)).sqrt).subtype_mk _
  have continuousOpposite : Continuous opposite := continuous_subtype_val.neg.subtype_mk _
  let gap (x : Disk) := f (upper x) - f (opposite (upper x))
  have varies : Continuous gap := (regular.comp continuousUpper).sub
    (regular.comp (continuousOpposite.comp continuousUpper))
  obtain ⟨z,same⟩ := commonDirection varies (fun x => sub_ne_zero.mpr (different _))
  have reversed : gap (boundaryPoint (-z)) = -gap (boundaryPoint z) := by
    have equator : upper (boundaryPoint (-z)) = opposite (upper (boundaryPoint z)) := by
      apply Subtype.ext
      simp [upper,opposite,boundaryPoint,Circle.norm_coe]
    have twice (p : roundSphere) : opposite (opposite p) = p := Subtype.ext (neg_neg _)
    simp [gap,equator,twice]
  have equal := congrArg (fun v : Circle => (v : ℂ)) same
  change gap (boundaryPoint z) / (‖gap (boundaryPoint z)‖ : ℂ) =
    gap (boundaryPoint (-z)) / (‖gap (boundaryPoint (-z))‖ : ℂ) at equal
  rw [reversed,norm_neg,neg_div] at equal
  exact (Circle.coe_ne_zero (direction (gap (boundaryPoint z))
    (sub_ne_zero.mpr (different _)))) (neg_eq_self.mp equal.symm)
abbrev SpherePlaneAntipodalCoincidence := problem_6_5_209

theorem problem_6_5_210_a : ¬ ∃ r : Disk → Circle, Continuous r ∧ LeftInverse r boundaryPoint := by
  rintro ⟨r,regular,retract⟩
  obtain ⟨z,same⟩ := problem_6_5_208 regular
  rw [retract,retract] at same
  exact Circle.neg_ne_self z same.symm
abbrev CircleNotDiskRetract := problem_6_5_210_a

theorem problem_6_5_6_b : ¬ ∃ r : separatedPieces → Circle, Continuous r ∧
    ∀ z, r (inclusion (subset_union_left : Disk ⊆ separatedPieces) (boundaryPoint z)) = z := by
  rintro ⟨r,regular,fixes⟩
  exact problem_6_5_210_a ⟨_,regular.comp (continuous_inclusion
    (subset_union_left : Disk ⊆ separatedPieces)),fixes⟩
abbrev OriginalBoundaryNotRetract := problem_6_5_6_b

private def dot (w z : ℂ) := w.re * z.re + w.im * z.im

private theorem boundaryZero {g : Disk → ℂ} (regular : Continuous g)
    (outward : ∀ z : Circle, g (boundaryPoint z) ≠ 0 → 0 < dot (g (boundaryPoint z)) z) :
    ∃ x, g x = 0 := by
  by_contra! avoids
  obtain ⟨z,same⟩ := commonDirection regular avoids
  have positive (u : Circle) :
      0 < dot (direction (g (boundaryPoint u)) (avoids _)) u := by
    simpa [direction,dot,div_mul_eq_mul_div,← add_div] using
      div_pos (outward u (avoids _)) (norm_pos_iff.mpr (avoids (boundaryPoint u)))
  have first := positive z
  have second := positive (-z)
  rw [← same] at second
  simp only [dot,Circle.coe_neg,Complex.neg_re,Complex.neg_im,mul_neg] at first second
  linarith

theorem problem_6_5_210_b {f : Disk → Disk} (regular : Continuous f) : ∃ x, f x = x := by
  let gap (x : Disk) := x.val - (f x).val
  have varies : Continuous gap := continuous_subtype_val.sub (continuous_subtype_val.comp regular)
  have outward (z : Circle) (different : gap (boundaryPoint z) ≠ 0) :
      0 < dot (gap (boundaryPoint z)) z := by
    let w := (f (boundaryPoint z)).val
    have bound : ‖w‖ ≤ 1 := diskNorm (f (boundaryPoint z))
    have size : Complex.normSq w ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    have positive : 0 < Complex.normSq ((z : ℂ) - w) := by
      rw [Complex.normSq_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr different) 2
    have unit := Circle.normSq_coe z
    change 0 < dot ((z : ℂ) - w) z
    simp only [dot,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at unit size positive ⊢
    nlinarith
  obtain ⟨x,zero⟩ := boundaryZero varies outward
  exact ⟨x,Subtype.ext (sub_eq_zero.mp zero).symm⟩
abbrev ClosedDiskFixedPoint := @problem_6_5_210_b

theorem problem_6_5_211 {f : ℂ → ℂ} (regular : Continuous f)
    (asymptotic : Tendsto (fun z => f z / z) (cocompact ℂ) (𝓝 1)) : ∃ z, f z = 0 := by
  have eventuallyPositive : ∀ᶠ z in cocompact ℂ, 0 < (f z / z).re :=
    ((Complex.continuous_re.continuousAt.tendsto.comp asymptotic).eventually
      (lt_mem_nhds (by simp : (0:ℝ) < (1:ℂ).re)))
  obtain ⟨r,large⟩ := closedBall_compl_subset_of_mem_cocompact eventuallyPositive 0
  let radius := |r| + 1
  have positive : 0 < radius := by unfold radius; positivity
  let scale (x : Disk) := (radius : ℂ) * x.val
  have outward (z : Circle) (_ : f (scale (boundaryPoint z)) ≠ 0) :
      0 < dot (f (scale (boundaryPoint z))) z := by
    let w := scale (boundaryPoint z)
    have length : ‖w‖ = radius := by
      simp [w,scale,boundaryPoint,norm_mul,Circle.norm_coe,abs_of_pos positive]
    have sign : 0 < (f w / w).re :=
      large (show w ∈ (closedBall (0:ℂ) r)ᶜ from by
        simp only [mem_compl_iff,mem_closedBall,dist_zero_right,length,not_le]
        unfold radius; linarith [le_abs_self r])
    rw [Complex.div_re,← add_div] at sign
    have den : 0 < Complex.normSq w := by rw [Complex.normSq_eq_norm_sq,length]; positivity
    have num := (div_pos_iff_of_pos_right den).mp sign
    have identity : (f w).re * w.re + (f w).im * w.im = radius * dot (f w) z := by
      simp only [w,scale,boundaryPoint,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,dot]
      ring
    rw [identity] at num
    exact pos_of_mul_pos_right num positive.le
  obtain ⟨x,zero⟩ := boundaryZero (regular.comp (show Continuous scale from
    continuous_const.mul continuous_subtype_val)) outward
  exact ⟨scale x,zero⟩
abbrev AsymptoticallyIdentityHasZero := @problem_6_5_211

end Wilansky.TopologyForAnalysis.Chapter06
