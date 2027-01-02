import Kinsey.TopologyOfSurfaces.Chapter11.SurfacePatches
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The flux through a surface does not depend on the patch used to compute it. Two patches
with the same orientation differ by a change of variables with positive determinant. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open MeasureTheory Set Function Filter
open scoped ContDiff Topology
noncomputable section
namespace Flux

lemma det_two (T : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    T.det = (T (1,0)).1 * (T (0,1)).2 - (T (0,1)).1 * (T (1,0)).2 := by
  change LinearMap.det (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma linear_two (D : ℝ × ℝ →L[ℝ] R3) (u : ℝ × ℝ) : D u = u.1 • D (1,0) + u.2 • D (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

lemma normal_comp (D : ℝ × ℝ →L[ℝ] R3) (T : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    normal (D (T (1,0))) (D (T (0,1))) = T.det • normal (D (1,0)) (D (0,1)) := by
  rw [linear_two D (T (1,0)),linear_two D (T (0,1)),det_two]
  funext k
  fin_cases k <;> simp [normal,minor] <;> ring

lemma normal_injective {D : ℝ × ℝ →L[ℝ] R3} (h : normal (D (1,0)) (D (0,1)) ≠ 0) :
    Injective D := by
  refine (injective_iff_map_eq_zero D).mpr fun u hu => ?_
  rw [linear_two] at hu
  have c (k : Fin 3) : u.1 * D (1,0) k + u.2 * D (0,1) k = 0 := congrFun hu k
  have a (i j : Fin 3) : u.1 * minor i j (D (1,0)) (D (0,1)) = 0 := by
    unfold minor
    linear_combination D (0,1) j * c i - D (0,1) i * c j
  have b (i j : Fin 3) : u.2 * minor i j (D (1,0)) (D (0,1)) = 0 := by
    unfold minor
    linear_combination D (1,0) i * c j - D (1,0) j * c i
  have zero (t : ℝ) (m : ∀ i j, t * minor i j (D (1,0)) (D (0,1)) = 0) : t = 0 := by
    by_contra k
    refine h (funext fun l => ?_)
    have e (i j) := (mul_eq_zero.mp (m i j)).resolve_left k
    fin_cases l
    · exact e 1 2
    · exact e 2 0
    · exact e 0 1
  exact Prod.ext (zero _ a) (zero _ b)

namespace SurfacePatch
variable {S : Set R3} {ν : R3 → R3} (B C : SurfacePatch S ν)

/-- The part of one patch that lies in the room of another, and the change of parameters. -/
def shared : Set (ℝ × ℝ) := B.piece ∩ B.map ⁻¹' C.room
def change : ℝ × ℝ → ℝ × ℝ := C.back ∘ B.map

lemma shared_eq : B.shared C = left ∩ (B.domain ∩ B.map ⁻¹' C.room) := by
  ext z
  simp only [shared,piece,mem_inter_iff]
  tauto

lemma shared_open : IsOpen (B.domain ∩ B.map ⁻¹' C.room) :=
  B.map_cont.isOpen_inter_preimage B.isOpen C.room_open

lemma shared_measurable : MeasurableSet (B.shared C) := by
  rw [shared_eq]
  exact left_measurable.inter (B.shared_open C).measurableSet

lemma change_mem {z : ℝ × ℝ} (h : z ∈ B.shared C) :
    B.change C z ∈ C.shared B ∧ C.map (B.change C z) = B.map z := by
  have m := C.back_mem ⟨(B.map_mem h.1).1,h.2⟩
  refine ⟨⟨m.1,?_⟩,m.2⟩
  change C.map (C.back (B.map z)) ∈ B.room
  rw [m.2]
  exact (B.map_mem h.1).2

lemma change_back {z : ℝ × ℝ} (h : z ∈ B.shared C) : C.change B (B.change C z) = z := by
  change B.back (C.map (B.change C z)) = z
  rw [(B.change_mem C h).2,B.back_map h.1]

lemma change_image : B.change C '' B.shared C = C.shared B := by
  refine Subset.antisymm ?_ fun w hw => ⟨C.change B w,(C.change_mem B hw).1,C.change_back B hw⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (B.change_mem C hz).1

lemma change_cont : ContinuousOn (B.change C) (B.shared C) :=
  C.back_cont.comp (B.map_cont.mono fun _ hz => hz.1.1) fun _ hz => ⟨(B.map_mem hz.1).1,hz.2⟩

lemma left_unique : UniqueDiffOn ℝ left := by
  refine uniqueDiffOn_convex ?_ ⟨(-1,0),?_⟩
  · exact (convex_Iic (0:ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  · refine mem_interior.mpr ⟨{z | z.1 < 0},fun z hz => le_of_lt (show z.1 < 0 from hz),
      isOpen_lt continuous_fst continuous_const,?_⟩
    norm_num

lemma shared_unique {z : ℝ × ℝ} (h : z ∈ B.shared C) : UniqueDiffWithinAt ℝ (B.shared C) z := by
  rw [shared_eq] at h ⊢
  exact (left_unique z h.1).inter ((B.shared_open C).mem_nhds h.2)

/-- The change of parameters is differentiable, and its determinant compares the normals. -/
lemma change_deriv (hν : ∀ x ∈ S, ν x ≠ 0) {z : ℝ × ℝ} (h : z ∈ B.shared C) :
    ∃ T : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivWithinAt (B.change C) T (B.shared C) z ∧ 0 < T.det ∧
      B.across z = T.det • C.across (B.change C z) := by
  obtain ⟨hw,ew⟩ := B.change_mem C h
  set w := B.change C z with dw
  obtain ⟨c,c0,ec⟩ := B.turn z h.1
  obtain ⟨d,d0,ed⟩ := C.turn w hw.1
  have inS : B.map z ∈ S := (B.map_mem h.1).1
  rw [ew] at ed
  have inj := normal_injective (D := fderiv ℝ C.map w)
    (by rw [ed]; exact smul_ne_zero d0.ne' (hν _ inS))
  obtain ⟨E,hE⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℝ C.map w : ℝ × ℝ →ₗ[ℝ] R3) (LinearMap.ker_eq_bot.mpr inj)
  let E' : R3 →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap E
  have sC := (C.smooth.contDiffAt (C.isOpen.mem_nhds hw.1.1)).hasStrictFDerivAt (by norm_num)
  have sB := ((B.smooth.contDiffAt (B.isOpen.mem_nhds h.1.1)).differentiableAt (by norm_num)).hasFDerivAt
  have id' : E'.comp (fderiv ℝ C.map w) = (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
    ContinuousLinearMap.ext fun u => LinearMap.congr_fun hE u
  have sq : HasStrictFDerivAt (fun w => E' (C.map w))
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) w := by
    rw [← id']
    exact E'.hasStrictFDerivAt.comp w sC
  let L := sq.localInverse _ _ _
  have dL : HasFDerivAt L ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (E' (C.map w)) := sq.to_localInverse.hasFDerivAt
  let T := (((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp E').comp
    (fderiv ℝ B.map z)
  have near : B.change C =ᶠ[𝓝[B.shared C] z] fun y => L (E' (B.map y)) := by
    have t : Tendsto (B.change C) (𝓝[B.shared C] z) (𝓝 w) := B.change_cont C z h
    filter_upwards [t.eventually sq.eventually_left_inverse,self_mem_nhdsWithin] with y hy hys
    have k := (B.change_mem C hys).2
    rw [← k]
    exact hy.symm
  have dT : HasFDerivWithinAt (B.change C) T (B.shared C) z := by
    have k : HasFDerivAt (fun y => L (E' (B.map y))) T z := by
      rw [ew] at dL
      exact (dL.comp (B.map z) E'.hasFDerivAt).comp z sB
    exact k.hasFDerivWithinAt.congr_of_eventuallyEq near (near.self_of_nhdsWithin h)
  have chain : fderiv ℝ B.map z = (fderiv ℝ C.map w).comp T := by
    refine (B.shared_unique C h).eq sB.hasFDerivWithinAt ?_
    exact (sC.hasFDerivAt.comp_hasFDerivWithinAt z dT).congr
      (fun y hy => (B.change_mem C hy).2.symm) ew.symm
  have e : B.across z = T.det • C.across w := by
    unfold across
    rw [chain]
    exact normal_comp _ T
  refine ⟨T,dT,?_,e⟩
  change normal _ _ = _ at e
  rw [ec,across,ed,smul_smul] at e
  have f : c = T.det * d := by
    by_contra k
    exact hν _ inS ((smul_eq_zero.mp (by rw [sub_smul,e,sub_self] : (c - T.det * d) • ν (B.map z) = 0)).resolve_left
      (sub_ne_zero.mpr k))
  exact pos_of_mul_pos_left (f ▸ c0) d0.le

/-- The flux of a field that vanishes outside both rooms is the same in both patches. -/
theorem flux_change (hν : ∀ x ∈ S, ν x ≠ 0) {h : R3 → R3}
    (zero : ∀ x ∈ S, ¬ (x ∈ B.room ∧ x ∈ C.room) → h x = 0) : B.flux h = C.flux h := by
  have cut (B C : SurfacePatch S ν) (zero : ∀ x ∈ S, ¬ (x ∈ B.room ∧ x ∈ C.room) → h x = 0) :
      B.flux h = ∫ z in B.shared C, dot (h (B.map z)) (B.across z) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun z => dot (h (B.map z)) (B.across z)) B.piece_measurable inter_subset_left
      fun z hz => ?_)
    have e := zero _ (B.map_mem hz.1).1 fun k => hz.2 ⟨hz.1,k.2⟩
    simp [dot,e]
  rw [cut B C zero,cut C B fun x hx k => zero x hx fun l => k l.symm,← B.change_image C]
  choose! T dT pos eT using fun z => B.change_deriv C hν (z := z)
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (B.shared_measurable C) dT
    (LeftInvOn.injOn fun z hz => B.change_back C hz)]
  refine setIntegral_congr_fun (B.shared_measurable C) fun z hz => ?_
  change dot (h (B.map z)) (B.across z) =
    |(T z).det| * dot (h (C.map (B.change C z))) (C.across (B.change C z))
  rw [(B.change_mem C hz).2,eT z hz,abs_of_pos (pos z hz)]
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end SurfacePatch
end Flux
end
end Kinsey.TopologyOfSurfaces.Chapter11
