import Kinsey.TopologyOfSurfaces.Chapter02.FixedPoints
import Kinsey.TopologyOfSurfaces.Chapter03.Quotients
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Sphere

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section
open Chapter02 Set Metric Classical

variable {A : Type} [MetricSpace A] (s : Set A)

private def pinch (x : A) : OnePoint s :=
  if h : x ∈ s then OnePoint.some ⟨x,h⟩ else OnePoint.infty

private lemma pinch_inside (x : s) : pinch s x.val = OnePoint.some x :=
  dif_pos x.property

private lemma away (U : Set (OnePoint s)) (hu : OnePoint.infty ∉ U) :
    pinch s ⁻¹' U = Subtype.val '' (OnePoint.some ⁻¹' U : Set s) := by
  ext x
  constructor
  · intro h
    change pinch s x ∈ U at h
    by_cases e : x ∈ s
    · exact ⟨⟨x,e⟩,by rw [pinch,dif_pos e] at h; exact h,rfl⟩
    · rw [pinch,dif_neg e] at h
      exact (hu h).elim
  · rintro ⟨y,hy,rfl⟩
    change pinch s y.val ∈ U
    rwa [pinch_inside]

private lemma pinch_cont (hs : IsOpen s) : Continuous (pinch s) := by
  rw [continuous_def]
  intro U hu
  obtain ⟨hk,ho⟩ := OnePoint.isOpen_def.mp hu
  by_cases h : OnePoint.infty ∈ U
  · rw [← isClosed_compl_iff,← preimage_compl,away s Uᶜ (not_not.mpr h),preimage_compl]
    exact ((hk h).image continuous_subtype_val).isClosed
  · rw [away s U h]
    exact hs.isOpenMap_subtype_val _ ho

private lemma pinch_fiber (x y : A) :
    pinch s x = pinch s y ↔ x = y ∨ (x ∉ s ∧ y ∉ s) := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · simp [pinch,hx,hy,Subtype.ext_iff]
  · have ne : x ≠ y := fun h => hy (h ▸ hx)
    simp [pinch,hx,hy,ne]
  · have ne : x ≠ y := fun h => hx (h.symm ▸ hy)
    simp [pinch,hx,hy,ne]
  · simp [pinch,hx,hy]

abbrev closedDisc (n : ℕ) := ↥(closedBall (0 : Point n) 1)

theorem p139_l06_realization (n : ℕ) (hn : 1 < n) :
    ∃ R : Setoid (closedDisc n),
      (∀ x y, R.r x y ↔ x = y ∨ (‖x.val‖ = 1 ∧ ‖y.val‖ = 1)) ∧
      Nonempty (Quotient R ≃ₜ UnitSphere n) := by
  letI : NeZero n := ⟨by omega⟩
  letI : CompactSpace (closedDisc n) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let u : Set (closedDisc n) := Subtype.val ⁻¹' ball (0 : Point n) 1
  have ho : IsOpen u := isOpen_ball.preimage continuous_subtype_val
  letI : LocallyCompactSpace u := ho.locallyCompactSpace
  have rim (x : closedDisc n) : x ∉ u ↔ ‖x.val‖ = 1 := by
    have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
    simp only [u,mem_preimage,mem_ball,dist_zero_right,not_lt]
    exact ⟨fun h => le_antisymm hx h,fun h => h.ge⟩
  have onto : Function.Surjective (pinch u) := by
    intro t
    induction t using OnePoint.rec with
    | infty =>
      obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Point n))).mpr zero_le_one
      let y : closedDisc n := ⟨x,sphere_subset_closedBall hx⟩
      exact ⟨y,dif_neg ((rim y).mpr (by simpa [y,mem_sphere] using hx))⟩
    | coe x => exact ⟨x.val,pinch_inside u x⟩
  let e : u ≃ₜ ball (0 : Point n) 1 :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,ball_subset_closedBall x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let c : OnePoint (Point n) ≃ₜ UnitSphere n :=
    onePointEquivSphereOfFinrankEq (by simp [Point,p013_l25])
  refine ⟨Setoid.ker (pinch u),fun x y => ?_,
    ⟨((Chapter03.compactModel (pinch_cont u ho) onto).trans
      (e.trans Homeomorph.unitBall.symm).onePointCongr).trans c⟩⟩
  change pinch u x = pinch u y ↔ _
  rw [pinch_fiber,rim,rim]
abbrev DiscModuloBoundaryIsSphere := p139_l06_realization

end
end Kinsey.TopologyOfSurfaces.Chapter06
