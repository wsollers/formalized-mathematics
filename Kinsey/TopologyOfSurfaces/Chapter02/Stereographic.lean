import Kinsey.TopologyOfSurfaces.Chapter02.Neighborhoods
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.Module

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Metric Module Set
open scoped RealInnerProductSpace
noncomputable section

abbrev p031_l27 := ↥(sphere (0 : Point 3) 1)
abbrev UnitTwoSphere := p031_l27

variable {v : Point 3}
abbrev Ground (v : Point 3) := ↥((ℝ ∙ v)ᗮ)
abbrev Puncture (v : Point 3) := {y : UnitTwoSphere | y.val ≠ v}

def definition_2_21 (hv : ‖v‖ = 1) : Puncture v ≃ₜ Ground v where
  toFun y := stereoToFun v y.val.val
  invFun w := ⟨stereoInvFun hv w, fun h => stereoInvFun_ne_north_pole hv w (Subtype.ext h)⟩
  left_inv y := Subtype.ext (stereo_left_inv hv y.property)
  right_inv := stereo_right_inv hv
  continuous_toFun := (stereographic hv).continuousOn.comp_continuous continuous_subtype_val
    (fun y : Puncture v => fun h => y.property (congrArg Subtype.val (Set.eq_of_mem_singleton h)))
  continuous_invFun := (continuous_stereoInvFun hv).subtype_mk _
abbrev StereographicChart := @definition_2_21

theorem figure_2_16 (hv : ‖v‖ = 1) (y : Puncture v) :
    Nonempty (Puncture v ≃ₜ Point 2) ∧
    ∃! t : ℝ, 0 ≤ t ∧ v + t • (y.val.val - v) = (definition_2_21 hv y).val - v := by
  letI : Fact (finrank ℝ (Point 3) = 2 + 1) := ⟨by simp [Point, p013_l25]⟩
  let J := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (show v ≠ 0 from norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))).repr.toHomeomorph
  refine ⟨⟨(definition_2_21 hv).trans J⟩, ?_⟩
  obtain ⟨w,rfl⟩ := (definition_2_21 hv).symm.surjective y
  rw [Homeomorph.apply_symm_apply]
  let q := ‖w‖^2 + (4:ℝ)
  have hq : 0 < q := by unfold q; positivity
  change ∃! t : ℝ, 0 ≤ t ∧ v + t • ((stereoInvFun hv w).val - v) = w.val - v
  have e : v + (q/4) • ((stereoInvFun hv w).val - v) = w.val - v := by
    rw [stereoInvFun_apply]
    change v + (q/4) • (q⁻¹ • ((4:ℝ) • w.val + (‖w‖^2-4) • v) - v) = _
    rw [smul_sub,smul_smul,show q/4*q⁻¹ = 1/4 by field_simp]
    unfold q
    module
  refine ⟨q/4,⟨by positivity,e⟩,fun t ht => ?_⟩
  have hne : (stereoInvFun hv w).val - v ≠ 0 := sub_ne_zero.mpr
    (fun he => stereoInvFun_ne_north_pole hv w (Subtype.ext he))
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel (ht.2.trans e.symm) :
      (t-q/4) • ((stereoInvFun hv w).val - v) = 0)).resolve_right hne)
abbrev UniqueTangentPlaneIntersection := @figure_2_16

private lemma onImage (hv : ‖v‖ = 1) (A : Set (Puncture v)) (w : Ground v) :
    w ∈ definition_2_21 hv '' A ↔ (definition_2_21 hv).symm w ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩; simpa using hy
  · exact fun h => ⟨_,h,Homeomorph.apply_symm_apply _ _⟩

theorem exercise_2_26_1 (hv : ‖v‖ = 1) :
    definition_2_21 hv '' {y : Puncture v | ⟪v,y.val.val⟫ = 0} = sphere 0 2 := by
  ext w
  rw [onImage, mem_sphere,dist_zero_right]
  change ⟪v,(stereoInvFun hv w).val⟫ = 0 ↔ _
  have hw : ⟪v,w.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hd : ‖w‖^2 + (4:ℝ) ≠ 0 := by positivity
  rw [stereoInvFun_apply, inner_smul_right, inner_add_right,inner_smul_right,hw,
    inner_smul_right,real_inner_self_eq_norm_mul_norm,hv]
  simp only [mul_zero,zero_add,one_mul,mul_one,mul_eq_zero,inv_eq_zero,hd,false_or]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]
abbrev EquatorCircleOfRadiusTwo := @exercise_2_26_1

def ray (d : Ground v) : Set (Ground v) := {w | ∃ r : ℝ, 0 ≤ r ∧ w = r • d}

theorem exercise_2_26_2 (hv : ‖v‖ = 1) (d : Ground v) (_ : ‖d‖ = 1) :
    definition_2_21 hv '' {y : Puncture v |
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto y.val.val ∈ ray d} = ray d := by
  ext w
  rw [onImage]
  change (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (stereoInvFun hv w).val ∈ ray d ↔ _
  rw [stereoInvFun_apply,map_smul,map_add,map_smul,map_smul,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,smul_zero,add_zero,smul_smul]
  let c := (‖w‖^2 + (4:ℝ))⁻¹ * 4
  have hc : 0 < c := by unfold c; positivity
  change c • w ∈ ray d ↔ _
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨c⁻¹*r,by positivity,by rw [← smul_smul,← h,inv_smul_smul₀ hc.ne']⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨c*r,by positivity,by rw [h,smul_smul]⟩
abbrev LongitudeRay := @exercise_2_26_2

-- Inward normals specify the three hemispheres. Equality selects their great-circle sides.
def side (a v : Point 3) (w : Ground v) :=
  4 * ⟪a,w.val⟫ + (‖w‖^2 - 4) * ⟪a,v⟫

private theorem triangleSides (hv : ‖v‖ = 1) (a : Fin 3 → Point 3) :
    definition_2_21 hv '' {y : Puncture v | ∀ i, 0 ≤ ⟪a i,y.val.val⟫} =
      {w | ∀ i, 0 ≤ side (a i) v w} ∧
    ∀ j, definition_2_21 hv '' {y : Puncture v |
      (∀ i, 0 ≤ ⟪a i,y.val.val⟫) ∧ ⟪a j,y.val.val⟫ = 0} =
      {w | (∀ i, 0 ≤ side (a i) v w) ∧ side (a j) v w = 0} := by
  have e (w : Ground v) (i : Fin 3) :
      ⟪a i,((definition_2_21 hv).symm w).val.val⟫ =
        (‖w‖^2 + 4)⁻¹ * side (a i) v w := by
    change ⟪a i,(stereoInvFun hv w).val⟫ = _
    rw [stereoInvFun_apply,inner_smul_right,inner_add_right,inner_smul_right,inner_smul_right]
    rfl
  have pos (w : Ground v) : 0 < (‖w‖^2 + 4)⁻¹ := by positivity
  constructor
  · ext w
    simp only [onImage,mem_setOf_eq,e,mul_nonneg_iff_of_pos_left (pos w)]
  · intro j
    ext w
    simp only [onImage,mem_setOf_eq,e,mul_nonneg_iff_of_pos_left (pos w),
      mul_eq_zero,(pos w).ne',false_or]

abbrev EdgeParameter := ↥(Icc (0:ℝ) 1)

theorem exercise_2_26_3 (hv : ‖v‖ = 1) (a : Fin 3 → Point 3)
    (γ : Fin 3 → EdgeParameter → Puncture v) (hc : ∀ i, Continuous (γ i))
    (hi : ∀ i, Function.Injective (γ i)) :
    let s := definition_2_21 hv
    (∀ i, Continuous (s ∘ γ i) ∧ Function.Injective (s ∘ γ i) ∧
      ∀ t, s (γ i t) = (2 / (1 - ⟪v,(γ i t).val.val⟫)) •
        (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (γ i t).val.val) ∧
    (∀ i j t r, s (γ i t) = s (γ j r) ↔ γ i t = γ j r) ∧
    s '' {y : Puncture v | ∀ i, 0 ≤ ⟪a i,y.val.val⟫} =
      {w | ∀ i, 0 ≤ side (a i) v w} ∧
    ∀ j, s '' {y : Puncture v |
      (∀ i, 0 ≤ ⟪a i,y.val.val⟫) ∧ ⟪a j,y.val.val⟫ = 0} =
      {w | (∀ i, 0 ≤ side (a i) v w) ∧ side (a j) v w = 0} := by
  intro s
  exact ⟨fun i => ⟨s.continuous.comp (hc i),s.injective.comp (hi i),fun _ => rfl⟩,
    fun _ _ _ _ => s.injective.eq_iff,triangleSides hv a⟩
abbrev ProjectedTriangleAndSides := @exercise_2_26_3

end
end Kinsey.TopologyOfSurfaces.Chapter02
