import Laures.ABasicCourseInTopology.Chapter02.Projective
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 NormedSpace Filter Topology
open scoped Classical

abbrev LatitudeSphere (n : ℕ) :=
  {pair : ℝ × Rn (n+1) // pair.1 ^ 2 + ‖pair.2‖ ^ 2 = 1}

variable {m n : ℕ} (map : C(↥(UnitSphere m),↥(UnitSphere n)))

def radialMap (vector : Rn (m+1)) : Rn (n+1) :=
  if nonzero : vector ≠ 0 then
    ‖vector‖ • (map ⟨normalize vector,norm_normalize nonzero⟩).val else 0

lemma radialNorm (vector : Rn (m+1)) : ‖radialMap map vector‖ = ‖vector‖ := by
  by_cases nonzero : vector ≠ 0
  · rw [radialMap,dif_pos nonzero,norm_smul,
      show ‖(map ⟨normalize vector,norm_normalize nonzero⟩).val‖ = 1 from (map _).property,
      mul_one,Real.norm_eq_abs,abs_norm]
  · simp [radialMap,not_ne_iff.mp nonzero]

lemma continuousRadial : Continuous (radialMap map) := by
  apply continuous_iff_continuousAt.mpr
  intro vector
  by_cases nonzero : vector ≠ 0
  · let region := {point : Rn (m+1) | point ≠ 0}
    have direction : Continuous (fun point : ↥region =>
        (⟨normalize point.val,norm_normalize point.property⟩ : UnitSphere m)) :=
      ((continuous_subtype_val.norm.inv₀ (fun point => norm_ne_zero_iff.mpr point.property)).smul
        continuous_subtype_val).subtype_mk _
    have onRegion : ContinuousOn (radialMap map) region :=
      continuousOn_iff_continuous_restrict.mpr
        ((continuous_subtype_val.norm.smul (map.continuous.comp direction).subtype_val).congr
          (fun point => (dif_pos point.property).symm))
    exact onRegion.continuousAt (isOpen_compl_singleton.mem_nhds nonzero)
  · have zero := not_ne_iff.mp nonzero
    subst vector
    unfold ContinuousAt
    rw [show radialMap map 0 = 0 by simp [radialMap],tendsto_zero_iff_norm_tendsto_zero]
    simp only [radialNorm]
    simpa using (continuous_id.norm.tendsto (0 : Rn (m+1)))

def p211_l35 : C(LatitudeSphere m,LatitudeSphere n) where
  toFun point := ⟨(point.val.1,radialMap map point.val.2),by
    dsimp only
    rw [radialNorm]
    exact point.property⟩
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    ((continuousRadial map).comp continuous_subtype_val.snd)).subtype_mk _
abbrev SuspendSphereMap := @p211_l35

theorem p212_l04 (point : LatitudeSphere m) :
    (SuspendSphereMap map point).val = (point.val.1,
      if nonzero : point.val.2 ≠ 0 then
        Real.sqrt (1 - point.val.1^2) • (map ⟨normalize point.val.2,norm_normalize nonzero⟩).val
      else 0) := by
  have length : 1 - point.val.1^2 = ‖point.val.2‖^2 := by linarith [point.property]
  rw [length,Real.sqrt_sq (norm_nonneg _)]
  rfl
abbrev SuspensionAtLatitude := @p212_l04

end Laures.ABasicCourseInTopology.Chapter09
