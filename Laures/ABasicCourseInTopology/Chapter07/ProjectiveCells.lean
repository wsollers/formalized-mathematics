import Laures.ABasicCourseInTopology.Chapter02.Cells
import Laures.ABasicCourseInTopology.Chapter03.QuotientSeparation
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Projectivization Topology Set

def splitFrame (n : ℕ) : (Rn n × ℝ) ≃L[ℝ] Rn (n+1) :=
  (LinearEquiv.ofFinrankEq (R := ℝ) (Rn n × ℝ) (Rn (n+1))
    (by simp [Rn,Module.finrank_prod])).toContinuousLinearEquiv

def rimLines (m : ℕ) : C(↥(Rim (m+1)),RealProjective m) :=
  ⟨fun z => sphereLine m ⟨z.val,rim_norm.mp z.property⟩,
    (example_2_4_12 m).2.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem rimLinesOnto (m : ℕ) : Function.Surjective (rimLines m) := by
  intro l
  obtain ⟨z,rfl⟩ := (example_2_4_12 m).2.surjective l
  exact ⟨⟨z.val,rim_norm.mpr z.property⟩,rfl⟩

variable {n : ℕ}
def capVector (x : Disk n) : Rn (n+1) := splitFrame n (x.val,1 - ‖x.val‖)

lemma cap_ne (x : Disk n) : capVector x ≠ 0 := by
  intro h
  have e := (splitFrame n).injective (h.trans (map_zero (splitFrame n)).symm)
  have a : x.val = 0 := congrArg Prod.fst e
  have b : 1 - ‖x.val‖ = 0 := congrArg Prod.snd e
  simp [a] at b

def capLine (n : ℕ) : C(↥(Disk n),RealProjective n) :=
  ⟨fun x => mk ℝ (capVector x) (cap_ne x),
    (lineProjection ℝ (Rn (n+1))).continuous.comp
      ((show Continuous (capVector (n := n)) by unfold capVector; fun_prop).subtype_mk cap_ne)⟩

theorem capLine_surjective (n : ℕ) : Function.Surjective (capLine n) := by
  intro l
  obtain ⟨⟨w,hw⟩,rfl⟩ := (lineProjection ℝ (Rn (n+1))).surjective l
  obtain ⟨⟨z,t⟩,rfl⟩ := (splitFrame n).surjective w
  let d := ‖z‖ + |t|
  have hd : 0 < d := by
    by_contra! h
    have hz : z = 0 := norm_eq_zero.mp (le_antisymm (by unfold d at h; linarith [abs_nonneg t])
      (norm_nonneg _))
    have ht : t = 0 := abs_eq_zero.mp (by
      unfold d at h
      linarith [norm_nonneg z, abs_nonneg t])
    exact hw (by rw [hz,ht]; exact map_zero (splitFrame n))
  let a : ℝ := if t < 0 then -d⁻¹ else d⁻¹
  have ha : ‖a‖ = d⁻¹ := by unfold a; split <;> simp [Real.norm_eq_abs,abs_of_pos hd]
  have ht : a*t = d⁻¹ * |t| := by
    unfold a
    split
    · rw [abs_of_neg ‹_›,neg_mul,mul_neg]
    rw [abs_of_nonneg (le_of_not_gt ‹_›)]
  have eq : ‖a • z‖ + a*t = 1 := by rw [norm_smul,ha,ht,← mul_add]; exact inv_mul_cancel₀ hd.ne'
  let x : Disk n := ⟨a • z,disk_norm.mpr (by
    have : 0 ≤ a*t := by rw [ht]; exact mul_nonneg (inv_nonneg.mpr hd.le) (abs_nonneg _)
    linarith)⟩
  refine ⟨x,(mk_eq_mk_iff' ℝ (capVector x) (splitFrame n (z,t)) (cap_ne x) hw).mpr ⟨a,?_⟩⟩
  change a • splitFrame n (z,t) = splitFrame n (a • z,1 - ‖a • z‖)
  rw [← (splitFrame n).map_smul]
  exact congrArg (splitFrame n) (Prod.ext rfl (show a*t = 1 - ‖a • z‖ by linarith))

theorem cap_fiber (x y : Disk n) :
    capLine n x = capLine n y ↔ x = y ∨ (‖x.val‖ = 1 ∧ x.val = -y.val) := by
  change mk ℝ _ (cap_ne x) = mk ℝ _ (cap_ne y) ↔ _
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a,h⟩
    unfold capVector at h
    rw [← (splitFrame n).map_smul] at h
    have e := (splitFrame n).injective h
    have l : a • y.val = x.val := congrArg Prod.fst e
    have r : a * (1-‖y.val‖) = 1-‖x.val‖ := congrArg Prod.snd e
    have d : |a| * (1-‖y.val‖) = 1-‖x.val‖ := by
      simpa [abs_mul,abs_of_nonneg (sub_nonneg.mpr (disk_norm.mp x.property)),
        abs_of_nonneg (sub_nonneg.mpr (disk_norm.mp y.property))] using congrArg abs r
    have k : |a| * ‖y.val‖ = ‖x.val‖ := by simpa [norm_smul,Real.norm_eq_abs] using congrArg norm l
    have m : |a| = 1 := by linarith
    rcases (abs_eq zero_le_one).mp m with rfl|rfl
    · exact .inl (Subtype.ext (by simpa using l.symm))
    · simp only [abs_neg,abs_one] at k
      exact .inr ⟨by linarith,by simpa using l.symm⟩
  · rintro (rfl|⟨h,e⟩)
    · exact ⟨1,one_smul _ _⟩
    have hy : ‖y.val‖ = 1 := by simpa [e] using h
    exact ⟨-1,by unfold capVector; rw [← (splitFrame n).map_smul,h,e,hy]; simp⟩
abbrev AntipodesOnlyAtRim := @cap_fiber

theorem exercise_7_3_123_cell (m : ℕ) :
    ∃ e : Chapter02.definition_2_4_17 (rimLines m) ≃ₜ RealProjective (m+1),
      ∀ x, e (pushRight (rimLines m) (rimIn (m+1)) x) = capLine (m+1) x := by
  let n := m+1
  let f := rimLines m
  let g := rimIn n
  let E : C(RealProjective m,RealProjective n) := by
    let v (l : RealProjective m) := splitFrame n (l.rep,0)
    have nz (l) : v l ≠ 0 := fun h => l.rep_nonzero
      (congrArg Prod.fst ((splitFrame n).injective (h.trans (map_zero (splitFrame n)).symm)))
    let F (l : RealProjective m) := mk ℝ (v l) (nz l)
    let includeVector (z : {z : Rn n // z ≠ 0}) : {w : Rn (n+1) // w ≠ 0} :=
      ⟨splitFrame n (z.val,0), fun h => z.property
        (congrArg Prod.fst ((splitFrame n).injective (h.trans (map_zero (splitFrame n)).symm)))⟩
    have eq (z : {z : Rn n // z ≠ 0}) : F (mk' ℝ z) = mk' ℝ (includeVector z) := by
      obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp (mk_rep (mk' ℝ z))
      exact (mk_eq_mk_iff' ℝ (v (mk' ℝ z)) (splitFrame n (z.val,0))
        (nz _) (includeVector z).property).mpr ⟨c,by
        rw [← (splitFrame n).map_smul]
        exact congrArg (splitFrame n) (Prod.ext hc (smul_zero c))⟩
    refine ⟨F,(lineProjection ℝ (Rn n)).continuous_iff.mpr ?_⟩
    change Continuous (fun z : {z : Rn n // z ≠ 0} => F (mk' ℝ z))
    rw [funext eq]
    have continuousInclude : Continuous includeVector := by
      apply Continuous.subtype_mk
      exact (splitFrame n).continuous.comp (continuous_subtype_val.prodMk continuous_const)
    exact (lineProjection ℝ (Rn (n+1))).continuous.comp continuousInclude
  have seam : E ∘ f = capLine n ∘ g := by
    funext z
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).mp (mk_rep (f z))
    refine (mk_eq_mk_iff' ℝ (splitFrame n ((f z).rep,0)) (capVector (g z))
      (fun h => (f z).rep_nonzero (congrArg Prod.fst
        ((splitFrame n).injective (h.trans (map_zero (splitFrame n)).symm)))) (cap_ne _)).mpr ⟨c,?_⟩
    change c • splitFrame n (z.val,1-‖z.val‖) = splitFrame n ((f z).rep,0)
    rw [← (splitFrame n).map_smul,rim_norm.mp z.property,sub_self]
    exact congrArg _ (Prod.ext hc (smul_zero _))
  let H := pushDesc f g E (capLine n) seam
  have s : Function.Surjective (pushRight f g) := by
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with l|x
      · obtain ⟨u,rfl⟩ := rimLinesOnto m l
        exact ⟨g u,(pushCommutes f g u).symm⟩
      exact ⟨x,rfl⟩
  have inj : Function.Injective H := by
    intro a b
    obtain ⟨x,rfl⟩ := s a
    obtain ⟨y,rfl⟩ := s b
    intro h
    rcases (cap_fiber x y).mp h with rfl|⟨hx,e⟩
    · rfl
    let u : Rim n := ⟨x.val,rim_norm.mpr hx⟩
    let v : Rim n := ⟨y.val,rim_norm.mpr (by simpa [e] using hx)⟩
    have eq : f u = f v := (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨-1,(neg_one_smul ℝ _).trans e.symm⟩
    exact (pushCommutes f g u).symm.trans ((congrArg (pushLeft f g) eq).trans (pushCommutes f g v))
  have onto : Function.Surjective H := by
    intro l
    obtain ⟨x,h⟩ := capLine_surjective n l
    exact ⟨pushRight f g x,h⟩
  letI := Chapter03.exercise_3_2_62_real n
  letI : CompactSpace ↥(UnitSphere m) := isCompact_iff_compactSpace.mp (by
    rw [show UnitSphere m = Rim (m+1) from Set.ext fun _ => rim_norm.symm]
    exact isCompact_sphere _ _)
  letI : CompactSpace (RealProjective m) :=
    (example_2_4_12 m).2.surjective.compactSpace (example_2_4_12 m).2.continuous
  exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨H.continuous,inj,onto⟩).homeomorph H,fun _ => rfl⟩
abbrev ProjectiveCellAttachment := exercise_7_3_123_cell

theorem figure_7_14 :
    IsQuotientMap (capLine 2) ∧ ∀ x y : Disk 2,
      capLine 2 x = capLine 2 y ↔ x = y ∨ (‖x.val‖ = 1 ∧ x.val = -y.val) := by
  letI := Chapter03.exercise_3_2_62_real 2
  exact ⟨(capLine 2).continuous.isClosedMap.isQuotientMap (capLine 2).continuous
    (capLine_surjective _),cap_fiber⟩
abbrev ProjectiveDiskQuotient := figure_7_14

namespace Hemisphere
open NormedSpace

def height (v : Rn 3) := ((splitFrame 2).symm v).2
abbrev Upper := {z : ↥(UnitSphere 2) // 0 ≤ height z.val}

lemma coordinates (x : Disk 2) :
    (splitFrame 2).symm (NormedSpace.normalize (capVector x)) =
      ‖capVector x‖⁻¹ • (x.val,1 - ‖x.val‖) := by
  rw [NormedSpace.normalize,(splitFrame 2).symm.map_smul,capVector,ContinuousLinearEquiv.symm_apply_apply]

def place (x : Disk 2) : Upper :=
  ⟨⟨NormedSpace.normalize (capVector x),norm_normalize (cap_ne x)⟩,by
    change 0 ≤ ((splitFrame 2).symm (NormedSpace.normalize (capVector x))).2
    rw [coordinates]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sub_nonneg.mpr (disk_norm.mp x.property))⟩

def radial (v : Rn 3) := ‖((splitFrame 2).symm v).1‖ + height v

lemma radial_pos (z : Upper) : 0 < radial z.val.val := by
  let w := (splitFrame 2).symm z.val.val
  have h : 0 ≤ w.2 := z.property
  by_contra! hn
  change ‖w.1‖ + w.2 ≤ 0 at hn
  have e : w = 0 := Prod.ext (norm_eq_zero.mp (by linarith [norm_nonneg w.1]))
    (by change w.2 = 0; linarith [norm_nonneg w.1])
  have k : z.val.val = 0 := (splitFrame 2).symm.injective (e.trans (map_zero (splitFrame 2).symm).symm)
  simpa [k] using (show ‖z.val.val‖ = 1 from z.val.property)

def flatten (z : Upper) : Disk 2 :=
  ⟨(radial z.val.val)⁻¹ • ((splitFrame 2).symm z.val.val).1,disk_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (radial_pos z)),
      inv_mul_le_iff₀ (radial_pos z),mul_one]
    exact le_add_of_nonneg_right z.property)⟩

lemma retract (x : Disk 2) : flatten (place x) = x := by
  have pos : 0 < ‖capVector x‖ := norm_pos_iff.mpr (cap_ne x)
  have e : radial (NormedSpace.normalize (capVector x)) = ‖capVector x‖⁻¹ := by
    unfold radial height
    rw [coordinates]
    change ‖‖capVector x‖⁻¹ • x.val‖ + ‖capVector x‖⁻¹ * (1 - ‖x.val‖) = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
    ring
  apply Subtype.ext
  change (radial (NormedSpace.normalize (capVector x)))⁻¹ •
    ((splitFrame 2).symm (NormedSpace.normalize (capVector x))).1 = x.val
  rw [e,coordinates,inv_inv]
  exact smul_inv_smul₀ pos.ne' _

lemma section_eq (z : Upper) : place (flatten z) = z := by
  let w := (splitFrame 2).symm z.val.val
  let t := radial z.val.val
  have p : 0 < t := radial_pos z
  have k : 1 - ‖t⁻¹ • w.1‖ = t⁻¹ * w.2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),sub_eq_iff_eq_add,
      ← mul_add,add_comm w.2]
    exact (inv_mul_cancel₀ p.ne').symm
  have h : capVector (flatten z) = t⁻¹ • z.val.val := by
    apply (splitFrame 2).symm.injective
    rw [capVector,ContinuousLinearEquiv.symm_apply_apply,(splitFrame 2).symm.map_smul]
    exact Prod.ext rfl k
  refine Subtype.ext (Subtype.ext ?_)
  change NormedSpace.normalize (capVector (flatten z)) = z.val.val
  rw [h,normalize_smul_of_pos (inv_pos.mpr p)]
  exact normalize_eq_self_of_norm_eq_one z.val.property
end Hemisphere

open Hemisphere NormedSpace in
theorem p157_l28 : ∃ h : ↥(Disk 2) ≃ₜ Upper, ∀ x,
    (height (h x).val.val = 0 ↔ x.val ∈ Rim 2) ∧
    sphereLine 2 (h x).val = capLine 2 x := by
  have c : Continuous place := by
    have cv : Continuous (capVector (n := 2)) := by unfold capVector; fun_prop
    exact (((cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (cap_ne x))).smul cv).subtype_mk _).subtype_mk _
  let e := (isHomeomorph_iff_continuous_bijective.mpr
    ⟨c,Function.LeftInverse.injective retract,Function.RightInverse.surjective section_eq⟩).homeomorph place
  refine ⟨e,fun x => ⟨?_,(mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖capVector x‖⁻¹,rfl⟩⟩⟩
  change ((splitFrame 2).symm (NormedSpace.normalize (capVector x))).2 = 0 ↔ _
  rw [coordinates,rim_norm]
  change ‖capVector x‖⁻¹ * (1 - ‖x.val‖) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr (cap_ne x))),
    sub_eq_zero,eq_comm]
abbrev DiskOnClosedHemisphere := p157_l28

end Laures.ABasicCourseInTopology.Chapter07
