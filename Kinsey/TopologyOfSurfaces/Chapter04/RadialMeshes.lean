import Kinsey.TopologyOfSurfaces.Chapter04.MeshSpace
import Kinsey.TopologyOfSurfaces.Chapter02.Radial
import Mathlib.Tactic.FinCases

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter02 Metric Function
noncomputable section

variable {m n : ℕ} {L : Mesh m n}

private def InFan (L : Mesh m n) (w : Fin n → ℝ) := (∀ v, 0 ≤ w v) ∧ OnMesh L w

private lemma scaleFan {w : Fin n → ℝ} (h : InFan L w) {a : ℝ} (ha : 0 ≤ a) :
    InFan L (a • w) := by
  obtain ⟨i,off⟩ := h.2
  exact ⟨fun v => mul_nonneg ha (h.1 v),i,fun v hv => by simp [off v hv]⟩

private lemma mass (a : ℝ) (w : Fin n → ℝ) :
    ∑ v, (a • w) v = a * ∑ v, w v := by simp [Finset.mul_sum]

-- A ray has exactly one nonnegative expansion in the vertex directions
-- with support in a listed face. The sum-one slice is the glued surface.
private theorem radialMesh (project : (Fin n → ℝ) → Point 3) (cont : Continuous project)
    (scale : ∀ (a : ℝ) w, project (a • w) = a • project w)
    (unique : ∀ w z, InFan L w → InFan L z → project w = project z → w = z)
    (full : ∀ x, ∃ w, InFan L w ∧ project w = x) :
    Nonempty (MeshSpace L ≃ₜ UnitTwoSphere) := by
  letI := meshSpace_compact L
  have fan (p : MeshSpace L) : InFan L p.val := ⟨p.property.1,p.property.2.1⟩
  have nz (p : MeshSpace L) : project p.val ≠ 0 := by
    intro h
    have eq := unique _ _ (fan p) (scaleFan (fan p) (le_refl (0 : ℝ)))
      (by rw [scale,zero_smul,h])
    have total := p.property.2.2
    rw [eq,mass,zero_mul] at total
    exact zero_ne_one total
  let f (p : MeshSpace L) : UnitTwoSphere :=
    ⟨‖project p.val‖⁻¹ • project p.val,mem_sphere_zero_iff_norm.mpr
      (p031_l14 _ (nz p)).2⟩
  have hc : Continuous (fun p : MeshSpace L => project p.val) := cont.comp continuous_subtype_val
  have hf : Continuous f :=
    ((hc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (nz p)).smul hc).subtype_mk _
  have bij : Bijective f := by
    constructor
    · intro p q same
      have eq := unique _ _ (scaleFan (fan p) (inv_nonneg.mpr (norm_nonneg (project p.val))))
        (scaleFan (fan q) (inv_nonneg.mpr (norm_nonneg (project q.val))))
        (by rw [scale,scale]; exact congrArg Subtype.val same)
      have equalMass : ∑ v, (‖project p.val‖⁻¹ • p.val) v =
          ∑ v, (‖project q.val‖⁻¹ • q.val) v :=
        congrArg (fun w : Fin n → ℝ => ∑ v, w v) eq
      rw [mass,mass,p.property.2.2,q.property.2.2,mul_one,mul_one] at equalMass
      rw [← equalMass] at eq
      apply Subtype.ext
      simpa only [smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz p))] using
        congrArg (fun w : Fin n → ℝ => ‖project p.val‖ • w) eq
    · intro x
      obtain ⟨w,hw,he⟩ := full x.val
      have unit := mem_sphere_zero_iff_norm.mp x.property
      have positive : 0 < ∑ v, w v := by
        apply (Finset.sum_pos_iff_of_nonneg (fun v _ => hw.1 v)).mpr
        by_contra! h
        have zero : w = 0 := funext fun v => le_antisymm (h v (Finset.mem_univ v)) (hw.1 v)
        have imageZero : project 0 = 0 := by simpa using scale 0 w
        rw [← he,zero,imageZero,norm_zero] at unit
        exact zero_ne_one unit
      let a := (∑ v, w v)⁻¹
      have ha : 0 < a := inv_pos.mpr positive
      have scaled := scaleFan hw ha.le
      let p : MeshSpace L := ⟨a • w,scaled.1,scaled.2,(mass a w).trans (inv_mul_cancel₀ positive.ne')⟩
      refine ⟨p,Subtype.ext ?_⟩
      change ‖project (a • w)‖⁻¹ • project (a • w) = x.val
      rw [scale,he,norm_smul,Real.norm_of_nonneg ha.le,unit,mul_one,inv_smul_smul₀ ha.ne']
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) hf⟩

def tetraFaces : Mesh 4 4 := ![{0,1,2},{0,1,3},{0,2,3},{1,2,3}]

private lemma tetraSupport (w : Fin 4 → ℝ) :
    OnMesh tetraFaces w ↔ w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0 ∨ w 3 = 0 := by
  constructor
  · rintro ⟨i,h⟩
    fin_cases i
    · exact .inr (.inr (.inr (h 3 (by decide))))
    · exact .inr (.inr (.inl (h 2 (by decide))))
    · exact .inr (.inl (h 1 (by decide)))
    · exact .inl (h 0 (by decide))
  · rintro (h|h|h|h)
    · exact ⟨3,by intro v hv; fin_cases v <;> first | exact h | exact (hv (by decide)).elim⟩
    · exact ⟨2,by intro v hv; fin_cases v <;> first | exact h | exact (hv (by decide)).elim⟩
    · exact ⟨1,by intro v hv; fin_cases v <;> first | exact h | exact (hv (by decide)).elim⟩
    · exact ⟨0,by intro v hv; fin_cases v <;> first | exact h | exact (hv (by decide)).elim⟩

private def tetraVector (w : Fin 4 → ℝ) : Point 3 :=
  WithLp.toLp 2 ![w 0 - w 3,w 1 - w 3,w 2 - w 3]

theorem tetraSphere : Nonempty (MeshSpace tetraFaces ≃ₜ UnitTwoSphere) := by
  apply radialMesh tetraVector
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  · intro a w
    ext i
    fin_cases i <;> simp [tetraVector,mul_sub]
  · intro w z hw hz same
    have h (i : Fin 3) := congrArg (fun x : Point 3 => x i) same
    have a : w 0 - w 3 = z 0 - z 3 := h 0
    have b : w 1 - w 3 = z 1 - z 3 := h 1
    have c : w 2 - w 3 = z 2 - z 3 := h 2
    have le (u v : Fin 4 → ℝ) (hu : InFan tetraFaces u) (hv : InFan tetraFaces v)
        (d : u 0 - u 3 = v 0 - v 3) (e : u 1 - u 3 = v 1 - v 3)
        (f : u 2 - u 3 = v 2 - v 3) : u 3 ≤ v 3 := by
      rcases (tetraSupport u).mp hu.2 with t|t|t|t <;>
        linarith only [d,e,f,t,hv.1 0,hv.1 1,hv.1 2,hv.1 3]
    have d := le_antisymm (le w z hw hz a b c) (le z w hz hw a.symm b.symm c.symm)
    funext i
    fin_cases i <;> linarith! only [a,b,c,d]
  · intro x
    let r := min (x 0) (min (x 1) (min (x 2) 0))
    have bounds : r ≤ x 0 ∧ r ≤ x 1 ∧ r ≤ x 2 ∧ r ≤ 0 := by
      simpa only [le_min_iff] using (show r ≤ min (x 0) (min (x 1) (min (x 2) 0)) from le_rfl)
    refine ⟨![x 0 - r,x 1 - r,x 2 - r,-r],⟨?_,(tetraSupport _).mpr ?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr bounds.1
      · exact sub_nonneg.mpr bounds.2.1
      · exact sub_nonneg.mpr bounds.2.2.1
      · exact neg_nonneg.mpr bounds.2.2.2
    · have hit : x 0 ≤ r ∨ x 1 ≤ r ∨ x 2 ≤ r ∨ 0 ≤ r := by
        simpa only [min_le_iff] using (show min (x 0) (min (x 1) (min (x 2) 0)) ≤ r from le_rfl)
      rcases hit with h|h|h|h
      · exact .inl (sub_eq_zero.mpr (le_antisymm h bounds.1))
      · exact .inr (.inl (sub_eq_zero.mpr (le_antisymm h bounds.2.1)))
      · exact .inr (.inr (.inl (sub_eq_zero.mpr (le_antisymm h bounds.2.2.1))))
      · exact .inr (.inr (.inr (neg_eq_zero.mpr (le_antisymm bounds.2.2.2 h))))
    · ext i
      fin_cases i <;> simp [tetraVector]

private lemma bipyramidSupport (w : Fin 5 → ℝ) :
    OnMesh mesh₁ w ↔ (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0) ∧ (w 3 = 0 ∨ w 4 = 0) := by
  constructor
  · rintro ⟨i,h⟩
    fin_cases i
    · exact ⟨.inr (.inr (h 2 (by decide))),.inr (h 4 (by decide))⟩
    · exact ⟨.inl (h 0 (by decide)),.inr (h 4 (by decide))⟩
    · exact ⟨.inr (.inl (h 1 (by decide))),.inr (h 4 (by decide))⟩
    · exact ⟨.inr (.inr (h 2 (by decide))),.inl (h 3 (by decide))⟩
    · exact ⟨.inl (h 0 (by decide)),.inl (h 3 (by decide))⟩
    · exact ⟨.inr (.inl (h 1 (by decide))),.inl (h 3 (by decide))⟩
  · rintro ⟨a|a|a,b|b⟩
    · exact ⟨4,by intro v hv; fin_cases v <;> first | exact a | exact b | exact (hv (by decide)).elim⟩
    · exact ⟨1,by intro v hv; fin_cases v <;> first | exact a | exact b | exact (hv (by decide)).elim⟩
    · exact ⟨5,by intro v hv; fin_cases v <;> first | exact a | exact b | exact (hv (by decide)).elim⟩
    · exact ⟨2,by intro v hv; fin_cases v <;> first | exact a | exact b | exact (hv (by decide)).elim⟩
    · exact ⟨3,by intro v hv; fin_cases v <;> first | exact a | exact b | exact (hv (by decide)).elim⟩
    · exact ⟨0,by intro v hv; fin_cases v <;> first | exact a | exact b | exact (hv (by decide)).elim⟩

private def bipyramidVector (w : Fin 5 → ℝ) : Point 3 :=
  WithLp.toLp 2 ![w 0 - w 2,w 1 - w 2,w 3 - w 4]

theorem exercise_4_13_1 : Nonempty (MeshSpace mesh₁ ≃ₜ UnitTwoSphere) := by
  apply radialMesh bipyramidVector
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  · intro a w
    ext i
    fin_cases i <;> simp [bipyramidVector,mul_sub]
  · intro w z hw hz same
    have h (i : Fin 3) := congrArg (fun x : Point 3 => x i) same
    have a : w 0 - w 2 = z 0 - z 2 := h 0
    have b : w 1 - w 2 = z 1 - z 2 := h 1
    have c : w 3 - w 4 = z 3 - z 4 := h 2
    obtain ⟨u,v⟩ := (bipyramidSupport w).mp hw.2
    obtain ⟨s,t⟩ := (bipyramidSupport z).mp hz.2
    have base : w 2 = z 2 := by
      apply le_antisymm
      · rcases u with e|e|e <;> linarith only [e,a,b,hz.1 0,hz.1 1,hz.1 2]
      · rcases s with e|e|e <;> linarith only [e,a,b,hw.1 0,hw.1 1,hw.1 2]
    have pole : w 4 = z 4 := by
      rcases v with d|d <;> rcases t with e|e <;>
        linarith only [d,e,c,hw.1 3,hw.1 4,hz.1 3,hz.1 4]
    funext i
    fin_cases i <;> linarith! only [a,b,c,base,pole]
  · intro x
    let r := min (x 0) (min (x 1) 0)
    have bounds : r ≤ x 0 ∧ r ≤ x 1 ∧ r ≤ 0 := by
      simpa only [le_min_iff] using (show r ≤ min (x 0) (min (x 1) 0) from le_rfl)
    refine ⟨![x 0 - r,x 1 - r,-r,max (x 2) 0,max (-x 2) 0],
      ⟨?_,(bipyramidSupport _).mpr ⟨?_,?_⟩⟩,?_⟩
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr bounds.1
      · exact sub_nonneg.mpr bounds.2.1
      · exact neg_nonneg.mpr bounds.2.2
      · exact le_max_right _ _
      · exact le_max_right _ _
    · have hit : x 0 ≤ r ∨ x 1 ≤ r ∨ 0 ≤ r := by
        simpa only [min_le_iff] using (show min (x 0) (min (x 1) 0) ≤ r from le_rfl)
      rcases hit with h|h|h
      · exact .inl (sub_eq_zero.mpr (le_antisymm h bounds.1))
      · exact .inr (.inl (sub_eq_zero.mpr (le_antisymm h bounds.2.1)))
      · exact .inr (.inr (neg_eq_zero.mpr (le_antisymm bounds.2.2 h)))
    · rcases le_total (x 2) 0 with h|h
      · exact .inl (max_eq_right h)
      · exact .inr (max_eq_right (neg_nonpos.mpr h))
    · ext i
      fin_cases i
      · simp [bipyramidVector]
      · simp [bipyramidVector]
      · change max (x 2) 0 - max (-x 2) 0 = x 2
        rcases le_total (x 2) 0 with h|h
        · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
abbrev TriangularBipyramidIsSphere := exercise_4_13_1

end
end Kinsey.TopologyOfSurfaces.Chapter04
