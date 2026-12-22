import Laures.ABasicCourseInTopology.Chapter02.Cells
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Set Metric Topology NormedSpace
open scoped Classical

variable {n : ℕ}

private def extend (h : ↥(Rim n) ≃ₜ ↥(Rim n)) (x : Rn n) : Rn n :=
  if hx : x = 0 then 0 else ‖x‖ • (h ⟨normalize x,rim_norm.mpr (norm_normalize hx)⟩).val

private lemma extendNorm (h : ↥(Rim n) ≃ₜ ↥(Rim n)) (x : Rn n) :
    ‖extend h x‖ = ‖x‖ := by
  unfold extend
  split
  · subst x; rfl
  · rw [norm_smul_of_nonneg (norm_nonneg _),rim_norm.mp (h _).property,mul_one]

private lemma extendContinuous (h : ↥(Rim n) ≃ₜ ↥(Rim n)) : Continuous (extend h) := by
  have hc : ContinuousOn (extend h) ({0}ᶜ : Set (Rn n)) := by
    rw [continuousOn_iff_continuous_restrict]
    let W := ({0}ᶜ : Set (Rn n))
    let N : W → Rim n := fun x => ⟨normalize x.val,rim_norm.mpr (norm_normalize x.property)⟩
    have hN : Continuous N :=
      ((continuous_subtype_val.norm.inv₀ (fun x : W => norm_ne_zero_iff.mpr x.property)).smul
        continuous_subtype_val).subtype_mk _
    have he : W.restrict (extend h) = fun x => ‖x.val‖ • (h (N x)).val := by
      funext x
      exact dif_neg (show x.val ≠ 0 from x.property)
    rw [he]
    exact continuous_subtype_val.norm.smul (h.continuous.comp hN).subtype_val
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,fun y hy => ?_⟩
    rw [show extend h 0 = 0 by simp [extend],dist_zero_right,extendNorm]
    exact (dist_zero_right y) ▸ hy
  · exact hc.continuousAt (isOpen_compl_singleton.mem_nhds hx)

private lemma extendBack (h : ↥(Rim n) ≃ₜ ↥(Rim n)) (x : Rn n) :
    extend h.symm (extend h x) = x := by
  by_cases hx : x = 0
  · simp [hx,extend]
  let z : Rim n := ⟨normalize x,rim_norm.mpr (norm_normalize hx)⟩
  have hn : extend h x ≠ 0 := norm_ne_zero_iff.mp ((extendNorm h x).trans_ne (norm_ne_zero_iff.mpr hx))
  have he : extend h x = ‖x‖ • (h z).val := dif_neg hx
  have hu : normalize (extend h x) = (h z).val := by
    rw [he,normalize_smul_of_pos (norm_pos_iff.mpr hx),
      normalize_eq_self_of_norm_eq_one (rim_norm.mp (h z).property)]
  rw [extend,dif_neg hn,extendNorm]
  rw [show (⟨normalize (extend h x),_⟩ : Rim n) = h z from Subtype.ext hu,h.symm_apply_apply]
  exact norm_smul_normalize x

def extendToDisk (h : ↥(Rim n) ≃ₜ ↥(Rim n)) : ↥(Disk n) ≃ₜ ↥(Disk n) where
  toFun x := ⟨extend h x.val,disk_norm.mpr ((extendNorm _ _).trans_le (disk_norm.mp x.property))⟩
  invFun x := ⟨extend h.symm x.val,disk_norm.mpr ((extendNorm _ _).trans_le (disk_norm.mp x.property))⟩
  left_inv x := Subtype.ext (extendBack h x.val)
  right_inv x := Subtype.ext (extendBack h.symm x.val)
  continuous_toFun := ((extendContinuous h).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((extendContinuous h.symm).comp continuous_subtype_val).subtype_mk _

private theorem extendRim (h : ↥(Rim n) ≃ₜ ↥(Rim n)) (z : Rim n) :
    extendToDisk h (rimIn n z) = rimIn n (h z) := by
  apply Subtype.ext
  change extend h z.val = (h z).val
  have hz := rim_norm.mp z.property
  have hn : z.val ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  rw [extend,dif_neg hn,hz,one_smul]
  exact congrArg (fun a => (h a).val) (Subtype.ext (normalize_eq_self_of_norm_eq_one hz))

private def assemble (a : ℝ) (x : Rn n) : Rn (n+1) :=
  WithLp.toLp 2 (Fin.cons a (fun i => x i))

private lemma assembleNorm (a : ℝ) (x : Rn n) :
    ‖assemble a x‖^2 = a^2 + ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp [assemble]

private lemma assembleInj {a b : ℝ} {x y : Rn n} (h : assemble a x = assemble b y) :
    a = b ∧ x = y := by
  constructor
  · simpa [assemble] using congrArg (fun v : Rn (n+1) => v 0) h
  · ext i
    simpa [assemble] using congrArg (fun v : Rn (n+1) => v i.succ) h

private def height (x : Disk n) := Real.sqrt (1 - ‖x.val‖^2)
private lemma heightSq (x : Disk n) : height x ^ 2 = 1 - ‖x.val‖^2 := by
  exact Real.sq_sqrt (by nlinarith [disk_norm.mp x.property,norm_nonneg x.val])

private def cap (s : ℝ) (hs : s ^ 2 = 1) : C(↥(Disk n),↥(UnitSphere n)) where
  toFun x := ⟨assemble (s * height x) x.val, by
    change ‖assemble (s * height x) x.val‖ = 1
    have he := assembleNorm (s * height x) x.val
    rw [mul_pow,hs,heightSq] at he
    nlinarith [norm_nonneg (assemble (s * height x) x.val)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun x : Disk n => s * height x) := by unfold height; fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
      (hc.finCons (A := fun _ : Fin (n+1) => ℝ)
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val))

private abbrev upper (n : ℕ) := cap (n := n) 1 (by norm_num)
private abbrev lower (n : ℕ) := cap (n := n) (-1) (by norm_num)

private lemma equator (x y : Disk n) : upper n x = lower n y ↔ x = y ∧ x.val ∈ Rim n := by
  constructor
  · intro h
    obtain ⟨he,hxy⟩ := assembleInj (congrArg Subtype.val h)
    have e : x = y := Subtype.ext hxy
    subst y
    have h0 : height x = 0 := by linarith
    have hsq := heightSq x
    rw [h0] at hsq
    exact ⟨rfl,rim_norm.mpr (by nlinarith [norm_nonneg x.val])⟩
  · rintro ⟨rfl,hx⟩
    apply Subtype.ext
    change assemble (1 * height x) x.val = assemble (-1 * height x) x.val
    simp [height,rim_norm.mp hx]

private lemma coverCaps (z : UnitSphere n) : ∃ x : Disk n, upper n x = z ∨ lower n x = z := by
  let v : Rn n := WithLp.toLp 2 (fun i : Fin n => z.val i.succ)
  let a := z.val 0
  have he : assemble a v = z.val := by
    ext i
    cases i using Fin.cases <;> simp [assemble,v,a]
  have hz := assembleNorm a v
  rw [he,show ‖z.val‖ = 1 from z.property] at hz
  let x : Disk n := ⟨v,disk_norm.mpr (by nlinarith [sq_nonneg a])⟩
  have hx : height x = |a| := by
    change Real.sqrt (1 - ‖v‖^2) = _
    rw [show 1 - ‖v‖^2 = a^2 by linarith,Real.sqrt_sq_eq_abs]
  refine ⟨x,?_⟩
  rcases le_total 0 a with ha|ha
  · left; apply Subtype.ext
    change assemble (1 * height x) v = _
    rwa [hx,abs_of_nonneg ha,one_mul]
  · right; apply Subtype.ext
    change assemble (-1 * height x) v = _
    rwa [hx,abs_of_nonpos ha,neg_one_mul,neg_neg]

theorem exercise_2_4_45 (h : ↥(Rim n) ≃ₜ ↥(Rim n)) :
    Nonempty (Pushout (rimIn n) (rimIn n ∘ h) ≃ₜ ↥(UnitSphere n)) := by
  let f := rimIn n
  let g := rimIn n ∘ h
  let e := extendToDisk h
  let b : C(↥(Disk n),↥(UnitSphere n)) := ⟨lower n ∘ e.symm,(lower n).continuous.comp e.symm.continuous⟩
  have eg (z : Rim n) : e (f z) = g z := extendRim h z
  have hc : upper n ∘ f = b ∘ g := by
    funext z
    change upper n (f z) = lower n (e.symm (g z))
    rw [← eg,e.symm_apply_apply]
    exact (equator _ _).mpr ⟨rfl,z.property⟩
  let F := pushDesc f g (upper n) b hc
  have cross (x y : Disk n) (eq : upper n x = b y) : pushLeft f g x = pushRight f g y := by
    obtain ⟨ex,hx⟩ := (equator x (e.symm y)).mp eq
    let z : Rim n := ⟨x.val,hx⟩
    have hy : g z = y := (eg z).symm.trans (e.symm_apply_eq.mp ex.symm).symm
    rw [← hy]
    exact pushCommutes f g z
  have hi : Function.Injective F := by
    intro u v
    induction u using Quot.ind with
    | _ u =>
      induction v using Quot.ind with
      | _ v =>
        cases u with
        | inl x =>
          cases v with
          | inl y =>
            intro eq
            have he : x = y := Subtype.ext (assembleInj (congrArg Subtype.val eq)).2
            rw [he]
          | inr y => exact cross x y
        | inr x =>
          cases v with
          | inl y => exact fun eq => (cross y x eq.symm).symm
          | inr y =>
            intro eq
            have he : e.symm x = e.symm y := Subtype.ext (assembleInj (congrArg Subtype.val eq)).2
            rw [e.symm.injective he]
  have hs : Function.Surjective F := by
    intro z
    obtain ⟨x,hx|hx⟩ := coverCaps z
    · exact ⟨pushLeft f g x,hx⟩
    · refine ⟨pushRight f g (e x),?_⟩
      change lower n (e.symm (e x)) = z
      rwa [e.symm_apply_apply]
  exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨F.continuous,hi,hs⟩).homeomorph F⟩
abbrev GluingDisksWithATwist := @exercise_2_4_45

theorem p045_l18 (n : ℕ) : Nonempty (Pushout (rimIn n) (rimIn n) ≃ₜ ↥(UnitSphere n)) :=
  exercise_2_4_45 (Homeomorph.refl _)
abbrev DoubleDiskSphere := p045_l18

end Laures.ABasicCourseInTopology.Chapter02
