import Lebl.BasicAnalysis1.Chapter07.Distances
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric Real InnerProductGeometry NormedSpace
open scoped Topology RealInnerProductSpace

private theorem unitNorm (x : Shell 1) : ‖x.val‖ = 1 := by
  simpa [mem_sphere] using x.property

private theorem unitCos (x y : Shell 1) : cos (angle x.val y.val) = ⟪x.val,y.val⟫ := by
  rw [cos_angle,unitNorm,unitNorm,one_mul,div_one]

private theorem chordSq (x y : Shell 1) {a : ℝ} (h : cos a = ⟪x.val,y.val⟫) :
    dist x.val y.val ^ 2 = 4 * sin (a/2) ^ 2 := by
  rw [dist_eq_norm,norm_sub_sq_real,unitNorm,unitNorm,← h,sin_sq_eq_half_sub,
    show 2*(a/2) = a by ring]
  ring

private theorem perpendicular (x : E 3) : ∃ v : E 3, ‖v‖ = 1 ∧ ⟪x,v⟫ = 0 := by
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  by_cases h : x 0 = 0
  · exact ⟨e 0,by simp [e],by simp [e,EuclideanSpace.inner_single_right,h]⟩
  let u := x 0 • e 1 - x 1 • e 0
  have k : u ≠ 0 := by
    intro z
    have m := congrArg (fun w : E 3 => w 1) z
    simp [u,e,PiLp.single_apply] at m
    exact h m
  refine ⟨normalize u,norm_normalize_eq_one_iff.mpr k,?_⟩
  rw [NormedSpace.normalize,real_inner_smul_right]
  simp [u,e,inner_sub_right,real_inner_smul_right,EuclideanSpace.inner_single_right,mul_comm]

private theorem arcFrame (x y : Shell 1) :
    ∃ v : E 3, ‖v‖ = 1 ∧ ⟪x.val,v⟫ = 0 ∧
      cos (angle x.val y.val) • x.val + sin (angle x.val y.val) • v = y.val := by
  let a := angle x.val y.val
  let w := y.val - cos a • x.val
  have e : ⟪x.val,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      unitNorm,show cos a = _ from unitCos x y]
    ring
  have n : ‖w‖ = sin a := by
    have s := sin_angle_nonneg x.val y.val
    have j : ‖w‖ ^ 2 = sin a ^ 2 := by
      unfold w
      rw [norm_sub_sq_real,unitNorm,norm_smul,unitNorm,Real.norm_eq_abs,mul_one,sq_abs,
        real_inner_smul_right,real_inner_comm x.val y.val,← unitCos x y]
      change (1:ℝ)^2 - 2 * (cos a * cos a) + cos a ^ 2 = sin a ^ 2
      nlinarith [sin_sq_add_cos_sq a]
    exact (sq_eq_sq₀ (norm_nonneg _) s).mp j
  have b : ∃ v : E 3, ‖v‖ = 1 ∧ ⟪x.val,v⟫ = 0 ∧ sin a • v = w := by
    by_cases k : w = 0
    · obtain ⟨v,h,i⟩ := perpendicular x.val
      exact ⟨v,h,i,by rw [← n,k,norm_zero,zero_smul]⟩
    · exact ⟨normalize w,norm_normalize_eq_one_iff.mpr k,by
        rw [NormedSpace.normalize,real_inner_smul_right,e,mul_zero],by rw [← n,norm_smul_normalize]⟩
  obtain ⟨v,h,i,j⟩ := b
  exact ⟨v,h,i,by change cos a • x.val + sin a • v = _; rw [j]; unfold w; abel⟩

-- Finite ordered samples, charged their ambient Euclidean chord lengths.
inductive ChordSum (g : ℝ → Shell 1) : ℝ → ℝ → Prop
  | point {t} (ht : t ∈ Icc (0:ℝ) 1) : ChordSum g t 0
  | append {s t l} (prev : ChordSum g s l) (st : s ≤ t) (ht : t ∈ Icc (0:ℝ) 1) :
      ChordSum g t (l + dist (g s).val (g t).val)

def routeBounds (x y : Shell 1) : Set ℝ :=
  {L | ∃ g : ℝ → Shell 1, ContinuousOn g (Icc 0 1) ∧ g 0 = x ∧ g 1 = y ∧
    ∀ t l, ChordSum g t l → l ≤ L}

private theorem arcUpper (x y : Shell 1) : angle x.val y.val ∈ routeBounds x y := by
  let a := angle x.val y.val
  have p : 0 ≤ a := angle_nonneg ..
  obtain ⟨v,h,i,j⟩ := arcFrame x y
  let z := fun t : ℝ => cos (a*t) • x.val + sin (a*t) • v
  have dot (s t : ℝ) : cos (a*s-a*t) = ⟪z s,z t⟫ := by
    have k : ⟪v,x.val⟫ = 0 := (real_inner_comm x.val v).trans i
    simp only [z,cos_sub,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,i,k,real_inner_self_eq_norm_sq,unitNorm,h]
    ring
  have n (t) : z t ∈ sphere (0 : E 3) 1 := by
    have u := dot t t
    rw [sub_self,cos_zero,real_inner_self_eq_norm_sq] at u
    rw [mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg (z t)]
  let g : ℝ → Shell 1 := fun t => ⟨z t,n t⟩
  refine ⟨g,((show Continuous z by unfold z; fun_prop).subtype_mk n).continuousOn,
    Subtype.ext (by simp [g,z]),Subtype.ext (by simpa [g,z,a] using j),fun t l w => ?_⟩
  have bound {t l} (w : ChordSum g t l) : l ≤ a*t ∧ t ≤ 1 := by
    induction w with
    | point ht => exact ⟨mul_nonneg p ht.1,ht.2⟩
    | @append s t l _ st ht ih =>
      have d : dist (g s).val (g t).val ≤ a*(t-s) := by
        have b := chordSq (g s) (g t) (a := a*s-a*t) (dot s t)
        apply (sq_le_sq₀ dist_nonneg (mul_nonneg p (sub_nonneg.mpr st))).mp
        rw [b]
        nlinarith [Real.sin_sq_le_sq (x := (a*s-a*t)/2)]
      exact ⟨by linarith [ih.1],ht.2⟩
  exact (bound w).1.trans (mul_le_of_le_one_right p (bound w).2)

private theorem arcLower (x y : Shell 1) {L : ℝ} (h : L ∈ routeBounds x y) :
    angle x.val y.val ≤ L := by
  obtain ⟨g,c,u,v,b⟩ := h
  let a := angle x.val y.val
  have p : 0 ≤ a := angle_nonneg ..
  let f := fun t => angle x.val (g t).val
  have cont : ContinuousOn f (Icc 0 1) := by
    have e : f = fun t => arccos ⟪x.val,(g t).val⟫ := by
      ext t; simp [f,angle,unitNorm]
    rw [e]
    exact continuous_arccos.comp_continuousOn
      (continuousOn_const.inner (continuous_subtype_val.comp_continuousOn c))
  have z : f 0 = 0 := by
    simp only [f,u]
    exact angle_self (by intro e; have := unitNorm x; rw [e,norm_zero] at this; norm_num at this)
  have lower (δ : ℝ) (r : 0 ≤ δ) (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (e : f t = k*δ) : ∃ l, ChordSum g t l ∧ k*(2*sin (δ/2)) ≤ l := by
    induction k generalizing t with
    | zero => exact ⟨0,.point ht,by simp⟩
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at e
      obtain ⟨s,hs,j⟩ := intermediate_value_Icc ht.1
        (cont.mono (Icc_subset_Icc le_rfl ht.2))
        (show (k:ℝ)*δ ∈ Icc (f 0) (f t) by rw [z,e]; exact ⟨by positivity,by linarith⟩)
      obtain ⟨l,w,m⟩ := ih s ⟨hs.1,hs.2.trans ht.2⟩ j
      let q := angle (g s).val (g t).val
      have d : δ ≤ q := by
        have tr : f t ≤ f s + q := angle_le_angle_add_angle ..
        linarith
      have small : 2*sin (δ/2) ≤ dist (g s).val (g t).val := by
        have i : q ≤ π := angle_le_pi ..
        have l₁ : sin (δ/2) ≤ sin (q/2) :=
          sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
        have l₂ : sin (q/2) ≥ 0 := sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [pi_pos])
        have k' : dist (g s).val (g t).val ^ 2 = 4 * sin (q/2) ^ 2 :=
          chordSq _ _ (unitCos _ _)
        nlinarith [dist_nonneg (x := (g s).val) (y := (g t).val)]
      exact ⟨_,.append w hs.2 ht,by rw [Nat.cast_succ,add_mul,one_mul]; linarith⟩
  by_cases zero : a = 0
  · exact zero.trans_le (b 0 0 (.point (by simp)))
  have lim : Tendsto (fun n : ℕ => a*sinc ((a/2)/n)) atTop (𝓝 a) := by
    simpa using ((continuous_sinc.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (a/2))).const_mul a
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have m : (0:ℝ) < n := by exact_mod_cast hn
  have q : 0 < a := lt_of_le_of_ne p (Ne.symm zero)
  obtain ⟨l,w,i⟩ := lower (a/n) (by positivity) n 1 (by simp)
    (by simp [f,v,a,hn.ne']; field_simp)
  have id : a*sinc ((a/2)/n) = (n:ℝ)*(2*sin ((a/n)/2)) := by
    rw [sinc_of_ne_zero (by positivity),show (a/2)/n = (a/n)/2 by ring]
    field_simp
    <;> ring
  exact id.trans_le (i.trans (b 1 l w))

theorem p260_l91 (x y : Shell 1) : IsLeast (routeBounds x y) (angle x.val y.val) :=
  ⟨arcUpper x y,fun _ h => arcLower x y h⟩
abbrev ShortestRouteOnUnitSphere := p260_l91 -- 260:91-92 The central angle is the least Euclidean length bound attainable by a continuous path on the unit sphere.

end Lebl.BasicAnalysis1.Chapter07
