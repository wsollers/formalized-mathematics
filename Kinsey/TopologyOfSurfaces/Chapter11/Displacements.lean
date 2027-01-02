import Kinsey.TopologyOfSurfaces.Chapter11.IndexDiscs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A field of gradients is compared with the displacement of points that
climb. Winding numbers of displacements can be read through any chart. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set
open scoped Topology Gradient
noncomputable section

variable {m : ℕ}

/-- Nowhere opposite maps have the same winding. -/
lemma spin_line {u v : Rim m → Space m} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x (t : ℝ), 0 ≤ t → t ≤ 1 → (1-t) • u x + t • v x ≠ 0) : spin u = spin v := by
  let F (z : unitInterval × Rim m) : Space m := (1-z.1.val) • u z.2 + z.1.val • v z.2
  have hF : Continuous F := by unfold F; fun_prop
  have k := spin_homotopic hF fun z => h z.2 z.1.val z.1.2.1 z.1.2.2
  simpa only [F,Icc.coe_zero,Icc.coe_one,sub_zero,sub_self,one_smul,zero_smul,
    add_zero,zero_add] using k

/-- The winding of a displacement, read through an embedding of the ball. -/
theorem spin_pair {p : Ball m → Space m} (hp : Continuous p) (inj : Function.Injective p)
    {b e : Rim m → Ball m} (hb : Continuous b) (he : Continuous e) (ne : ∀ x, e x ≠ b x) :
    spin (fun x => p (e x) - p (b x)) = turn p * spin fun x => (e x).val - (b x).val := by
  let g (x : Rim m) : Space m := (e x).val - (b x).val
  have hg : Continuous g := by unfold g; fun_prop
  have g0 (x) : g x ≠ 0 := fun k => ne x (Subtype.ext (sub_eq_zero.mp k))
  let a (x : Rim m) : Rim m := direct (g x) (g0 x)
  have av (x) : (a x).val = ‖g x‖⁻¹ • g x := rfl
  have ha : Continuous fun x => (a x).val := by
    have : Continuous fun x => ‖g x‖⁻¹ := hg.norm.inv₀ fun x => norm_ne_zero_iff.mpr (g0 x)
    exact this.smul hg
  have small (t : unitInterval) {y z : Space m} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      ‖(1-t.val) • y + t.val • z‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),Real.norm_of_nonneg t.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr t.2.2),
      mul_le_mul_of_nonneg_left hz t.2.1]
  let A (z : unitInterval × Rim m) : Space m := (1-z.1.val) • (e z.2).val + z.1.val • (a z.2).val
  let B (z : unitInterval × Rim m) : Space m := (1-z.1.val) • (b z.2).val + z.1.val • (0 : Space m)
  have a' : Continuous fun z : unitInterval × Rim m => (a z.2).val := ha.comp continuous_snd
  have hA : Continuous A := by
    have q : Continuous fun z : unitInterval × Rim m => (1-z.1.val) • (e z.2).val := by fun_prop
    exact q.add ((by fun_prop : Continuous fun z : unitInterval × Rim m => z.1.val).smul a')
  have hB : Continuous B := by unfold B; fun_prop
  have sA (z) : ‖A z‖ ≤ 1 := small z.1 (Chapter10.bound _) (Chapter10.unit _).le
  have sB (z) : ‖B z‖ ≤ 1 := small z.1 (Chapter10.bound _) (by rw [norm_zero]; exact zero_le_one)
  have apart (z) : clip (A z) ≠ clip (B z) := by
    intro k
    have k := congrArg Subtype.val k
    rw [clip_small (sA z),clip_small (sB z),← sub_eq_zero] at k
    have q : A z - B z = ((1-z.1.val) + z.1.val * ‖g z.2‖⁻¹) • g z.2 := by
      simp only [A,B,av,g,smul_zero,add_zero]
      module
    rw [q] at k
    have pos := inv_pos.mpr (norm_pos_iff.mpr (g0 z.2))
    rcases smul_eq_zero.mp k with k | k
    · rcases z.1.2.1.eq_or_lt with t | t
      · rw [← t] at k; norm_num at k
      · nlinarith [mul_pos t pos,z.1.2.2]
    · exact g0 _ k
  have k := spin_homotopic (F := fun z => p (clip (A z)) - p (clip (B z)))
    ((hp.comp (clip_cont.comp hA)).sub (hp.comp (clip_cont.comp hB)))
    fun z k => apart z (inj (sub_eq_zero.mp k))
  have s : (fun x => p (clip (A (0,x))) - p (clip (B (0,x)))) = fun x => p (e x) - p (b x) := by
    funext x
    simp only [A,B,Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero,clip_fixed]
  have f : (fun x => p (clip (A (1,x))) - p (clip (B (1,x)))) =
      fun x => (fun y => p (includeSkin y) - p (clip 0)) (a x) := by
    funext x
    simp only [A,B,Icc.coe_one,sub_self,zero_smul,smul_zero,one_smul,zero_add,add_zero,clip_rim]
  rw [s,f] at k
  refine k.trans (spin_onto ((hp.comp skin_cont).sub continuous_const) (fun x e => ?_) hg g0)
  have c := congrArg Subtype.val (inj (sub_eq_zero.mp e))
  rw [clip_small (by rw [norm_zero]; exact zero_le_one)] at c
  exact sphere_ne x c

/-- A condition which holds at time zero holds for a short time, uniformly on
a compact space. -/
lemma soon {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {F : ℝ × X → Y} (hF : Continuous F) {O : Set Y} (hO : IsOpen O) (h : ∀ x, F (0,x) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s, 0 ≤ s → s ≤ ε → ∀ x, F (s,x) ∈ O := by
  have k : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ (univ : Set X), F (s,x) ∈ O :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (hF.tendsto (0,x)).eventually (hO.mem_nhds (h x))
  obtain ⟨ε,hε,sub⟩ := nhds_basis_closedBall.mem_iff.mp k
  refine ⟨ε,hε,fun s a b x => sub ?_ x (mem_univ x)⟩
  rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg a]
  exact b

/-- Points moving in directions of ascent climb for a short time, uniformly on
a compact space. -/
lemma climbs {X : Type*} [TopologicalSpace X] [CompactSpace X] {h : Space m → ℝ}
    (hh : ContDiff ℝ 1 h) {u g : X → Space m} (hu : Continuous u) (hg : Continuous g)
    (up : ∀ x, 0 < fderiv ℝ h (u x) (g x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, StrictMonoOn (fun s => h (u x + s • g x)) (Icc 0 ε) := by
  have hd := hh.continuous_fderiv one_ne_zero
  obtain ⟨ε,hε,k⟩ := soon (F := fun z : ℝ × X => fderiv ℝ h (u z.2 + z.1 • g z.2) (g z.2))
    ((hd.comp (by fun_prop)).clm_apply (by fun_prop)) isOpen_Ioi
    fun x => by simpa using up x
  refine ⟨ε,hε,fun x => ?_⟩
  have der (s : ℝ) : HasDerivAt (fun s => h (u x + s • g x))
      (fderiv ℝ h (u x + s • g x) (g x)) s :=
    (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id' s).smul_const (g x)).const_add (u x) |>.congr_deriv (one_smul ..))
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
    (fun s _ => (der s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(der s).deriv]
  exact k s hs.1.le hs.2.le x

lemma slope_cont {h : Space m → ℝ} (hh : ContDiff ℝ 1 h) : Continuous (∇ h) :=
  (InnerProductSpace.toDual ℝ (Space m)).symm.continuous.comp (hh.continuous_fderiv one_ne_zero)

lemma slope_pairs (h : Space m → ℝ) (x v : Space m) : fderiv ℝ h x v = inner ℝ (∇ h x) v := by
  rw [gradient,InnerProductSpace.toDual_symm_apply]

lemma slope_up {h : Space m → ℝ} {x : Space m} (k : ∇ h x ≠ 0) :
    0 < fderiv ℝ h x (∇ h x) := by
  rw [slope_pairs,real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr k) 2

lemma slope_zero {h : Space m → ℝ} {x : Space m} : ∇ h x = 0 ↔ fderiv ℝ h x = 0 := by
  rw [gradient,LinearIsometryEquiv.map_eq_zero_iff]

lemma slope_neg (h : Space m → ℝ) (x : Space m) : ∇ (-h) x = -∇ h x := by
  rw [gradient,gradient,fderiv_neg,map_neg]

end
end Kinsey.TopologyOfSurfaces.Chapter11
