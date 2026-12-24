import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hulls
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.NormalGraph
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Metric InnerProductSpace Filter Chapter01
open scoped RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : Set E}

private def tangentSquare (p x : E) : ℂ := 2 * innerSL ℂ p x - ↑(‖p‖^2)

private lemma tangentSquare_le (p x : E) : (tangentSquare p x).re ≤ ‖x‖^2 := by
  have h := sq_nonneg ‖p-x‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h
  simp only [tangentSquare,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,innerSL_apply_apply]
  change 2 * RCLike.re (inner ℂ p x) - ‖p‖^2 ≤ ‖x‖^2
  linarith

private lemma tangentSquare_eq (p : E) : (tangentSquare p p).re = ‖p‖^2 := by
  simp [tangentSquare,inner_self_eq_norm_sq_to_K,sq]; ring

lemma square_psh (o : IsOpen U) : p084_l03 U (fun x => ↑(‖x‖^2)) :=
  support_psh o (by fun_prop) fun p _ =>
    ⟨tangentSquare p,by unfold tangentSquare; fun_prop,tangentSquare_eq _,fun x _ => tangentSquare_le p x⟩

private lemma unit_gap {x : E} (hx : x ∈ ball (0:E) 1) : 0 < 1 - ‖x‖^2 := by
  have h : ‖x‖ < 1 := by simpa using hx
  nlinarith [norm_nonneg x]

def logBarrier (x : E) := -Real.log (1 - ‖x‖^2)

private lemma logBarrier_support (p : E) (hp : p ∈ ball (0:E) 1) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ (F p).re = logBarrier p ∧
      ∀ x ∈ ball (0:E) 1, (F x).re ≤ logBarrier x := by
  let d := 1 - ‖p‖^2
  have hd : 0 < d := unit_gap hp
  let F (x : E) := (logBarrier p : ℂ) + (↑(d⁻¹) : ℂ) * (tangentSquare p x - ↑(‖p‖^2))
  have q (x : E) : (F x).re = logBarrier p + ((tangentSquare p x).re - ‖p‖^2)/d := by
    simp [F,div_eq_inv_mul,← Complex.ofReal_pow]
    left; field_simp
  refine ⟨F,by unfold F tangentSquare; fun_prop,by rw [q,tangentSquare_eq]; simp,?_⟩
  intro x hx
  rw [q]
  have ht := unit_gap hx
  have j := Real.log_le_sub_one_of_pos (div_pos ht hd)
  rw [Real.log_div ht.ne' hd.ne'] at j
  have a : ((tangentSquare p x).re - ‖p‖^2)/d + (1-‖x‖^2)/d ≤ 1 := by
    rw [← add_div,div_le_iff₀ hd,one_mul]
    unfold d
    linarith [tangentSquare_le p x]
  change -Real.log d + _ ≤ -Real.log (1 - ‖x‖^2)
  linarith

lemma square_exhaustion [FiniteDimensional ℂ E] :
    definition_2_5_3 (univ : Set E) (fun x => ‖x‖^2) := by
  intro r
  have s : {x : E | x ∈ univ ∧ ‖x‖^2 < r} ⊆ closedBall 0 (r+1) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    nlinarith [hx.2,sq_nonneg (‖x‖-1)]
  exact ⟨(isBounded_closedBall.subset s).isCompact_closure,subset_univ _⟩

theorem example_2_5_4 [FiniteDimensional ℂ E] :
    ContinuousOn logBarrier (ball (0:E) 1) ∧
      p084_l03 (ball (0:E) 1) (fun x => logBarrier x) ∧
      definition_2_5_3 (ball (0:E) 1) logBarrier ∧ p092_l09 (ball (0:E) 1) := by
  have c : ContinuousOn logBarrier (ball (0:E) 1) := by
    unfold logBarrier
    exact (ContinuousOn.log (by fun_prop) (fun _ hx => (unit_gap hx).ne')).neg
  have sh := support_psh isOpen_ball c logBarrier_support
  have e : definition_2_5_3 (ball (0:E) 1) logBarrier := by
    intro r
    refine ⟨(isBounded_ball.subset (sep_subset _ _)).isCompact_closure,?_⟩
    have k : IsClosed {x : E | Real.exp (-r) ≤ 1 - ‖x‖^2} :=
      isClosed_le continuous_const (by fun_prop)
    refine (closure_minimal ?_ k).trans ?_
    · intro x hx
      have t : -Real.log (1 - ‖x‖^2) < r := hx.2
      exact (Real.le_log_iff_exp_le (unit_gap hx.1)).mp (by linarith)
    · intro x hx
      rw [mem_ball,dist_zero_right]
      nlinarith [show Real.exp (-r) ≤ 1 - ‖x‖^2 from hx,Real.exp_pos (-r)]
  exact ⟨c,sh,e,⟨⟨isOpen_ball,isConnected_ball one_pos⟩,logBarrier,c,sh,e⟩⟩
abbrev BallLogExhaustion := @example_2_5_4

theorem example_2_5_5 [FiniteDimensional ℂ E] :
    p092_l09 (univ : Set E) ∧ p090_l22 (univ : Set E) {f | p084_l03 univ f} := by
  have h : p092_l09 (univ : Set E) :=
    ⟨⟨isOpen_univ,isConnected_univ⟩,fun x => ‖x‖^2,by fun_prop,
      square_psh isOpen_univ,square_exhaustion⟩
  exact ⟨h,theorem_2_5_6_ii_iii h⟩
abbrev EntireSpaceExhaustion := @example_2_5_5

theorem p092_l31 [FiniteDimensional ℂ E] (d : Chapter00.p006_l08 U)
    (ne : Uᶜ.Nonempty) (h : p084_l03 U (fun z => ↑(-Real.log (infDist z Uᶜ)))) :
    p092_l09 U := by
  let g (z : E) := -Real.log (infDist z Uᶜ)
  have p (x) (hx : x ∈ U) : 0 < infDist x Uᶜ :=
    (d.1.isClosed_compl.notMem_iff_infDist_pos ne).mp (notMem_compl_iff.mpr hx)
  have c : ContinuousOn g U := ((continuous_infDist_pt Uᶜ).continuousOn.log
    (fun x hx => (p x hx).ne')).neg
  refine ⟨d,fun z => max (g z) (‖z‖^2),c.sup (by fun_prop),psh_max h (square_psh d.1),
    fun r => ⟨((square_exhaustion (E := E) r).mono
      (fun _ hz => ⟨mem_univ _,(max_lt_iff.mp hz.2).2⟩)).1,?_⟩⟩
  have k : IsClosed {x : E | Real.exp (-r) ≤ infDist x Uᶜ} :=
    isClosed_le continuous_const (continuous_infDist_pt Uᶜ)
  refine (closure_minimal ?_ k).trans ?_
  · intro x hx
    have t : -Real.log (infDist x Uᶜ) < r := (max_lt_iff.mp hx.2).1
    exact (Real.le_log_iff_exp_le (p x hx.1)).mp (by linarith)
  · intro x hx
    by_contra hn
    exact (Real.exp_pos (-r)).not_ge
      ((show Real.exp (-r) ≤ infDist x Uᶜ from hx).trans_eq
        (infDist_zero_of_mem (show x ∈ Uᶜ from hn)))
abbrev LogDistanceExhaustion := @p092_l31

theorem theorem_2_5_6_i_ii [FiniteDimensional ℂ E] (d : Chapter00.p006_l08 U)
    (u : U ≠ univ) (h : p084_l03 U (fun z => ↑(-Real.log (infDist z (frontier U))))) :
    p092_l09 U := by
  have e (x) (hx : x ∈ U) : infDist x Uᶜ = infDist x (frontier U) := by
    obtain ⟨y,hy,a⟩ := exists_mem_frontier_infDist_compl_eq_dist hx u
    obtain ⟨z,hz,b⟩ := isClosed_frontier.exists_infDist_eq_dist ⟨y,hy⟩ x
    apply le_antisymm
    · rw [b]
      exact infDist_le_dist_of_mem (show z ∈ Uᶜ from fun k => hz.2 (show z ∈ interior U by rwa [d.1.interior_eq]))
    · rw [a]; exact infDist_le_dist_of_mem hy
  apply p092_l31 d (nonempty_compl.mpr u)
  let f := fun z => (↑(-Real.log (infDist z Uᶜ)) : EReal)
  let g := fun z => (↑(-Real.log (infDist z (frontier U))) : EReal)
  have eq : EqOn f g U := fun x hx => by simp [f,g,e x hx]
  have co : UpperSemicontinuousOn f U := by
    intro x hx b hb
    rw [eq hx] at hb
    filter_upwards [self_mem_nhdsWithin,h.2.1 x hx b hb] with y hy he
    rwa [eq hy]
  refine ⟨fun _ _ => EReal.coe_ne_top _,co,fun a b =>
    ⟨fun _ _ => EReal.coe_ne_top _,co.comp (line_diff a b).continuous.continuousOn
      (fun _ hz => hz),?_⟩⟩
  intro x r hr s v cv hv k y hy
  change f (line a b y) ≤ _
  rw [eq (s (ball_subset_closedBall hy))]
  apply (h.2.2 a b).2.2 x r hr s v cv hv _ y hy
  exact fun z hz => (eq (s (sphere_subset_closedBall hz))).symm.le.trans (k z hz)
abbrev BoundaryDistanceExhaustion := @theorem_2_5_6_i_ii

theorem exercise_2_5_8 {D : Set ℂ} (d : Chapter00.p006_l08 D) : p092_l09 D := by
  by_cases e : D = univ
  · subst D; exact example_2_5_5.1
  have ne := nonempty_compl.mpr e
  have p (x) (hx : x ∈ D) : 0 < infDist x Dᶜ :=
    (d.1.isClosed_compl.notMem_iff_infDist_pos ne).mp (notMem_compl_iff.mpr hx)
  let f (z : ℂ) := -Real.log (infDist z Dᶜ)
  have c : ContinuousOn f D := ((continuous_infDist_pt Dᶜ).continuousOn.log
    (fun x hx => (p x hx).ne')).neg
  have co := (continuous_coe_real_ereal.comp_continuousOn c).upperSemicontinuousOn
  apply p092_l31 d ne
  refine ⟨fun _ _ => EReal.coe_ne_top _,co,fun a b =>
    ⟨fun _ _ => EReal.coe_ne_top _,co.comp (line_diff a b).continuous.continuousOn
      (fun _ hz => hz),?_⟩⟩
  intro x r hr s h hc hh edge z hz
  obtain ⟨y,hy,ey⟩ := d.1.isClosed_compl.exists_infDist_eq_dist ne (line a b z)
  let g (w : ℂ) := -(Real.log ‖line a b w - y‖)
  have hg : HarmonicOnNhd g (line a b ⁻¹' D) := by
    apply HarmonicOnNhd.neg
    apply (Chapter00.p010_l17 (d.1.preimage (line_diff a b).continuous)
      ((line_diff a b).sub_const y).differentiableOn).mono
    exact fun w hw => ⟨hw,sub_ne_zero.mpr fun e => hy (e ▸ (show line a b w ∈ D from hw))⟩
  have boundary (w) (hw : w ∈ sphere x r) : g w ≤ h w := by
    have q := Real.log_le_log (p _ (s (sphere_subset_closedBall hw)))
      (infDist_le_dist_of_mem (x := line a b w) hy)
    rw [dist_eq_norm] at q
    exact (neg_le_neg q).trans (EReal.coe_le_coe_iff.mp (edge w hw))
  change (↑(-Real.log (infDist (line a b z) Dᶜ)) : EReal) ≤ _
  rw [ey,dist_eq_norm]
  exact EReal.coe_le_coe (disc_comparison hr (hg.continuousOn.mono s) hc
    (hg.mono (ball_subset_closedBall.trans s)) hh boundary z hz)
abbrev PlaneHartogs := @exercise_2_5_8

theorem exercise_2_5_3_counterexample :
    ∃ D K : Set ℂ, Chapter00.p006_l08 D ∧ K.Nonempty ∧ IsCompact K ∧ p090_l48 K D ∧
      p090_l22 (D \ K) {f | p084_l03 (D \ K) f} := by
  refine ⟨univ,{0},⟨isOpen_univ,isConnected_univ⟩,singleton_nonempty _,isCompact_singleton,
    ⟨by simpa using (isCompact_singleton (x := (0:ℂ))),subset_univ _⟩,?_⟩
  simp only [← compl_eq_univ_sdiff]
  apply theorem_2_5_6_ii_iii
  apply exercise_2_5_8
  exact ⟨isOpen_compl_singleton,by
    rw [← Complex.range_exp]; exact isConnected_range Complex.continuous_exp⟩
abbrev PlanePunctureHull := exercise_2_5_3_counterexample

theorem exercise_2_5_14 [FiniteDimensional ℂ E] (d : Chapter00.p006_l08 U)
    {f : E → ℝ} (c : ContinuousOn f (closure U))
    (sh : p084_l03 U (fun z => f z)) (neg : ∀ z ∈ U, f z < 0)
    (zero : ∀ z ∈ frontier U, f z = 0) : p092_l09 U := by
  let v (z) := -Real.log (-f z)
  have p (z) (hz : z ∈ U) : 0 < -f z := neg_pos.mpr (neg z hz)
  have cv : ContinuousOn v U := ((c.mono subset_closure).neg.log (fun z hz => (p z hz).ne')).neg
  have co := (continuous_coe_real_ereal.comp_continuousOn cv).upperSemicontinuousOn
  have sv : p084_l03 U (fun z => v z) := by
    refine ⟨fun _ _ => EReal.coe_ne_top _,co,fun a b =>
      ⟨fun _ _ => EReal.coe_ne_top _,co.comp (line_diff a b).continuous.continuousOn
        (fun _ hz => hz),?_⟩⟩
    intro x r hr s g cg hg edge z hz
    let w := line a b z
    let A := -f w
    have hA : 0 < A := p _ (s (ball_subset_closedBall hz))
    let h (y : ℂ) := f w + A * (g y - v w)
    have hh : HarmonicOnNhd h (ball x r) :=
      (harmonicOnNhd_const _).add ((hg.sub (harmonicOnNhd_const _)).const_smul (c := A))
    have bound (y) (hy : y ∈ sphere x r) : (f (line a b y) : EReal) ≤ h y := by
      let B := -f (line a b y)
      have hB : 0 < B := p _ (s (sphere_subset_closedBall hy))
      have t := Real.log_le_sub_one_of_pos (div_pos hB hA)
      rw [Real.log_div hB.ne' hA.ne'] at t
      have e : -Real.log B ≤ g y := EReal.coe_le_coe_iff.mp (edge y hy)
      have q : 1 - (g y - v w) ≤ B / A := by
        change 1 - (g y - -Real.log A) ≤ B / A
        linarith
      have j := (le_div_iff₀ hA).mp q
      change (1 - (g y - v w)) * A ≤ -f (line a b y) at j
      apply EReal.coe_le_coe
      change f (line a b y) ≤ f w + A * (g y - v w)
      linarith [show A = -f w from rfl]
    have j : f w ≤ h z := EReal.coe_le_coe_iff.mp
      ((sh.2.2 a b).2.2 x r hr s h (by unfold h; fun_prop) hh bound z hz)
    change f w ≤ f w + A * (g z - v w) at j
    exact EReal.coe_le_coe (sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (show 0 ≤ A * (g z - v w) by linarith) hA))
  refine ⟨d,fun z => max (v z) (‖z‖^2),cv.sup (by fun_prop),psh_max sv (square_psh d.1),
    fun r => ?_⟩
  let S := {z ∈ U | max (v z) (‖z‖^2) < r}
  refine ⟨((square_exhaustion (E := E) r).mono (L := S)
    (fun _ hz => ⟨mem_univ _,(max_lt_iff.mp hz.2).2⟩)).1,fun z hz => ?_⟩
  have cz : z ∈ closure U := closure_mono (sep_subset _ _) hz
  haveI : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have b : Real.exp (-r) ≤ -f z := by
    apply ge_of_tendsto ((c z cz).mono ((sep_subset _ _).trans subset_closure : S ⊆ closure U)).neg
    filter_upwards [self_mem_nhdsWithin] with y hy
    have t : -Real.log (-f y) < r := (max_lt_iff.mp hy.2).1
    exact (Real.le_log_iff_exp_le (p y hy.1)).mp (by linarith)
  by_contra hn
  have e := zero z (by rw [frontier,d.1.interior_eq]; exact ⟨cz,hn⟩)
  linarith [Real.exp_pos (-r)]
abbrev NegativeDefiningPotential := @exercise_2_5_14

theorem exercise_2_5_11_nonzero {n : ℕ} {W : Set (Space n)} {F : Space n → ℂ}
    (h : p092_l09 W) (d : DifferentiableOn ℂ F W) (ne : ¬ EqOn F 0 W) :
    p092_l09 (regularSet W F) := by
  obtain ⟨a,g,c,s,k⟩ := h
  let V := regularSet W F
  have i : V ⊆ W := inter_subset_left
  have o := (p041_l37 a (of_joint a.1 d) ne).1
  have nv : V.Nonempty := by
    by_contra hn
    exact ne fun x hx => Classical.byContradiction fun he => hn ⟨x,hx,he⟩
  let u (z : Space n) := -Real.log ‖F z‖
  have p (z) (hz : z ∈ V) : 0 < ‖F z‖ := norm_pos_iff.mpr hz.2
  have cu : ContinuousOn u V := (((d.continuousOn.mono i).norm).log (fun z hz => (p z hz).ne')).neg
  have sh : p084_l03 V (fun z => u z) := by
    let f (z) := (F z)⁻¹
    have df : DifferentiableOn ℂ f V := (d.mono i).inv (fun _ hz => hz.2)
    have e (z) (hz : z ∈ V) : logValue (f z) = u z := by
      simp [f,logValue,u,show F z ≠ 0 from hz.2,Real.log_inv]
    have b := log_modulus_psh o df
    have co := (continuous_coe_real_ereal.comp_continuousOn cu).upperSemicontinuousOn
    refine ⟨fun _ _ => EReal.coe_ne_top _,co,fun x y =>
      ⟨fun _ _ => EReal.coe_ne_top _,co.comp (line_diff x y).continuous.continuousOn
        (fun _ hz => hz),?_⟩⟩
    intro a r hr t v cv hv edge z hz
    change (u (line x y z) : EReal) ≤ _
    rw [← e _ (t (ball_subset_closedBall hz))]
    exact (b.2.2 x y).2.2 _ _ hr t v cv hv
      (fun w hw => (e _ (t (sphere_subset_closedBall hw))).le.trans (edge w hw)) z hz
  refine ⟨⟨o,nv,exercise_1_6_5 a (of_joint a.1 d)⟩,fun z => max (g z) (u z),
    (c.mono i).sup cu,psh_max (s.mono i) sh,fun r => ?_⟩
  let A := {z ∈ V | max (g z) (u z) < r}
  have b := (k r).mono (L := A) (fun z hz => ⟨i hz.1,(max_lt_iff.mp hz.2).1⟩)
  refine ⟨b.1,fun z hz => ⟨b.2 hz,?_⟩⟩
  have pos (w) (hw : w ∈ A) : Real.exp (-r) ≤ ‖F w‖ :=
    (Real.le_log_iff_exp_le (p w hw.1)).mp
      (by have q : -Real.log ‖F w‖ < r := (max_lt_iff.mp hw.2).2; linarith)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hz
  have q : Real.exp (-r) ≤ ‖F z‖ :=
    ge_of_tendsto ((d.continuousOn z (b.2 hz)).mono (show A ⊆ W from fun _ hw => i hw.1)).norm
      (eventually_mem_nhdsWithin.mono pos)
  exact norm_pos_iff.mp ((Real.exp_pos _).trans_le q)
abbrev HartogsDeleteProperZeros := @exercise_2_5_11_nonzero

theorem exercise_2_5_16_sign {x y : ℝ} (hx : x < 0) (hy : y < 0) : -(y*x) < 0 :=
  neg_neg_of_pos (mul_pos_of_neg_of_neg hy hx)
abbrev ReversedLogArgument := @exercise_2_5_16_sign

section VerticalGraph

open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X]

-- The real tangent hyperplane together with the unit inward normal
-- gives the horizontal and vertical coordinates. All translations
-- along the normal subtract the corresponding height from s.
lemma levelGraphEquation [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {M : Set X} {p : X} {r : X → ℝ} (original : p054_l20 ∞ M p r) :
    ∃ (n : X) (s : X → ℝ), ‖n‖ = 1 ∧ p054_l20 ∞ M p s ∧
      (∀ᶠ x in 𝓝 p, r x < 0 ↔ s x < 0) ∧
      (∀ x t, s (x + t • n) = s x - t) ∧
      (∀ᶠ x in 𝓝 p, fderiv ℝ s x n = -1) ∧ ∀ v, fderiv ℝ s p v = -⟪n,v⟫ := by
  let H := definition_2_2_3 r p
  obtain ⟨n,φ,unit,orthogonal,bijective,_,regular,zero,flat,graph⟩ := proposition_2_2_9 original
  let frame : H × ℝ →ₗ[ℝ] X :=
    H.subtype.comp (LinearMap.fst ℝ H ℝ) + (LinearMap.snd ℝ H ℝ).smulRight n
  have formula (z : H × ℝ) : frame z = (z.1 : X) + z.2 • n := rfl
  have bij : Function.Bijective frame := by
    constructor
    · intro x y eq
      apply bijective.1
      simpa only [normalCoordinates,add_assoc,formula] using congrArg (p + ·) eq
    · intro y
      obtain ⟨z,hz⟩ := bijective.2 (p + y)
      exact ⟨z,add_left_cancel (a := p) (by simpa only [normalCoordinates,add_assoc,formula] using hz)⟩
  let coords := (LinearEquiv.ofBijective frame bij).toContinuousLinearEquiv.symm
  have reconstruct (x : X) : (↑(coords x).1 : X) + (coords x).2 • n = x :=
    coords.symm_apply_apply x
  have vertical (x : X) : (coords x).2 = ⟪n,x⟫ := by
    have eq := congrArg (fun y => ⟪n,y⟫) (reconstruct x)
    simpa [inner_add_right,inner_smul_right,orthogonal _ (coords x).1.property,
      real_inner_self_eq_norm_sq,unit] using eq
  have normal : coords n = (0,1) := by
    apply coords.symm.injective
    rw [coords.symm_apply_apply]
    change n = frame (0,1)
    simp [formula]
  let C (x : X) := coords (x-p)
  let s (x : X) := φ (C x).1 - (C x).2
  have atBase : C p = (0,0) := by simp [C]; rfl
  have smooth : ContDiff ℝ ∞ C := by unfold C; fun_prop
  have translate (x : X) (t : ℝ) : s (x + t • n) = s x - t := by
    have eq : C (x + t • n) = C x + t • ((0,1) : H × ℝ) := by
      unfold C
      rw [show x + t • n - p = x - p + t • n by abel,map_add,map_smul,normal]
    unfold s
    rw [eq]
    simp; ring
  have point (x) : normalCoordinates p n H (C x) = x := by
    unfold normalCoordinates C
    rw [add_assoc,reconstruct]
    abel
  have towards : Tendsto C (𝓝 p) (𝓝 (0,0)) := by
    rw [← atBase]; exact smooth.continuous.continuousAt.tendsto
  have horizontal : Tendsto (fun x => (C x).1) (𝓝 p) (𝓝 0) := by
    simpa only [atBase] using (smooth.fst.continuous.tendsto p)
  have localData : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ s x ∧ fderiv ℝ s x n = -1 ∧
      (x ∈ M ↔ s x = 0) ∧ (r x < 0 ↔ s x < 0) := by
    filter_upwards [towards.eventually graph,
      horizontal.eventually regular] with x whereAt smoothAt
    rw [point] at whereAt
    have ds : ContDiffAt ℝ ∞ s x :=
      (smoothAt.comp x smooth.fst.contDiffAt).sub smooth.snd.contDiffAt
    have slope : fderiv ℝ s x n = -1 := by
      have path : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const n).const_add x
      have along := (ds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 path (by simp)
      have height : HasDerivAt (fun t : ℝ => s (x + t • n)) (-1) 0 := by
        simpa [translate] using (hasDerivAt_id' (0 : ℝ)).const_sub (s x)
      exact along.unique height
    exact ⟨ds,slope,whereAt.1.trans (by unfold s; rw [sub_eq_zero,eq_comm]),
      whereAt.2.trans (by simp [s,sub_neg])⟩
  have equation : p054_l20 ∞ M p s := by
    obtain ⟨V,sub,op,pv⟩ := _root_.mem_nhds_iff.mp localData
    refine ⟨original.1,V,op.mem_nhds pv,op,fun x hx => (sub hx).1.contDiffWithinAt,
      fun x hx => ⟨?_,(sub hx).2.2.1⟩⟩
    · intro bad
      have slope := (sub hx).2.1
      rw [bad] at slope
      simp at slope
  refine ⟨n,s,unit,equation,localData.mono (fun _ hx => hx.2.2.2),translate,
    localData.mono (fun _ hx => hx.2.1),?_⟩
  intro v
  have origin : (C p).1 = 0 := by simp [atBase]
  have dφ : HasFDerivAt φ (0 : H →L[ℝ] ℝ) (C p).1 := by
    rw [origin,← flat]
    exact (regular.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have dC : HasFDerivAt C coords.toContinuousLinearMap p := by
    simpa [C,Function.comp_def] using coords.toContinuousLinearMap.hasFDerivAt.comp p
      (hasFDerivAt_sub_const p)
  have grad := ((dφ.comp p dC.fst).sub dC.snd).fderiv
  change fderiv ℝ (fun x => φ (C x).1 - (C x).2) p v = _
  erw [grad]
  simp [vertical]

lemma normalGraphEquation [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {D : Set X} {p : X} {r : X → ℝ} (original : oriented ∞ D p r) :
    ∃ (n : X) (s : X → ℝ), ‖n‖ = 1 ∧ oriented ∞ D p s ∧
      (∀ x t, s (x + t • n) = s x - t) ∧
      (∀ᶠ x in 𝓝 p, fderiv ℝ s x n = -1) ∧ ∀ v, fderiv ℝ s p v = -⟪n,v⟫ := by
  obtain ⟨n,s,unit,equation,negative,translate,slope,gradient⟩ := levelGraphEquation original.1
  refine ⟨n,s,unit,⟨equation,?_⟩,translate,slope,gradient⟩
  filter_upwards [original.2,negative,(local_data equation).2.2.2] with x sign neg edge
  have inside := sign.1.trans neg
  refine ⟨inside,?_⟩
  rw [closure_eq_self_union_frontier,mem_union,inside,edge]
  grind

lemma verticalDerivatives [NormedSpace ℝ X] {n : X} {s : X → ℝ}
    (translate : ∀ x t, s (x + t • n) = s x - t) (x : X) (t : ℝ) :
    fderiv ℝ s (x + t • n) = fderiv ℝ s x ∧
    p058_l58 s (x + t • n) = p058_l58 s x := by
  have d (y : X) : fderiv ℝ s (y + t • n) = fderiv ℝ s y := by
    rw [← fderiv_comp_add_right]
    simp only [translate,fderiv_sub_const]
  refine ⟨d x,?_⟩
  unfold p058_l58
  rw [← fderiv_comp_add_right]
  simp only [d]

-- The imaginary axis of the last complex coordinate points along n.
-- For each x move vertically to x + s(x)n, where the boundary Levi
-- condition applies. This move leaves the two derivatives unchanged.
theorem p096_l48 [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    {D : Set X} {p : X} (domain : p066_l69 false D) (hp : p ∈ frontier D) :
    ∃ (n : X) (s : X → ℝ), ‖n‖ = 1 ∧ oriented ∞ D p s ∧
      (∀ x t, s (x + t • n) = s x - t) ∧
      (∀ v, fderiv ℝ s p v = -(inner ℂ n v).re) ∧
      ∀ᶠ x in 𝓝 p, fderiv ℝ s x n = -1 ∧ leviTest false s x := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.complexToReal
  obtain ⟨r,hr⟩ := domain.2.1.2 p hp
  obtain ⟨n,s,unit,equation,translate,slope,gradient⟩ := normalGraphEquation hr
  refine ⟨n,s,unit,equation,translate,gradient,?_⟩
  obtain ⟨smooth,_,zero,_⟩ := local_data equation.1
  have valid : ∀ᶠ y in 𝓝 p, s y = 0 → oriented ∞ D y s := by
    obtain ⟨_,V,hV,op,d,eq⟩ := equation.1
    filter_upwards [hV,eventually_eventually_nhds.mpr equation.2] with y hy sign
    intro sy
    exact ⟨⟨(eq y hy).2.mpr sy,V,op.mem_nhds hy,op,d,eq⟩,sign⟩
  have project : Tendsto (fun x => x + s x • n) (𝓝 p) (𝓝 p) := by
    have c : ContinuousAt (fun x => x + s x • n) p :=
      continuousAt_id.add (smooth.continuousAt.smul continuousAt_const)
    simpa only [zero,zero_smul,add_zero] using c.tendsto
  filter_upwards [slope,project.eventually valid] with x hx normalAt
  have graph := normalAt (by rw [translate,sub_self])
  obtain ⟨_,u,hu,positive⟩ := domain.2.2.2 _ graph.1.1
  have here := ((proposition_2_3_6 hu graph).2.2.2 false).mp positive
  obtain ⟨first,second⟩ := verticalDerivatives translate x (s x)
  refine ⟨hx,fun v nonzero => ?_⟩
  have tangent : v.val ∈ p064_l110 s (x + s x • n) := by
    change fderiv ℝ s (x + s x • n) v = 0 ∧ fderiv ℝ s (x + s x • n) (Complex.I • v.val) = 0
    rw [first]
    exact v.property
  simpa only [p066_l71,p068_l03,second] using here ⟨v.val,tangent⟩ nonzero

abbrev VerticalGraphLevi := @p096_l48

end VerticalGraph

section NormalEstimate

open Complex
open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {s : X → ℝ} {x n : X}

/-- The holomorphic part of the real differential, as a row acting on c. -/
def holomorphicRow (s : X → ℝ) (x : X) : X →L[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • StrongDual.extendRCLike (fderiv ℝ s x)

lemma holomorphicRow_apply (s : X → ℝ) (x c : X) :
    holomorphicRow s x c = ((fderiv ℝ s x c : ℂ) - I * (fderiv ℝ s x (I • c) : ℂ)) / 2 := by
  rw [div_eq_inv_mul]
  rfl

-- The normal is the Riesz vector of the row, so its coordinates are
-- conjugated. Projecting c onto this line gives the b of (2.6).
lemma splitAlongNormal [FiniteDimensional ℂ X] (unit : ‖n‖ = 1)
    (slope : fderiv ℝ s x n = -1) (c : X) :
    ∃ g a b : X, (∀ v, inner ℂ g v = holomorphicRow s x v) ∧ 1/3 ≤ ‖g‖ ∧
      c = a + b ∧ a ∈ p064_l110 s x ∧ inner ℂ b a = 0 ∧
      (∃ t : ℂ, b = t • g) ∧ ‖b‖ ≤ ‖c‖ ∧
      ‖holomorphicRow s x c‖ = ‖b‖ * ‖g‖ ∧ ‖b‖ ≤ 3 * ‖holomorphicRow s x c‖ := by
  let g := (toDual ℂ X).symm (holomorphicRow s x)
  have pair (v : X) : inner ℂ g v = holomorphicRow s x v := toDual_symm_apply
  have lower : 1/3 ≤ ‖g‖ := by
    have bound := (abs_re_le_norm (inner ℂ g n)).trans (norm_inner_le_norm g n)
    rw [unit,mul_one,pair,holomorphicRow_apply,slope] at bound
    norm_num [Complex.div_re] at bound
    linarith
  have nz : ‖g‖ ≠ 0 := by linarith
  let t := holomorphicRow s x c / (‖g‖ : ℂ)^2
  let b := t • g
  let a := c - b
  have normal : inner ℂ g b = holomorphicRow s x c := by
    unfold b t
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (show (‖g‖ : ℂ) ≠ 0 by exact_mod_cast nz))
  have horizontal : inner ℂ g a = 0 := by
    unfold a
    rw [inner_sub_right,normal,pair,sub_self]
  have tangent : a ∈ p064_l110 s x := by
    rw [pair,holomorphicRow_apply,div_eq_zero_iff] at horizontal
    have eq := horizontal.resolve_right (by norm_num)
    exact ⟨by simpa using congrArg Complex.re eq,by simpa using congrArg Complex.im eq⟩
  have orth : inner ℂ b a = 0 := by
    unfold b
    rw [inner_smul_left,horizontal,mul_zero]
  have small : ‖b‖ ≤ ‖c‖ := by
    have squares := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero b a orth
    rw [show b + a = c by unfold a; abel] at squares
    nlinarith [sq_nonneg ‖a‖,norm_nonneg c]
  have length : ‖holomorphicRow s x c‖ = ‖b‖ * ‖g‖ := by
    rw [← normal]
    unfold b
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,norm_smul]
    simp [sq,mul_assoc]
  refine ⟨g,a,b,pair,lower,by unfold a; abel,tangent,orth,⟨t,rfl⟩,small,length,?_⟩
  rw [length]
  nlinarith [mul_le_mul_of_nonneg_left lower (norm_nonneg b)]

-- Bound both real terms of the polarized quarter trace by the
-- operator norm of the real second derivative.
private def mixedTrace (s : X → ℝ) (x u v : X) : ℝ :=
  (p058_l58 s x u v + p058_l58 s x (I • u) (I • v)) / 4

private lemma mixedTrace_bound {M : ℝ} (bound : ‖p058_l58 s x‖ ≤ M) (u v : X) :
    |mixedTrace s x u v| ≤ M * ‖u‖ * ‖v‖ := by
  have term (a b : X) : |p058_l58 s x a b| ≤ M * ‖a‖ * ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact ((p058_l58 s x a).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (((p058_l58 s x).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right bound (norm_nonneg a))) (norm_nonneg b))
  have first := term u v
  have second := term (I • u) (I • v)
  rw [norm_smul,norm_smul,norm_I,one_mul,one_mul] at second
  unfold mixedTrace
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [abs_add_le (p058_l58 s x u v) (p058_l58 s x (I • u) (I • v)),
    abs_nonneg (p058_l58 s x u v)]

-- After removing the nonnegative tangential term, the expansion
-- in (2.7) has precisely three terms with a factor b.
private lemma mixedTrace_lower {M : ℝ} (bound : ‖p058_l58 s x‖ ≤ M)
    (positive : leviTest false s x) {a b c : X} (split : c = a + b)
    (tangent : a ∈ p064_l110 s x) (small : ‖b‖ ≤ ‖c‖) :
    -3 * M * ‖c‖ * ‖b‖ ≤ (p066_l90 s x c c).re := by
  have tangential : 0 ≤ mixedTrace s x a a := by
    by_cases zero : a = 0
    · simp [mixedTrace,zero]
    change 0 ≤ (p058_l58 s x a a + p058_l58 s x (I • a) (I • a)) / 4
    rw [← p068_l03]
    exact positive ⟨a,tangent⟩ zero
  have expansion : (p066_l90 s x c c).re = mixedTrace s x a a +
      mixedTrace s x b c + mixedTrace s x c b - mixedTrace s x b b := by
    rw [p068_l03,split]
    simp only [mixedTrace,smul_add,map_add,add_apply]
    ring
  have Mnonneg := (norm_nonneg (p058_l58 s x)).trans bound
  have bb := (abs_le.mp (mixedTrace_bound bound b b)).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small Mnonneg) (norm_nonneg b))
  rw [expansion]
  linarith [(abs_le.mp (mixedTrace_bound bound b c)).1,
    (abs_le.mp (mixedTrace_bound bound c b)).1]

omit [InnerProductSpace ℂ X] in
private lemma localNormBound {Y : Type} [NormedAddCommGroup Y]
    {f : X → Y} {p : X} (h : ContinuousAt f p) :
    ∀ᶠ x in 𝓝 p, ‖f x‖ < ‖f p‖ + 1 :=
  h.norm.eventually (gt_mem_nhds (lt_add_one _))

theorem p096_l88 [FiniteDimensional ℂ X] {p : X}
    (smooth : ContDiffAt ℝ ∞ s p) (unit : ‖n‖ = 1)
    (testNear : ∀ᶠ x in 𝓝 p, fderiv ℝ s x n = -1 ∧ leviTest false s x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 p, ‖p058_l58 s x‖ ≤ M ∧
      ∀ c : X, -9 * M * ‖c‖ * ‖holomorphicRow s x c‖ ≤ (p066_l90 s x c c).re := by
  let M := ‖p058_l58 s p‖ + 1
  have nonneg : 0 ≤ M := by unfold M; positivity
  have diff : ContDiffAt ℝ 1 (fderiv ℝ s) p :=
    smooth.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have continuity : ContinuousAt (p058_l58 s) p := diff.continuousAt_fderiv (by simp)
  have near := localNormBound (f := p058_l58 s) continuity
  refine ⟨M,nonneg,?_⟩
  filter_upwards [near,testNear] with x bound testAt
  refine ⟨bound.le,fun c => ?_⟩
  obtain ⟨_,a,b,_,_,split,tangent,_,_,small,_,normal⟩ := splitAlongNormal unit testAt.1 c
  have lower := mixedTrace_lower bound.le testAt.2 split tangent small
  linarith [mul_le_mul_of_nonneg_left normal (show 0 ≤ M * ‖c‖ by positivity)]

abbrev NormalLeviEstimate := @p096_l88

end NormalEstimate

section LogBarrier

open Complex
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {s : X → ℝ} {x : X}

def definerBarrier (s : X → ℝ) (A : ℝ) (x : X) := -Real.log (-s x) + A * ‖x‖^2

private lemma logSecondDerivative (smooth : ContDiffAt ℝ 2 s x) (negative : s x < 0)
    (A : ℝ) (v : X) :
    p058_l58 (definerBarrier s A) x v v =
      (fderiv ℝ s x v)^2 / (s x)^2 - p058_l58 s x v v / s x + 2 * A * ‖v‖^2 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.complexToReal
  have first : fderiv ℝ (definerBarrier s A) =ᶠ[𝓝 x] fun y =>
      -((s y)⁻¹ • fderiv ℝ s y) + A • ((2 : ℕ) • innerSL ℝ y) := by
    filter_upwards [smooth.eventually (by simp),smooth.continuousAt.eventually
      (gt_mem_nhds negative)] with y regular below
    have ds := (regular.differentiableAt (by norm_num)).hasFDerivAt
    have dQ : DifferentiableAt ℝ (fun z : X => ‖z‖^2) y := differentiableAt_id.norm_sq ℝ
    unfold definerBarrier
    simp only [Real.log_neg_eq_log]
    erw [fderiv_fun_add (ds.log below.ne).neg.differentiableAt (dQ.const_mul A),
      (ds.log below.ne).neg.fderiv]
    change _ + fderiv ℝ (fun z : X => A • ‖z‖^2) y = _
    rw [fderiv_fun_const_smul dQ,fderiv_norm_sq_apply]
  have derivative : ContDiffAt ℝ 1 (fderiv ℝ s) x := smooth.fderiv_right (by norm_num)
  have factor := (hasDerivAt_inv negative.ne).comp_hasFDerivAt x
    (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have logTerm := (factor.smul derivative.differentiableAt_one.hasFDerivAt).neg
  unfold p058_l58
  rw [first.fderiv_eq]
  let Q : X →L[ℝ] X →L[ℝ] ℝ := A • ((2 : ℕ) • innerSL ℝ)
  erw [fderiv_fun_add logTerm.differentiableAt Q.differentiableAt,logTerm.fderiv,Q.fderiv]
  have self : innerSL ℝ v v = ‖v‖^2 := real_inner_self_eq_norm_sq v
  simp [Q,self,two_smul]
  ring

lemma holomorphicRow_norm_sq (s : X → ℝ) (x v : X) :
    ‖holomorphicRow s x v‖^2 =
      ((fderiv ℝ s x v)^2 + (fderiv ℝ s x (I • v))^2) / 4 := by
  rw [holomorphicRow_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp
  ring

theorem p097_l112 (smooth : ContDiffAt ℝ 2 s x) (negative : s x < 0)
    {M A : ℝ} (estimate : ∀ c : X, -9 * M * ‖c‖ * ‖holomorphicRow s x c‖ ≤
      (p066_l90 s x c c).re) (large : 3^4 * M^2 / 4 ≤ A) (c : X) :
    (p066_l90 (definerBarrier s A) x c c).re =
      ‖holomorphicRow s x c‖^2 / s x ^ 2 + (p066_l90 s x c c).re / |s x| +
        A * ‖c‖^2 ∧
    0 ≤ (p066_l90 (definerBarrier s A) x c c).re := by
  have identity : (p066_l90 (definerBarrier s A) x c c).re =
      ‖holomorphicRow s x c‖^2 / s x ^ 2 + (p066_l90 s x c c).re / |s x| +
        A * ‖c‖^2 := by
    rw [p068_l03,p068_l03,logSecondDerivative smooth negative,
      logSecondDerivative smooth negative,holomorphicRow_norm_sq,
      norm_smul,norm_I,one_mul,abs_of_neg negative]
    ring
  refine ⟨identity,?_⟩
  rw [identity]
  have error := div_le_div_of_nonneg_right (estimate c) (abs_nonneg (s x))
  have polynomial := p098_l03 M A (‖holomorphicRow s x c‖ / |s x|) ‖c‖ large
  rw [div_pow,sq_abs] at polynomial
  simp only [div_eq_mul_inv] at error polynomial ⊢
  linarith

abbrev LogBarrierHessian := @p097_l112

end LogBarrier

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
