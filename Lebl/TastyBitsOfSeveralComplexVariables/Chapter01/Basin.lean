import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Injectivity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Function Set Filter Metric
open scoped Topology
variable {n : ℕ}

namespace Basin

-- Two triangular shears on opposite sides of a scalar contraction give
-- an automorphism with a second fixed point outside the attracting basin.
private def bump (i j : Fin n) (x : Space n) : Space n :=
  (3 * (x j)^2 : ℂ) • Pi.single i (1 : ℂ)

private def shear (c : ℂ) (i j : Fin n) (x : Space n) := x + c • bump i j x

private lemma shear_bij (c : ℂ) {i j : Fin n} (h : i ≠ j) : Bijective (shear c i j) := by
  let g := fun x => x - c • bump i j x
  have hl : LeftInverse g (shear c i j) := by
    intro x
    have e : shear c i j x j = x j := by simp [shear,bump,Pi.single_apply,h.symm]
    have b : bump i j (shear c i j x) = bump i j x := by unfold bump; rw [e]
    change shear c i j x - c • bump i j (shear c i j x) = x
    rw [b,shear,add_sub_cancel_right]
  have hr : RightInverse g (shear c i j) := by
    intro x
    have e : g x j = x j := by simp [g,bump,Pi.single_apply,h.symm]
    have b : bump i j (g x) = bump i j x := by unfold bump; rw [e]
    rw [shear,b]; exact sub_add_cancel _ _
  exact ⟨hl.injective,hr.surjective⟩

private lemma bump_bound (i j : Fin n) (x : Space n) : ‖bump i j x‖ ≤ 3 * ‖x‖^2 := by
  rw [bump,norm_smul,Pi.norm_single,norm_one,mul_one,norm_mul,norm_pow]
  norm_num
  gcongr
  exact norm_le_pi_norm x j

private def small (n : ℕ) : Set (Space n) := ball 0 (1/16)

private def contracts (F : Space n → Space n) :=
  ∀ x ∈ small n, ‖F x‖ ≤ (3/8) * ‖x‖ ∧ ‖(4 : ℂ) • F x - x‖ ≤ 6 * ‖x‖^2

private lemma example_map (i j : Fin n) (h : i ≠ j) :
    ∃ F : Space n → Space n, Differentiable ℂ F ∧ Bijective F ∧ contracts F ∧
      ∃ p ∉ small n, F p = p := by
  let L := fun x : Space n => (4 : ℂ)⁻¹ • x
  let F := shear (4⁻¹) j i ∘ L ∘ shear 1 i j
  have hL : Bijective L := by
    let G := fun x : Space n => (4 : ℂ) • x
    have hl : LeftInverse G L := fun _ => smul_inv_smul₀ (by norm_num) _
    have hr : RightInverse G L := fun _ => inv_smul_smul₀ (by norm_num) _
    exact ⟨hl.injective,hr.surjective⟩
  refine ⟨F,by unfold F shear L bump; fun_prop,
    (shear_bij _ h.symm).comp (hL.comp (shear_bij _ h)),?_,?_⟩
  · intro x hx
    have ht := mem_ball_zero_iff.mp hx
    let u := L (shear 1 i j x)
    have hu : ‖u‖ ≤ (1/2) * ‖x‖ := by
      unfold u L
      rw [norm_smul,norm_inv]
      norm_num
      have hs : ‖shear 1 i j x‖ ≤ ‖x‖ + 3 * ‖x‖^2 :=
        by simpa only [shear,one_smul] using (norm_add_le x (bump i j x)).trans (show ‖x‖ + ‖bump i j x‖ ≤ ‖x‖ + 3 * ‖x‖^2 by linarith [bump_bound i j x])
      nlinarith [norm_nonneg x]
    have hb : ‖bump j i u‖ ≤ 3 * ((1/2) * ‖x‖)^2 :=
      (bump_bound j i u).trans (by gcongr)
    have e : (4 : ℂ) • F x - x = bump i j x + bump j i u := by
      change (4 : ℂ) • (u + (4 : ℂ)⁻¹ • bump j i u) - x = _
      rw [smul_add,show (4 : ℂ) • u = shear 1 i j x from smul_inv_smul₀ (by norm_num) _,
        smul_inv_smul₀ (by norm_num : (4:ℂ) ≠ 0),shear,one_smul]
      abel
    have he : ‖(4 : ℂ) • F x - x‖ ≤ 6 * ‖x‖^2 := by
      rw [e]
      apply (norm_add_le _ _).trans
      nlinarith [bump_bound i j x]
    refine ⟨?_,he⟩
    have h₁ := norm_sub_norm_le ((4 : ℂ) • F x) x
    rw [norm_smul] at h₁
    norm_num at h₁
    nlinarith [norm_nonneg x]
  · let p : Space n := Pi.single i 1 + Pi.single j 1
    refine ⟨p,?_,?_⟩
    · intro hp
      have hi : ‖p i‖ = 1 := by simp [p,Pi.single_apply,h]
      linarith [mem_ball_zero_iff.mp hp,norm_le_pi_norm p i]
    · funext k
      by_cases e : k = i
      · subst k; norm_num [F,L,shear,bump,p,Pi.single_apply,h,h.symm]
      by_cases d : k = j
      · subst k; norm_num [F,L,shear,bump,p,Pi.single_apply,h,h.symm]
      norm_num [F,L,shear,bump,p,Pi.single_apply,h,h.symm,e,d]

variable {F : Space n → Space n}

private def A (F : Space n → Space n) (k : ℕ) (x : Space n) := (4 : ℂ)^k • F^[k] x
private def limit (F : Space n → Space n) (x : Space n) :=
  limUnder atTop fun k => A F k x

private lemma stable (hc : contracts F) {r : ℝ} (hr : r ≤ 1/16) :
    MapsTo F (ball 0 r) (ball 0 r) := by
  intro x hx
  exact mem_ball_zero_iff.mpr ((hc x (ball_subset_ball hr hx)).1.trans_lt
    (by linarith [mem_ball_zero_iff.mp hx,norm_nonneg x]))

private lemma normalized_succ (F : Space n → Space n) (k : ℕ) (x : Space n) :
    A F (k+1) x = (4 : ℂ) • A F k (F x) := by
  rw [A,A,pow_succ',mul_smul,iterate_succ_apply]

-- The normalized iterates stay tangent to the identity with the same
-- quadratic remainder bound. A shift of m steps shrinks differences
-- between these iterates by (4 · (3/8)²)^m.
private lemma remainder (hc : contracts F) (k : ℕ) {x : Space n} (hx : x ∈ small n) :
    ‖A F k x - x‖ ≤ 16 * ‖x‖^2 := by
  induction k generalizing x with
  | zero => simp [A] <;> positivity
  | succ k ih =>
    have h₁ := ih (stable hc le_rfl hx)
    have h₂ : ‖F x‖^2 ≤ ((3/8) * ‖x‖)^2 := by gcongr; exact (hc x hx).1
    rw [normalized_succ,← sub_add_sub_cancel _ ((4 : ℂ) • F x) x,← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    norm_num
    linarith! [(hc x hx).2,sq_nonneg ‖x‖]

private lemma tail_bound (hc : contracts F) (k m : ℕ) {x : Space n} (hx : x ∈ small n) :
    dist (A F (k+m) x) (A F m x) ≤ (9/16 : ℝ)^m * (16 * ‖x‖^2) := by
  induction m generalizing x with
  | zero => simpa [dist_eq_norm_sub,A] using remainder hc k hx
  | succ m ih =>
    rw [Nat.add_succ,normalized_succ,normalized_succ,dist_eq_norm_sub,← smul_sub,
      norm_smul,← dist_eq_norm_sub]
    apply (mul_le_mul_of_nonneg_left (ih (stable hc le_rfl hx)) (norm_nonneg (4 : ℂ))).trans
    calc
      _ ≤ ‖(4 : ℂ)‖ * ((9/16 : ℝ)^m * (16 * ((3/8) * ‖x‖)^2)) := by
        gcongr; exact (hc x hx).1
      _ = _ := by rw [pow_succ]; norm_num; ring

private lemma uniform (hc : contracts F) :
    TendstoUniformlyOn (A F) (limit F) atTop (small n) := by
  have h : UniformCauchySeqOn (A F) atTop (small n) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num)).eventually
      (gt_mem_nhds (half_pos hε))).exists
    have close (k) (hk : m ≤ k) (x) (hx : x ∈ small n) :
        dist (A F k x) (A F m x) < ε/2 := by
      have h₁ : 16 * ‖x‖^2 ≤ 1 := by nlinarith [mem_ball_zero_iff.mp hx,norm_nonneg x]
      rw [← Nat.sub_add_cancel hk]
      exact (tail_bound hc (k-m) m hx).trans_lt
        ((mul_le_of_le_one_right (by positivity) h₁).trans_lt hm)
    refine ⟨m,fun k hk l hl x hx => (dist_triangle _ (A F m x) _).trans_lt ?_⟩
    rw [dist_comm (A F m x)]
    linarith [close k hk x hx,close l hl x hx]
  exact h.tendstoUniformlyOn_of_tendsto fun _ hx => (h.cauchySeq hx).tendsto_limUnder

private lemma linearizes (hc : contracts F) (k : ℕ) {x : Space n} (hx : F^[k] x ∈ small n) :
    limit F x = (4 : ℂ)^k • limit F (F^[k] x) := by
  have ht := ((uniform hc).tendsto_at hx).const_smul ((4 : ℂ)^k)
  apply Tendsto.limUnder_eq
  apply (tendsto_add_atTop_iff_nat (f := fun l => A F l x) k).mp
  convert ht using 1
  funext m
  simp only [A,iterate_add_apply,pow_add,smul_smul]
  rw [mul_comm ((4 : ℂ)^m)]

private lemma local_limit (hd : Differentiable ℂ F) (hc : contracts F) :
    DifferentiableOn ℂ (limit F) (small n) ∧ limit F 0 = 0 ∧
      HasFDerivAt (limit F) (1 : Space n →L[ℂ] Space n) 0 := by
  have ht := uniform hc
  have h (x) (hx : x ∈ small n) : ‖limit F x - x‖ ≤ 16 * ‖x‖^2 :=
    le_of_tendsto (((ht.tendsto_at hx).sub_const x).norm)
      (Eventually.of_forall fun k => remainder hc k hx)
  have h₀ : limit F 0 = 0 := by simpa using h 0 (mem_ball_self (by norm_num))
  refine ⟨(map_iff isOpen_ball).mp ?_,h₀,?_⟩
  · intro i
    have hπ : UniformContinuous (fun x : Space n => x i) :=
      (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).uniformContinuous
    apply holo_limit isOpen_ball (hπ.comp_tendstoUniformlyOn ht).tendstoLocallyUniformlyOn
    intro k
    have d : Differentiable ℂ (A F k) := (hd.iterate k).const_smul ((4 : ℂ)^k)
    exact of_joint isOpen_ball (differentiable_pi.mp d i).differentiableOn
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply Asymptotics.IsBigO.trans_isLittleO _ (Asymptotics.isLittleO_norm_pow_id
      (by decide : 1 < 2))
    refine Asymptotics.isBigO_iff.mpr ⟨16,?_⟩
    filter_upwards [ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ) < 1/16)] with x hx
    simpa [h₀,Real.norm_of_nonneg (sq_nonneg ‖x‖)] using h x hx

private lemma basin_domain (hd : Differentiable ℂ F) (hb : Bijective F) (hc : contracts F)
    {p : Space n} (hp : p ∉ small n) (he : F p = p) : ∃ U : Set (Space n), p046_l04 U := by
  obtain ⟨d,h₀,hL⟩ := local_limit hd hc
  obtain ⟨G,hl,hr⟩ := local_inverse isOpen_ball d (mem_ball_self (by norm_num)) hL
    (fun _ _ h => h)
  rw [h₀] at hr
  have hg : G 0 = 0 := by simpa [h₀] using hl.self_of_nhds
  obtain ⟨r,rpos,hs⟩ := Metric.mem_nhds_iff.mp hl
  let V := ball (0 : Space n) (min r (1/16))
  have sub : V ⊆ small n := ball_subset_ball (min_le_right _ _)
  have stableV : MapsTo F V V := stable hc (min_le_right _ _)
  have inv : LeftInvOn G (limit F) V := fun _ hx => hs (ball_subset_ball (min_le_left _ _) hx)
  let U := ⋃ k : ℕ, F^[k] ⁻¹' V
  have ho : IsOpen U := isOpen_iUnion fun k => isOpen_ball.preimage (hd.iterate k).continuous
  have hn : U ≠ univ := by
    intro e
    obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ U by rw [e]; trivial)
    exact hp (by simpa [iterate_fixed he] using sub hk)
  have hD : definition_1_3_4 U (limit F) := by
    apply (map_iff ho).mpr
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have h := (d.differentiableAt (isOpen_ball.mem_nhds (sub hk))).comp x (hd.iterate k x)
    refine ((h.const_smul ((4 : ℂ)^k)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_ball.preimage (hd.iterate k).continuous).mem_nhds hk] with y hy
    exact linearizes hc k (sub hy)
  have hi : InjOn (limit F) U := by
    intro x hx y hy eq
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨l,hl'⟩ := mem_iUnion.mp hy
    have hx' : F^[k+l] x ∈ V := by rw [add_comm,iterate_add_apply]; exact stableV.iterate l hk
    have hy' : F^[k+l] y ∈ V := by rw [iterate_add_apply]; exact stableV.iterate k hl'
    rw [linearizes hc (k+l) (sub hx'),linearizes hc (k+l) (sub hy')] at eq
    exact hb.1.iterate (k+l) (inv.injOn hx' hy' (smul_right_injective _ (by norm_num) eq))
  have onto : SurjOn (limit F) U univ := by
    intro y _
    have hv : V ∈ 𝓝 (G 0) := by rw [hg]; exact ball_mem_nhds _ (by positivity)
    have ht : Tendsto (fun k : ℕ => ((4 : ℂ)⁻¹)^k • y) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (by norm_num : ‖(4 : ℂ)⁻¹‖ < 1)).smul_const y
    obtain ⟨k,hk,hk'⟩ := (ht.eventually
      (hr.and (hr.self_of_nhds.2.continuousAt.preimage_mem_nhds hv))).exists
    obtain ⟨x,hx⟩ := hb.2.iterate k (G (((4 : ℂ)⁻¹)^k • y))
    have hx' : F^[k] x ∈ V := hx.symm ▸ hk'
    refine ⟨x,mem_iUnion.mpr ⟨k,hx'⟩,?_⟩
    rw [linearizes hc k (sub hx'),hx,hk.1,inv_pow,smul_inv_smul₀ (by norm_num)]
  obtain ⟨H,hf,hh,mf,mh,lf,lh⟩ :=
    p043_l58 ho isOpen_univ hD ⟨mapsTo_univ _ _,hi,onto⟩
  have hU : H '' univ = U := Subset.antisymm mh.image_subset fun x hx =>
    ⟨limit F x,mem_univ _,lf hx⟩
  have conn : IsConnected U := hU ▸ isConnected_univ.image H
    ((map_iff isOpen_univ).mp hh).continuousOn
  exact ⟨U,hn,⟨isOpen_univ,isConnected_univ⟩,⟨ho,conn⟩,H,limit F,hh,hf,mh,mf,lh,lf⟩

end Basin

open Basin in
theorem p046_l03 (hn : 2 ≤ n) : ∃ U : Set (Space n), p046_l04 U := by
  obtain ⟨F,hd,hb,hc,p,hp,he⟩ := example_map (n := n) ⟨0,by omega⟩ ⟨1,by omega⟩
    (by intro e; have := congrArg Fin.val e; simp at this)
  exact basin_domain hd hb hc hp he
abbrev FatouBieberbachExistence := @p046_l03

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
