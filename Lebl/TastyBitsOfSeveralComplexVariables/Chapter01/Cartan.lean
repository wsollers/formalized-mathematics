import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Asymptotics.Lemmas

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Complex Function Metric Filter
open scoped Topology
variable {n m : ℕ} {U V : Set (Space n)} {F G : Space n → Space n} {a : Space n}

def p037_l14 (U : Set (Space n)) (F : Space n → Space n) :=
  ∃ G, definition_1_4_1 U U F G
abbrev Automorphism := @p037_l14

theorem p037_l15 (hu : IsOpen U) :
    p037_l14 U id ∧ (∀ F G, definition_1_4_1 U U F G → p037_l14 U G) ∧
    ∀ F G, p037_l14 U F → p037_l14 U G → p037_l14 U (F ∘ G) := by
  have hi : definition_1_3_4 U id := (map_iff hu).mpr differentiableOn_id
  refine ⟨⟨id, hi, hi, mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun F G h => ⟨F, h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩, ?_⟩
  rintro F G ⟨H, hf, hh, mf, mh, lf, lh⟩ ⟨K, hg, hk, mg, mk, lg, lk⟩
  exact ⟨K ∘ H, theorem_1_3_5 hu hu hg hf mg, theorem_1_3_5 hu hu hh hk mh,
    mf.comp mg, mk.comp mh, fun x hx => by simp [lf (mg hx), lg hx],
    fun y hy => by simp [lk (mh hy), lh hy]⟩
abbrev AutomorphismGroupOperations := @p037_l15

def p037_l23 (d : ℕ) (P : Space n → ℂ) := ∀ (s : ℂ) z, P (s • z) = s ^ d * P z
abbrev HomogeneousOfDegree := @p037_l23

theorem p037_l25 (d : ℕ) (S : Finset (MultiIndex n)) (c : MultiIndex n → ℂ)
    (h : ∀ α ∈ S, p018_l79 α = d) :
    p037_l23 d (fun z => ∑ α ∈ S, c α * p018_l35 z α) := by
  intro s z
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  simp only [p018_l35, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, show ∑ i, α i = d from h α hα]
  ring
abbrev MonomialDegreeCriterion := @p037_l25

theorem p037_l26 :
    p037_l23 3 (fun z : Space 2 => z 0 ^ 2 * z 1 - I * z 0 ^ 3 + 9 * z 0 * z 1 ^ 2) := by
  intro s z; simp only [Pi.smul_apply, smul_eq_mul]; ring
abbrev CubicHomogeneous := p037_l26

def p037_l27 (d : ℕ) (P : Space n → Space m) :=
  ∀ j, p037_l23 d (fun z => P z j)
abbrev HomogeneousMap := @p037_l27

def p037_l34 (d : ℕ) (c : MultiIndex n → ℂ) (z : Space n) :=
  ∑' α : (p018_l79 (n := n)) ⁻¹' {d}, c α.val * p018_l35 z α.val
abbrev HomogeneousPart := @p037_l34

theorem p037_l28 {c : MultiIndex n → ℂ} {z : Space n} {w : ℂ}
    (h : p019_l57 c a z w) :
    HasSum (fun d => p037_l34 d c (z-a)) w ∧
      ∀ d, ((p018_l79 (n := n)) ⁻¹' {d}).Finite ∧ p037_l23 d (p037_l34 d c) := by
  refine ⟨HasSum.tsum_fiberwise h p018_l79,fun d => ⟨?_,?_⟩⟩
  · refine (Set.finite_range (fun v : Fin n → Fin (d+1) => fun i => (v i).val)).subset ?_
    intro α hα
    suffices ∀ i, α i ≤ d from ⟨fun i => ⟨α i, Nat.lt_succ_of_le (this i)⟩, rfl⟩
    intro i
    change p018_l79 α = d at hα
    rw [← hα]; exact Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  · intro s y
    rw [p037_l34,p037_l34,← tsum_mul_left]
    apply tsum_congr
    intro α
    have he : ∑ i, α.val i = d := α.property
    simp only [p018_l35,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,he]
    ring
abbrev GroupTaylorByDegree := @p037_l28

theorem p038_l41 (hu : IsOpen U) (hb : Bornology.IsBounded U)
    (hf : definition_1_3_4 U F) (hs : MapsTo F U U) :
    ∃ M : ℝ, ∀ k : ℕ, definition_1_3_4 U F^[k] ∧ MapsTo F^[k] U U ∧
      ∀ x ∈ U, p013_l45 (F^[k] x) ≤ M := by
  have h := (hb.isCompact_closure.image (euclid n).continuous).isBounded
  obtain ⟨M, hm⟩ := h.subset_closedBall 0
  refine ⟨M, fun k => ⟨(map_iff hu).mpr (((map_iff hu).mp hf).iterate hs k), hs.iterate k,
    fun x hx => ?_⟩⟩
  simpa [mem_closedBall, norm_euclid] using hm
    (mem_image_of_mem _ (subset_closure (hs.iterate k hx)))
abbrev UniformBoundOnIterates := @p038_l41

-- Read the degree-d part by dividing the error on each complex ray by t^d.
-- The induction keeps the rescaled input as well, so the next substitution
-- need not keep the ray fixed.
open Asymptotics in
theorem p038_l61 {d : ℕ} (hd : 2 ≤ d) {P : Space n → Space n}
    (hp : p037_l27 d P) (hc : Continuous P)
    (h : (fun z => F z - z - P z) =o[𝓝 0] (fun z => ‖z‖ ^ d)) (v : Space n) (k : ℕ) :
    Tendsto (fun t : ℂ => (t^d)⁻¹ • (F^[k] (t • v) - t • v))
      (𝓝[≠] 0) (𝓝 ((k : ℂ) • P v)) := by
  let l := 𝓝[≠] (0 : ℂ)
  have ht : Tendsto (fun t : ℂ => t) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ne : ∀ᶠ t in l, t ≠ 0 := self_mem_nhdsWithin
  have homogeneous (t : ℂ) (z : Space n) : P (t • z) = t^d • P z :=
    funext fun i => hp i t z
  induction k with
  | zero => simpa using (tendsto_const_nhds (x := (0 : Space n)) (f := l))
  | succ k ih =>
    let X (t : ℂ) := F^[k] (t • v)
    let Y (t : ℂ) := t⁻¹ • X t
    have hr : Tendsto (fun t : ℂ => t^(d-1)) l (𝓝 0) := by
      simpa [zero_pow (by omega : d-1 ≠ 0)] using ht.pow (d-1)
    have hy : Tendsto Y l (𝓝 v) := by
      have H := (hr.smul ih).add (tendsto_const_nhds (x := v))
      rw [zero_smul,zero_add] at H
      refine H.congr' ?_
      filter_upwards [ne] with t ht'
      have c : t^(d-1) * (t^d)⁻¹ = t⁻¹ := by
        rw [show t^d = t^(d-1) * t from (pow_sub_one_mul (by omega : d ≠ 0) t).symm]
        field_simp
      rw [smul_smul,c,smul_sub,inv_smul_smul₀ ht',sub_add_cancel]
    have hx : (fun t => t • Y t) =ᶠ[l] X := ne.mono fun t h => smul_inv_smul₀ h _
    have hx₀ : Tendsto X l (𝓝 0) := by simpa using (ht.smul hy).congr' hx
    have hO : X =O[l] (fun t => t) := by
      refine hx.symm.trans_isBigO ?_
      simpa using (isBigO_refl (fun t : ℂ => t) l).smul (hy.isBigO_one ℂ)
    have herr := ((h.comp_tendsto hx₀).trans_isBigO
      (hO.norm_left.pow d)).tendsto_inv_smul_nhds_zero
    have hP : Tendsto (fun t : ℂ => (t^d)⁻¹ • P (X t)) l (𝓝 (P v)) := by
      refine (hc.continuousAt.tendsto.comp hy).congr' ?_
      filter_upwards [ne,hx] with t ht' he
      rw [comp_apply,homogeneous,inv_pow]
    have H := (herr.add hP).add ih
    have e : (0 : Space n) + P v + (k : ℂ) • P v = ((k+1 : ℕ) : ℂ) • P v := by
      rw [Nat.cast_succ,add_smul,one_smul,zero_add,add_comm]
    rw [e] at H
    refine H.congr' ?_
    filter_upwards with t
    simp only [comp_apply,← smul_add,sub_add_cancel,sub_add_sub_cancel,
      X,iterate_succ_apply']
abbrev IterateFirstNonlinearTerm := @p038_l61

-- Apply the quadratic Schwarz bound to every iterate minus the identity.
-- A second Schwarz bound controls the change of this error from x to F x.
private lemma cartan_local (hu : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hd : DifferentiableOn ℂ F U) (hs : MapsTo F U U) (he : F a = a)
    (hf : HasFDerivAt F (1 : Space n →L[ℂ] Space n) a) : F =ᶠ[𝓝 a] id := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds ha)
  obtain ⟨M, hm, hM⟩ := hb.subset_ball_lt 0 a
  let d := min (r / 4) (r ^ 2 / (32 * M))
  have hd₀ : 0 < d := by unfold d; positivity
  have hdr : 2 * d < r := by linarith [show d ≤ r / 4 from min_le_left _ _]
  have hdm : 32 * M * d ≤ r ^ 2 := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let H (k : ℕ) (z : Space n) := F^[k] z - z
  have hD (k) : DifferentiableOn ℂ (H k) (ball a r) :=
    ((hd.iterate hs k).sub differentiableOn_id).mono hsub
  have small (k) (z) (hz : z ∈ ball a (2*d)) : ‖H k z‖ ≤ d/4 := by
    have h0 : H k a = 0 := by simp [H, iterate_fixed he]
    have hder : HasFDerivAt (H k) (0 : Space n →L[ℂ] Space n) a := by
      simpa [H, sub_eq_add_neg, ← ContinuousLinearMap.one_def] using
        (hf.iterate he k).sub (hasFDerivAt_id (𝕜 := ℂ) a)
    have ho : (fun y => H k y - H k a) =o[𝓝 a] (fun y => ‖y - a‖ ^ 1) := by
      simpa [Asymptotics.isLittleO_norm_right] using hder.isLittleO
    have hmap : MapsTo (H k) (ball a r) (closedBall (H k a) (2*M)) := by
      intro y hy
      rw [h0, mem_closedBall_zero_iff, show H k y = F^[k] y - y from rfl, ← dist_eq_norm_sub]
      linarith [dist_triangle (F^[k] y) a y, dist_comm a y,
        mem_ball.mp (hM (hs.iterate k (hsub hy))), mem_ball.mp (hM (hsub hy))]
    have ht := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (hD k) hmap ho
      (ball_subset_ball hdr.le hz)
    rw [h0, dist_zero_right] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (div_le_div_of_nonneg_right (mem_ball.mp hz).le hr.le) 2)
      (by positivity)).trans ?_)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hdm hd₀.le]
  filter_upwards [ball_mem_nhds a (show 0 < d/2 by positivity),
    hf.continuousAt.preimage_mem_nhds (show ball a (d/2) ∈ 𝓝 (F a) by
      rw [he]; exact ball_mem_nhds _ (by positivity))] with x hx hfx
  change F x = x
  by_contra hne
  have hx' : x ∈ ball a (2*d) := ball_subset_ball (by linarith) hx
  have hdx : F x ∈ ball x d := (dist_triangle _ a _).trans_lt (by
    linarith [mem_ball.mp hx, mem_ball.mp (show F x ∈ ball a (d/2) from hfx), dist_comm a x])
  have sub : ball x d ⊆ ball a (2*d) := fun y hy =>
    (dist_triangle _ x _).trans_lt (by linarith [mem_ball.mp hx, mem_ball.mp hy])
  let v := F x - x
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have step (k : ℕ) : ‖H k (F x) - H k x‖ ≤ ‖v‖/2 := by
    have hm' : MapsTo (H k) (ball x d) (closedBall (H k x) (d/2)) := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm_sub]
      linarith [norm_sub_le (H k y) (H k x), small k y (sub hy), small k x hx']
    have he' := dist_le_div_mul_dist_of_mapsTo_ball
      ((hD k).mono (sub.trans (ball_subset_ball hdr.le))) hm' hdx
    rw [dist_eq_norm_sub, dist_eq_norm_sub] at he'
    exact he'.trans_eq (by unfold v; field_simp)
  have err (k : ℕ) : ‖H k x - (k : ℂ) • v‖ ≤ k * (‖v‖/2) := by
    induction k with
    | zero => simp [H]
    | succ k ih =>
      have e : H (k+1) x - ((k+1 : ℕ) : ℂ) • v =
          (H k x - (k : ℂ) • v) + (H k (F x) - H k x) := by
        simp only [H, iterate_succ_apply, Nat.cast_add, Nat.cast_one, add_smul, one_smul, v]
        abel
      rw [e, Nat.cast_add, Nat.cast_one]
      exact (norm_add_le _ _).trans (by linarith [step k])
  obtain ⟨k, hk⟩ := exists_nat_gt (d / ‖v‖)
  have hlow := norm_sub_norm_le ((k : ℂ) • v) (H k x)
  rw [norm_sub_rev ((k : ℂ) • v) (H k x), norm_smul, Complex.norm_natCast] at hlow
  linarith [err k, small k x hx', (div_lt_iff₀ hv).mp hk]

private lemma cartan (hu : Chapter00.p006_l08 U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hd : DifferentiableOn ℂ F U) (hs : MapsTo F U U) (he : F a = a)
    (hf : HasFDerivAt F (1 : Space n →L[ℂ] Space n) a) : EqOn F id U := by
  have h := cartan_local hu.1 hb ha hd hs he hf
  intro x hx; funext j
  exact p025_l23 hu ((map_iff hu.1).mpr hd j)
    ((map_iff hu.1).mpr (differentiableOn_id : DifferentiableOn ℂ id U) j)
    ha (h.mono fun z hz => congrFun hz j) hx

theorem theorem_1_5_1 (hu : Chapter00.p006_l08 U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hf : definition_1_3_4 U F) (hs : MapsTo F U U) (he : F a = a)
    (hJ : p030_l63 F a = 1) : EqOn F id U := by
  rw [matrix_eq hu.1 hf ha, ← LinearMap.toMatrix'_id] at hJ
  have h := LinearMap.toMatrix'.injective hJ
  have e : fderiv ℂ F a = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v
  refine cartan hu hb ha ((map_iff hu.1).mp hf) hs he ?_
  rw [← e]
  exact (((map_iff hu.1).mp hf).differentiableAt (hu.1.mem_nhds ha)).hasFDerivAt
abbrev CartanUniqueness := @theorem_1_5_1

theorem exercise_1_5_1 :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 0 ∧ HasDerivAt f 1 0 ∧ f 1 ≠ 1 := by
  refine ⟨fun z => z + z ^ 2, by fun_prop, by simp, ?_, by norm_num⟩
  simpa [Pi.add_def,Pi.pow_def] using! (hasDerivAt_id' (0 : ℂ)).add ((hasDerivAt_id' (0 : ℂ)).pow 2)
abbrev UnboundedCartanCounterexample := exercise_1_5_1

def p039_l04 (U : Set (Space n)) := Chapter00.p006_l08 U ∧
  ∀ s : ℂ, ‖s‖ = 1 → MapsTo (fun z => s • z) U U
abbrev CircularDomain := @p039_l04

theorem p039_l10 (h : p025_l03 U) : p039_l04 U := by
  refine ⟨h.1, fun s hs z hz => h.2 z hz _ fun i => ?_⟩
  simp [norm_mul, hs]
abbrev ReinhardtImpliesCircular := @p039_l10

theorem exercise_1_5_10_domain (hu : Chapter00.p006_l08 U) (hb : Bornology.IsBounded U)
    (ha : a ∈ U) (hf : p037_l14 U F) (hg : p037_l14 U G) (he : F a = G a)
    (hj : p030_l63 F a = p030_l63 G a) : EqOn F G U := by
  obtain ⟨_, hF, _, mF, _⟩ := hf
  obtain ⟨H, hG, hH, mG, mH, lG, lH⟩ := hg
  have hJ : p030_l63 (H ∘ F) a = 1 := by
    rw [proposition_1_3_6 hu.1 hu.1 hF hH mF ha, he, hj,
      ← proposition_1_3_6 hu.1 hu.1 hG hH mG ha,
      matrix_eq hu.1 (theorem_1_3_5 hu.1 hu.1 hG hH mG) ha]
    have e : H ∘ G =ᶠ[𝓝 a] id :=
      (eventually_mem_set.mpr (hu.1.mem_nhds ha)).mono fun _ hx => lG hx
    rw [e.fderiv_eq, fderiv_id]; exact LinearMap.toMatrix'_id
  have h := theorem_1_5_1 hu hb ha (theorem_1_3_5 hu.1 hu.1 hF hH mF)
    (mH.comp mF) (by simp [he, lG ha]) hJ
  exact fun x hx => (lH (mF hx)).symm.trans (congrArg G (h hx))
abbrev AutomorphismJetOnDomain := @exercise_1_5_10_domain

theorem exercise_1_5_10_counterexample :
    ∃ (U : Set (Space 1)) (a : Space 1) (F : Space 1 → Space 1),
      IsOpen U ∧ Bornology.IsBounded U ∧ a ∈ U ∧ p037_l14 U F ∧ p037_l14 U id ∧
      F a = a ∧ p030_l63 F a = p030_l63 id a ∧ ¬ EqOn F id U := by
  classical
  let A := ball (0 : Space 1) 1
  let B := ball (3 : Space 1) 1
  let U := A ∪ B
  let F := fun x : Space 1 => if x ∈ A then x else 3 + (3 - x)
  have hU : IsOpen U := isOpen_ball.union isOpen_ball
  have ha : (0 : Space 1) ∈ A := mem_ball_self one_pos
  have he (x) (hx : x ∈ B) : x ∉ A := by
    intro h
    have ht := dist_triangle (3 : Space 1) x 0
    have hd : 3 ≤ dist (3 : Space 1) 0 := by
      have h' := dist_le_pi_dist (3 : Space 1) 0 0
      norm_num at h' ⊢
      exact h'
    linarith [mem_ball.mp h,mem_ball.mp hx,dist_comm x (3 : Space 1)]
  have left (x) (hx : x ∈ A) : F x = x := if_pos hx
  have right (x) (hx : x ∈ B) : F x = 3 + (3 - x) := if_neg (he x hx)
  have stable (x) (hx : x ∈ B) : F x ∈ B := by
    rw [right x hx]
    simpa [B,mem_ball,dist_eq_norm_sub,norm_sub_rev] using hx
  have hm : MapsTo F U U := by
    rintro x (hx|hx)
    · rw [left x hx]; exact Or.inl hx
    · exact Or.inr (stable x hx)
  have hinv : LeftInvOn F F U := by
    rintro x (hx|hx)
    · simp [left x hx]
    · rw [right _ (stable x hx),right x hx]; abel
  have heq (x) (hx : x ∈ A) : F =ᶠ[𝓝 x] id :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).mono left
  have hf : definition_1_3_4 U F := by
    apply (map_iff hU).mpr
    rintro x (hx|hx)
    · exact (differentiableAt_id.congr_of_eventuallyEq (heq x hx)).differentiableWithinAt
    · exact ((show DifferentiableAt ℂ (fun x : Space 1 => 3 + (3 - x)) x by fun_prop
        ).congr_of_eventuallyEq ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).mono
          right)).differentiableWithinAt
  refine ⟨U,0,F,hU,isBounded_ball.union isBounded_ball,Or.inl ha,
    ⟨F,hf,hf,hm,hm,hinv,hinv⟩,(p037_l15 hU).1,left _ ha,?_,?_⟩
  · have hx : (0 : Space 1) ∈ U := Or.inl ha
    rw [matrix_eq hU hf hx,matrix_eq hU ((map_iff hU).mpr differentiableOn_id) hx,
      (heq _ ha).fderiv_eq]
  · intro h
    let x : Space 1 := fun _ => 3 + 1/2
    have hx : x ∈ B := (dist_pi_lt_iff one_pos).mpr fun _ => by
      norm_num [x,dist_eq_norm_sub]
    have e : 3 + (3 - x) = x := (right x hx).symm.trans (h (Or.inr hx))
    have := congrFun e 0
    norm_num [x] at this
abbrev DisconnectedJetCounterexample := exercise_1_5_10_counterexample

theorem corollary_1_5_2 (hu : p039_l04 U) (hv : p039_l04 V)
    (hb : Bornology.IsBounded U) (ha : 0 ∈ U) (hf : definition_1_4_1 U V F G)
    (he : F 0 = 0) : EqOn F (fderiv ℂ F 0) U := by
  obtain ⟨hF, hG, mF, mG, lF, lG⟩ := hf
  have df := (map_iff hu.1.1).mp hF
  have dg := (map_iff hv.1.1).mp hG
  have d0 := (df.differentiableAt (hu.1.1.mem_nhds ha)).hasFDerivAt
  have eqv (s : ℂ) (hs : ‖s‖ = 1) (x : Space n) (hx : x ∈ U) : F (s • x) = s • F x := by
    have hs₀ : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; norm_num)
    have hi := hv.2 s⁻¹ (by simp [hs])
    let R := fun z : Space n => s⁻¹ • F (s • z)
    have hR : MapsTo R U V := hi.comp (mF.comp (hu.2 s hs))
    have dR : DifferentiableOn ℂ R U :=
      (df.comp (show Differentiable ℂ (fun z : Space n => s • z) by
        fun_prop).differentiableOn (hu.2 s hs)).const_smul s⁻¹
    have r0 : R 0 = F 0 := by simp [R, he]
    have dr0 : HasFDerivAt R (fderiv ℂ F 0) 0 := by
      have hdf : HasFDerivAt F (fderiv ℂ F 0) (s • (0 : Space n)) := by simpa only [smul_zero] using d0
      convert! (hdf.comp (0 : Space n) ((hasFDerivAt_id (𝕜 := ℂ) (0 : Space n)).const_smul s)
        ).const_smul s⁻¹ using 1
      ext v; simp [map_smul, inv_smul_smul₀ hs₀]
    have hgd := (dg.differentiableAt (hv.1.1.mem_nhds (mF ha))).hasFDerivAt
    have hid : G ∘ F =ᶠ[𝓝 (0 : Space n)] id :=
      (eventually_mem_set.mpr (hu.1.1.mem_nhds ha)).mono fun _ hz => lF hz
    have hid' := (hgd.comp _ d0).unique ((hasFDerivAt_id (𝕜 := ℂ) (0 : Space n)
      ).congr_of_eventuallyEq hid)
    have hg' : HasFDerivAt G (fderiv ℂ G (F 0)) (R 0) := r0.symm ▸ hgd
    have h := cartan hu.1 hb ha (dg.comp dR hR) (mG.comp hR) (by simp [r0, lF ha])
      (by rw [← show (fderiv ℂ G (F 0)).comp (fderiv ℂ F 0) = 1 from hid']
          exact hg'.comp _ dr0)
    have e : R x = F x := (lG (hR hx)).symm.trans (congrArg F (h hx))
    exact (smul_inv_smul₀ hs₀ (F (s • x))).symm.trans (congrArg (s • ·) e)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hu.1.1.mem_nhds ha)
  have hlocal : F =ᶠ[𝓝 (0 : Space n)] ⇑(fderiv ℂ F 0) := by
    filter_upwards [ball_mem_nhds (0 : Space n) hr] with x hx
    let L := fun t : ℂ => t • x
    have hm : MapsTo L (closure Chapter00.UnitDisc) U := by
      rw [Chapter00.UnitDisc, Chapter00.p009_l14, closure_ball _ one_ne_zero]
      intro t ht
      apply hs
      rw [mem_ball_zero_iff, show L t = t • x from rfl, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp ht)).trans_lt
        (mem_ball_zero_iff.mp hx)
    have dl : Differentiable ℂ L := by unfold L; fun_prop
    have dl' : Differentiable ℂ (fun t : ℂ => t • F x) := by fun_prop
    have eq : F ∘ L =ᶠ[𝓝 (0 : ℂ)] (fun t : ℂ => t • F x) :=
      (Complex.eqOn_of_eqOn_frontier (U := Chapter00.UnitDisc) isBounded_ball
        ⟨df.comp dl.differentiableOn (hm.mono_left subset_closure),
          df.continuousOn.comp dl.continuous.continuousOn hm⟩
        ⟨dl'.differentiableOn, dl'.continuous.continuousOn⟩
        (by rw [Chapter00.p009_l21.2]; exact fun t ht => eqv t ht x (hs hx))
        ).eventuallyEq_of_mem (ball_mem_nhds _ one_pos)
    have hl : HasDerivAt L x 0 := by simpa [L] using (hasDerivAt_id' (0 : ℂ)).smul_const x
    have hdf : HasFDerivAt F (fderiv ℂ F 0) (L 0) := by simpa only [L,zero_smul] using d0
    simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const (F x)).congr_of_eventuallyEq eq
      ).unique (hdf.comp_hasDerivAt _ hl)
  intro x hx; funext i
  exact p025_l23 hu.1 (hF i) ((map_iff hu.1.1).mpr
    (fderiv ℂ F 0).differentiable.differentiableOn i) ha (hlocal.mono fun _ h => congrFun h i) hx
abbrev OriginPreservingCircularEquivalence := @corollary_1_5_2

theorem exercise_1_5_6 (hu : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hf : definition_1_3_4 U F) (hs : MapsTo F U U) (he : F a = a)
    {v : Space n} (hv : v ≠ 0) {c : ℂ} (hc : fderiv ℂ F a v = c • v) : ‖c‖ ≤ 1 := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds ha)
  obtain ⟨M, hM⟩ := hb.subset_closedBall a
  have hd := (map_iff hu).mp hf
  let L := fderiv ℂ F a
  have e (k : ℕ) : (L ^ k) v = c ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, show L v = _ from hc,
        smul_smul, pow_succ]
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M/r) h
  have hder := (hd.differentiableAt (hu.mem_nhds ha)).hasFDerivAt.iterate he k
  have hbound := norm_fderiv_le_div_of_mapsTo_ball ((hd.iterate hs k).mono hsub)
    (R₂ := M) (by rw [iterate_fixed he]; exact fun z hz => hM (hs.iterate k (hsub hz))) hr
  have b := ((fderiv ℂ F^[k] a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  rw [hder.fderiv, e, norm_smul, norm_pow] at b
  exact (mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr hv)).not_ge b
abbrev FixedPointEigenvalueBound := @exercise_1_5_6

theorem exercise_1_5_8_a :
    let f := fun t : ℝ => t + t ^ 3 * (1 - t ^ 2) / 4
    BijOn f (Ioo (-1) 1) (Ioo (-1) 1) ∧ f 0 = 0 ∧ HasDerivAt f 1 0 ∧ f (1/2) ≠ 1/2 := by
  intro f
  have hd (x : ℝ) : HasDerivAt f (1 + (3*x^2 - 5*x^4)/4) x := by
    convert! (hasDerivAt_id' x).add ((((hasDerivAt_id' x).pow 3).mul
      (((hasDerivAt_id' x).pow 2).const_sub 1)).div_const 4) using 1
    simp only [Pi.pow_apply]; ring
  have hm : StrictMonoOn f (Icc (-1) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have h : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h.le)]
  have hl : f (-1) = -1 := by norm_num [f]
  have hr : f 1 = 1 := by norm_num [f]
  refine ⟨⟨fun x hx => ⟨hl ▸ hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hx) hx.1,
    hr ▸ hm (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr (by norm_num)) hx.2⟩,
    hm.injOn.mono Ioo_subset_Icc_self, ?_⟩, by norm_num [f], by simpa using hd 0, by norm_num [f]⟩
  have h := intermediate_value_Ioo (f := f) (by norm_num : (-1 : ℝ) ≤ 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
  rw [hl, hr] at h
  exact h
abbrev RealPolynomialAutomorphismCounterexample := exercise_1_5_8_a

theorem exercise_1_5_8_b (a : ℝ) :
    let f := fun t : ℝ => a*t / (1 + (a*t)^2)
    MapsTo f (Ioo (-1) 1) (Ioo (-1) 1) ∧ f 0 = 0 ∧ HasDerivAt f a 0 := by
  intro f
  refine ⟨fun t _ => ?_, by simp [f], ?_⟩
  · have h : 0 < 1 + (a*t)^2 := by positivity
    exact ⟨(lt_div_iff₀ h).mpr (by nlinarith [sq_nonneg (a*t+1/2)]),
      (div_lt_iff₀ h).mpr (by nlinarith [sq_nonneg (a*t-1/2)])⟩
  · have h := (hasDerivAt_id' (0 : ℝ)).const_mul a
    simpa [f,Pi.div_def,Pi.add_def,Pi.pow_def] using! h.div ((h.pow 2).const_add 1) (by norm_num)
abbrev ArbitraryRealMultiplier := exercise_1_5_8_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
