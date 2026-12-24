import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.LewyExtension
import Mathlib.Algebra.MvPolynomial.Monad

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Set Metric Filter Chapter01 Chapter02
open scoped ContDiff Topology

def saddleDefiner (z : Space 3) := (z 2).im - (‖z 0‖^2 - ‖z 1‖^2)

def p128_l31 := {z : Space 3 | saddleDefiner z = 0}
abbrev SaddleQuadric := p128_l31

private lemma saddle_reg : ContDiff ℝ ∞ saddleDefiner := by
  have d (i : Fin 3) : ContDiff ℝ ∞ (fun z : Space 3 => z i) := by fun_prop
  exact (imCLM.contDiff.comp (d 2)).sub (((contDiff_norm_sq ℂ).comp (d 0)).sub ((contDiff_norm_sq ℂ).comp (d 1)))

private lemma saddle_regular (x : Space 3) : fderiv ℝ saddleDefiner x ≠ 0 := by
  let v : Space 3 := ![0,0,I]
  have a : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have b := ((saddle_reg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 a
  have e : saddleDefiner ∘ (fun t : ℝ => x + t • v) = fun t => saddleDefiner x + t := by
    funext t; simp [saddleDefiner,v,Complex.real_smul]; ring!
  rw [e,zero_smul,add_zero] at b
  intro z
  have c := b.unique ((hasDerivAt_id' _).const_add (saddleDefiner x))
  simp [z] at c

-- The local equation at zero does not constrain data on a second component.
theorem exercise_3_4_4_counterexample :
    ∃ (M : Set (Space 3)) (f : Space 3 → ℂ), 0 ∈ M ∧
      (∀ᶠ x in 𝓝 0, x ∈ M ↔ x ∈ SaddleQuadric) ∧ SmoothCR M f ∧
      (∃ x ∈ M, f x ≠ f 0) ∧ ∀ x ∈ M, ‖f x‖ ≤ ‖f 0‖ := by
  let M := {x | saddleDefiner x = 0 ∨ saddleDefiner x = 1}
  let f (x) : ℂ := if saddleDefiner x = 0 then 1 else 0
  have near (x) (hx : x ∈ M) : ∀ᶠ y in 𝓝 x, y ∈ M ↔ saddleDefiner y = saddleDefiner x := by
    rcases hx with a|a
    · filter_upwards [saddle_reg.continuous.continuousAt.eventually_ne
        (a.trans_ne zero_ne_one)] with y hy
      simp [M,hy,a]
    · filter_upwards [saddle_reg.continuous.continuousAt.eventually_ne
        (a.trans_ne one_ne_zero)] with y hy
      simp [M,hy,a]
  have z : saddleDefiner 0 = 0 := by simp [saddleDefiner]
  refine ⟨M,f,Or.inl z,by simpa [z,SaddleQuadric,p128_l31] using near 0 (Or.inl z),
    ⟨fun x hx => ?_,fun x hx => ?_⟩,⟨![0,0,I],by simp [M,saddleDefiner],
      by simp [f,z,saddleDefiner]⟩,fun x _ => ?_⟩
  · obtain ⟨V,s,o,h⟩ := _root_.mem_nhds_iff.mp (near x hx)
    exact ⟨fun y => saddleDefiner y - saddleDefiner x,hx,V,o.mem_nhds h,o,
      (saddle_reg.sub contDiff_const).contDiffOn,fun y hy =>
        ⟨by rw [fderiv_sub_const]; exact saddle_regular y,(s hy).trans sub_eq_zero.symm⟩⟩
  · refine ⟨fun _ => f x,⟨⟨univ,univ_mem,isOpen_univ,contDiffOn_const⟩,?_⟩,
      fun _ _ _ _ => by simp [p111_l11]⟩
    filter_upwards [near x hx] with y h my
    simp [f,h.mp my]
  · simp only [f,if_pos z,norm_one]; split <;> simp
abbrev DisconnectedSaddleMaximum := exercise_3_4_4_counterexample

-- Dilate the first two coordinates with weight one and the last
-- with weight two. The defining equation scales by t² on both sides.
private def saddleWeight (t : ℝ) (i : Fin 3) : ℂ :=
  if i = 2 then (t:ℂ)^2 else (t:ℂ)

private def saddleDilation (t : ℝ) : Space 3 →L[ℂ] Space 3 :=
  ContinuousLinearMap.pi fun i => saddleWeight t i • ContinuousLinearMap.proj i

private lemma saddleDilation_apply (t : ℝ) (x : Space 3) (i : Fin 3) :
    saddleDilation t x i = saddleWeight t i * x i := rfl

private lemma saddleInvariant (t : ℝ) : MapsTo (saddleDilation t) SaddleQuadric SaddleQuadric := by
  intro x hx
  change saddleDefiner x = 0 at hx
  change saddleDefiner (saddleDilation t x) = 0
  have scale : saddleDefiner (saddleDilation t x) = t^2 * saddleDefiner x := by
    simp [saddleDefiner,saddleDilation_apply,saddleWeight,pow_two]
    ring_nf
    rw [sq_abs]
  rw [scale,hx,mul_zero]

private lemma saddleInverse {t : ℝ} (ht : t ≠ 0) (x : Space 3) :
    saddleDilation t⁻¹ (saddleDilation t x) = x := by
  have nz : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  funext i
  by_cases eq : i = 2 <;> simp [saddleDilation_apply,saddleWeight,eq,nz]

private lemma shrinkSaddle {K V : Set (Space 3)} (compact : IsCompact K)
    (sub : K ⊆ SaddleQuadric) (near : V ∈ 𝓝[SaddleQuadric] (0 : Space 3)) :
    ∃ t : ℝ, 0 < t ∧ MapsTo (saddleDilation t) K V := by
  obtain ⟨W,mem,inside⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  have continuous : Continuous (fun z : ℝ × Space 3 => saddleDilation z.1 z.2) := by
    apply continuous_pi
    intro i
    by_cases eq : i = 2
    · simp only [saddleDilation_apply,saddleWeight,if_pos eq]
      fun_prop
    simp only [saddleDilation_apply,saddleWeight,if_neg eq]
    fun_prop
  have small : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, saddleDilation t x ∈ W := by
    refine compact.eventually_forall_of_forall_eventually fun x _ => ?_
    have zero : saddleDilation 0 x = 0 := by
      funext i
      simp [saddleDilation_apply,saddleWeight]
    apply continuous.continuousAt.preimage_mem_nhds
    simpa only [zero] using mem
  obtain ⟨t,pos,fit⟩ := (eventually_mem_nhdsWithin.and
    (small.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨t,pos,fun x hx => inside ⟨fit x hx,saddleInvariant t (sub hx)⟩⟩

private def rescalePolynomial (t : ℝ) :=
  MvPolynomial.bind₁ fun i => MvPolynomial.C (saddleWeight t i) * MvPolynomial.X i

private lemma rescalePolynomial_eval (t : ℝ) (P : MvPolynomial (Fin 3) ℂ) (x : Space 3) :
    MvPolynomial.eval x (rescalePolynomial t P) = MvPolynomial.eval (saddleDilation t x) P := by
  let substitution := fun i => MvPolynomial.C (saddleWeight t i) * MvPolynomial.X i
  have coordinates : (fun i => MvPolynomial.aeval x (substitution i)) = saddleDilation t x := by
    funext i
    simp [substitution,saddleDilation_apply]
  have h := MvPolynomial.aeval_bind₁ x substitution P
  rw [coordinates] at h
  simpa only [MvPolynomial.aeval_eq_eval,substitution,rescalePolynomial] using h

/-- Exercise 3.4.6(a), p. 128. Apply Baouendi–Trèves at the origin
to the trace pulled back by the inverse dilation. Substituting the
forward dilation in each approximant gives the desired polynomials. -/
theorem exercise_3_4_6_a (K : Set (Space 3)) (sub : K ⊆ SaddleQuadric)
    (compact : IsCompact K) (f : Space 3 → ℂ) (cr : SmoothCR SaddleQuadric f) :
    ∃ P : ℕ → MvPolynomial (Fin 3) ℂ,
      TendstoUniformlyOn (fun j x => MvPolynomial.eval x (P j)) f atTop K := by
  have origin : (0 : Space 3) ∈ SaddleQuadric := by
    simp [SaddleQuadric,p128_l31,saddleDefiner]
  obtain ⟨V,_,_,near,approximate⟩ := theorem_3_3_1 cr.1 origin
  obtain ⟨t,pos,fit⟩ := shrinkSaddle compact sub near
  have data := pullbackCR (saddleDilation t⁻¹) cr.1 (saddleInvariant t⁻¹) cr
  obtain ⟨P,limit⟩ := approximate _ data
  refine ⟨fun j => rescalePolynomial t (P j),Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε positive
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp limit ε positive] with j close x hx
  rw [rescalePolynomial_eval]
  simpa only [Function.comp_apply,saddleInverse pos.ne'] using close _ (fit hx)
abbrev SaddlePolynomialApproximation := exercise_3_4_6_a

private def patch (R : ℝ) := SaddleQuadric ∩ closedBall (0:Space 3) (2*R)

-- Given the other coordinates, one of the first two coordinates can
-- always be enlarged in modulus until equality holds on the entire rim.
private lemma saddle_fill {R : ℝ} (hr : 1 ≤ R) (x : Space 3) (hx : x ∈ ball 0 R) :
    filled (patch R) x := by
  have h (i) : ‖x i‖ < R := (norm_le_pi_norm x i).trans_lt (by simpa [mem_ball] using hx)
  have b := abs_lt.mp ((abs_im_le_norm (x 2)).trans_lt (h 2))
  have mk (i : Fin 3) (d : ℝ) (a : ‖x i‖^2 < d) (c : d ≤ (2*R)^2)
      (q : ∀ z : ℂ, ‖z‖^2 = d → Function.update x i z ∈ SaddleQuadric) :
      filled (patch R) x := by
    let L (z : ℂ) := Function.update x i z
    have pos : 0 < d := (sq_nonneg _).trans_lt a
    have s := Real.sq_sqrt pos.le
    have r := Real.sqrt_pos.mpr pos
    have diff : Differentiable ℂ L := by
      apply differentiable_pi.mpr
      intro j
      by_cases e : j = i
      · subst j; simpa [L] using (differentiable_id : Differentiable ℂ (id : ℂ → ℂ))
      · simpa [L,e] using (differentiable_const (𝕜 := ℂ) (x j) : Differentiable ℂ (fun _ : ℂ => x j))
    refine Or.inr ⟨ball 0 (Real.sqrt d),x i,L,isBounded_ball,subset_closure ?_,diff,
      by simp [L],?_⟩
    · rw [mem_ball,dist_zero_right]; nlinarith [norm_nonneg (x i)]
    · intro z hz
      rw [frontier_ball _ r.ne',mem_sphere,dist_zero_right] at hz
      refine ⟨q z (by rw [hz,s]),mem_closedBall.mpr ?_⟩
      rw [dist_zero_right,pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2*R)]
      intro j
      by_cases e : j = i
      · subst j; simp only [L,Function.update_self,hz]; nlinarith
      · simp only [L,Function.update_of_ne e]; linarith [h j]
  rcases lt_trichotomy (‖x 0‖^2 - ‖x 1‖^2) (x 2).im with a|a|a
  · refine mk 0 ((x 2).im + ‖x 1‖^2) (by linarith)
      (by nlinarith [h 1,norm_nonneg (x 1)]) (fun z hz => ?_)
    simp [SaddleQuadric,p128_l31,saddleDefiner,hz]
  · exact Or.inl ⟨by simp [SaddleQuadric,p128_l31,saddleDefiner,a],
      ball_subset_closedBall (ball_subset_ball (by linarith : R ≤ 2*R) hx)⟩
  · refine mk 1 (‖x 0‖^2 - (x 2).im) (by linarith)
      (by nlinarith [h 0,norm_nonneg (x 0)]) (fun z hz => ?_)
    simp [SaddleQuadric,p128_l31,saddleDefiner,hz]

theorem exercise_3_4_6_b_transfer {f : Space 3 → ℂ}
    (app : ∀ K ⊆ SaddleQuadric, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ P : Space 3 → ℂ, Differentiable ℂ P ∧ ∀ x ∈ K, dist (f x) (P x) < ε) :
    ∃ F, Differentiable ℂ F ∧ EqOn F f SaddleQuadric := by
  have k (R) : IsCompact (patch R) :=
    (isCompact_closedBall _ _).inter_left (isClosed_eq saddle_reg.continuous continuous_const)
  choose P d b using fun j : ℕ => app (patch (j+1)) inter_subset_left (k _) (1/((j:ℝ)+1))
    (by positivity)
  let F (x) := limUnder atTop (fun j => P j x)
  have localF (R : ℝ) (hR : 1 ≤ R) :
      DifferentiableOn ℂ F (ball 0 R) ∧ EqOn F f (ball 0 R ∩ SaddleQuadric) := by
    have a : TendstoUniformlyOn P f atTop (patch R) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop R)] with j hj jR
      intro x hx
      exact (b j x ⟨hx.1,closedBall_subset_closedBall (by linarith : 2*R ≤ 2*((j:ℝ)+1)) hx.2⟩).trans hj
    obtain ⟨G,t,_,g,q⟩ := p127_l32 isOpen_ball Subset.rfl (saddle_fill hR) d a
    have e : EqOn F G (ball 0 R) := fun x hx => (t.tendsto_at hx).limUnder_eq
    exact ⟨g.congr e,fun _ hx => (e hx.1).trans (q ⟨hx.1,hx.2,
      ball_subset_closedBall (ball_subset_ball (by linarith : R ≤ 2*R) hx.1)⟩)⟩
  have inBall (x : Space 3) : x ∈ ball (0:Space 3) (‖x‖+1) := by simp [mem_ball]
  exact ⟨F,fun x => (localF (‖x‖+1) (by simp)).1.differentiableAt (isOpen_ball.mem_nhds (inBall x)),
    fun x hx => (localF (‖x‖+1) (by simp)).2 ⟨inBall x,hx⟩⟩
abbrev SaddleEntireFromApproximation := @exercise_3_4_6_b_transfer

/-- Exercise 3.4.6(b), p. 128. Choose a polynomial from part (a)
on each compact patch. The coordinate discs above carry these
approximations to a single limit on the increasing balls in ℂ³. -/
theorem exercise_3_4_6_b {f : Space 3 → ℂ} (cr : SmoothCR SaddleQuadric f) :
    ∃ F, Differentiable ℂ F ∧ EqOn F f SaddleQuadric := by
  apply exercise_3_4_6_b_transfer
  intro K sub compact ε positive
  obtain ⟨P,limit⟩ := exercise_3_4_6_a K sub compact f cr
  obtain ⟨j,approximation⟩ := (Metric.tendstoUniformlyOn_iff.mp limit ε positive).exists
  exact ⟨_,polynomialEvaluation (P j),approximation⟩
abbrev SaddleEntireExtension := @exercise_3_4_6_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
