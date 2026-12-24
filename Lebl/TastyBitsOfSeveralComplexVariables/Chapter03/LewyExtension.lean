import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.SmoothDivision
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.BaouendiTreves
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Lewy

/-!
# Lewy extension (Theorem 3.4.1, pp. 126–127)

We use the compact patch supplied by Baouendi–Trèves, then fill the
negative side by the translated discs of §3.4. The maximum principle
on their sublevel sets makes the same polynomials uniformly Cauchy
on the filled side. The neighborhood must also work for any choice
of defining equation. We handle both orientations before shrinking to
one connected patch.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Set Filter Metric Chapter01 Chapter02
open scoped Topology ContDiff
variable {n : ℕ} {M K U : Set (Space n)} {p : Space n} {r s : Space n → ℝ}

/-- Definition 2.2.1 on a prescribed open patch. The function outside
the patch has no role in the equations or in the conclusion. -/
def DefinesOn (M U : Set (Space n)) (r : Space n → ℝ) :=
  ContDiffOn ℝ ∞ r U ∧ ∀ x ∈ U, fderiv ℝ r x ≠ 0 ∧ (x ∈ M ↔ r x = 0)

lemma DefinesOn.atPoint (hr : DefinesOn M U r) (op : IsOpen U) (hp : p ∈ U) (hm : p ∈ M) :
    DefiningFunction ∞ M p r :=
  ⟨hm,U,op.mem_nhds hp,op,hr.1,hr.2⟩

-- The sign of the ratio is locally constant, including across the
-- hypersurface. At a common zero use the smooth quotient from §2.2.
private def aligned (r s : Space n → ℝ) : Set (Space n) :=
  {x | ∃ q : Space n → ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ q y ∧ 0 < q y ∧ s y = r y * q y}

private lemma alignedOpen (r s : Space n → ℝ) : IsOpen (aligned r s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨q,ratio⟩
  exact ratio.eventually_nhds.mono fun _ h => ⟨q,h⟩

private lemma alignmentCover (op : IsOpen U) (hr : DefinesOn M U r) (hs : DefinesOn M U s) :
    U ⊆ aligned r s ∪ aligned (fun x => -r x) s := by
  intro x hx
  have ratio : ∃ q : Space n → ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ q y ∧ q y ≠ 0 ∧
      s y = r y * q y := by
    by_cases hm : x ∈ M
    · exact exercise_2_2_2_a (hr.atPoint op hx hm) (hs.atPoint op hx hm)
    refine ⟨fun z => s z / r z,?_⟩
    have away := (hr.1.continuousOn.continuousAt (op.mem_nhds hx)).eventually_ne
      (mt (hr.2 _ hx).2.mpr hm)
    filter_upwards [op.mem_nhds hx,away] with y hy ne
    have nz := mt (hs.2 _ hy).2.mpr (mt (hr.2 _ hy).2.mp ne)
    exact ⟨(hs.1.contDiffAt (op.mem_nhds hy)).div
      (hr.1.contDiffAt (op.mem_nhds hy)) ne,div_ne_zero nz ne,(mul_div_cancel₀ _ ne).symm⟩
  obtain ⟨q,ratio⟩ := ratio
  have center := ratio.self_of_nhds
  rcases center.2.1.lt_or_gt with neg | pos
  · right
    refine ⟨fun y => -q y,?_⟩
    filter_upwards [ratio,center.1.continuousAt.eventually (gt_mem_nhds neg)] with y hy hn
    exact ⟨hy.1.neg,neg_pos.mpr hn,by rw [neg_mul_neg,hy.2.2]⟩
  · left
    exact ⟨q,(ratio.and (center.1.continuousAt.eventually (lt_mem_nhds pos))).mono
      fun _ h => ⟨h.1.1,h.2,h.1.2.2⟩⟩

-- The two choices are open and cannot overlap. An overlap would force
-- the reference equation to vanish identically near a regular point.
private lemma uniformAlignment (op : IsOpen U) (connected : IsPreconnected U)
    (hr : DefinesOn M U r) (hs : DefinesOn M U s) :
    U ⊆ aligned r s ∨ U ⊆ aligned (fun x => -r x) s := by
  have cover := alignmentCover op hr hs
  by_cases first : U ⊆ aligned r s
  · exact Or.inl first
  right
  intro x hx
  by_contra opposite
  obtain ⟨y,hy,ny⟩ := not_subset.mp first
  obtain ⟨z,hz,⟨a,ha⟩,⟨b,hb⟩⟩ := connected _ _ (alignedOpen _ _) (alignedOpen _ _) cover
    ⟨x,hx,(cover hx).resolve_right opposite⟩ ⟨y,hy,(cover hy).resolve_left ny⟩
  have zero : r =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [ha,hb] with t h₁ h₂
    have e : r t * (a t + b t) = 0 := by
      rw [mul_add,← h₁.2.2,h₂.2.2,neg_mul,neg_add_cancel]
    exact (mul_eq_zero.mp e).resolve_right (add_pos h₁.2.1 h₂.2.1).ne'
  exact (hr.2 z hz).1 (by rw [zero.fderiv_eq,fderiv_fun_const]; rfl)

-- As in Proposition 2.3.6, the normal derivative gives the scale of
-- the tangential Hessian. Here s = r q with q positive, so a positive
-- direction for s also works for r.
private lemma samePositiveDirection (hr : DefiningFunction ∞ M p r)
    (hs : DefiningFunction ∞ M p s) (same : p ∈ aligned r s)
    (positive : ∃ v ∈ ComplexTangent s p, 0 < (ComplexHessian s p v v).re) :
    ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re := by
  obtain ⟨q,ratio⟩ := same
  obtain ⟨dq,pos,_⟩ := ratio.self_of_nhds
  obtain ⟨dr,regular,zero,_⟩ := local_data hr
  have nonzero : (fderiv ℝ r p).toLinearMap ≠ 0 :=
    fun e => regular (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨u,unit⟩ := LinearMap.surjective nonzero 1
  change fderiv ℝ r p u = 1 at unit
  have eq : s =ᶠ[𝓝 p] r * q := ratio.mono fun _ h => h.2.2
  have scale : fderiv ℝ s p u = q p := by
    rw [eq.fderiv_eq,(((dr.differentiableAt (by simp)).hasFDerivAt).mul
      (dq.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [zero,unit]
  obtain ⟨v,hv,positive⟩ := positive
  have tangent : v ∈ ComplexTangent r p := by
    change v ∈ definition_2_2_3 r p ∧ I • v ∈ definition_2_2_3 r p
    rw [exercise_2_2_3 hr hs]
    exact hv
  have factor := tangentHessianScale hr hs unit
  have form : ComplexHessian s p v v = (q p : ℂ) * ComplexHessian r p v v := by
    simp [ComplexHessian,p066_l90,p067_l08,p063_l03,
      factor v tangent.1 v tangent.1,factor _ tangent.2 v tangent.1,
      factor v tangent.1 _ tangent.2,factor _ tangent.2 _ tangent.2,scale]
    ring
  rw [form] at positive
  simp only [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at positive
  exact ⟨v,tangent,(mul_pos_iff_of_pos_left pos).mp positive⟩

-- The approximants in Theorem 3.3.1 are polynomials in the original
-- holomorphic coordinates. Their evaluation uses only sums and products.
lemma polynomialEvaluation (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Space n => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [map_add,Pi.add_def] using! hP.add hQ
  | mul_X P i hP =>
    have coordinate : Differentiable ℂ (fun z : Space n => z i) := by fun_prop
    simpa only [map_mul,MvPolynomial.eval_X,Pi.mul_def] using! hP.mul coordinate

private def lewyTransfer (M K V : Set (Space n)) (p : Space n) (r : Space n → ℝ) :=
  (∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) →
    ∀ (f : Space n → ℂ) (P : ℕ → MvPolynomial (Fin n) ℂ),
      TendstoUniformlyOn (fun j z => MvPolynomial.eval z (P j)) f atTop K →
      ∃ F, ContinuousOn F {x ∈ V | r x ≤ 0} ∧ DifferentiableOn ℂ F {x ∈ V | r x < 0} ∧
        EqOn F f (M ∩ V)

-- For a fixed orientation the disc construction can be made without
-- knowing the trace. When there is no positive direction, this choice
-- of orientation imposes no restriction on the final neighborhood.
private lemma chooseSide (hr : DefiningFunction ∞ M p r) (patch : K ∈ 𝓝[M] p) :
    ∃ V ∈ 𝓝 p, lewyTransfer M K V p r := by
  by_cases positive : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re
  · obtain ⟨V,op,near,transfer⟩ := p127_l35 hr positive patch
    refine ⟨V,op.mem_nhds near,fun _ f P limit => ?_⟩
    exact transfer f _ (fun j => polynomialEvaluation (P j)) limit
  exact ⟨univ,univ_mem,fun pos => (positive pos).elim⟩

private lemma restrictSide {V : Set (Space n)} (hr : DefiningFunction ∞ M p r)
    (hs : DefiningFunction ∞ M p s) (same : U ⊆ aligned r s) (point : p ∈ U) (sub : U ⊆ V)
    (extension : lewyTransfer M K V p r)
    (positive : ∃ v ∈ ComplexTangent s p, 0 < (ComplexHessian s p v v).re)
    {f : Space n → ℂ} {P : ℕ → MvPolynomial (Fin n) ℂ}
    (limit : TendstoUniformlyOn (fun j z => MvPolynomial.eval z (P j)) f atTop K) :
    ∃ F, ContinuousOn F {x ∈ U | s x ≤ 0} ∧ DifferentiableOn ℂ F {x ∈ U | s x < 0} ∧
      EqOn F f (M ∩ U) := by
  have pos := samePositiveDirection hr hs (same point) positive
  obtain ⟨F,continuous,holo,trace⟩ := extension pos f P limit
  refine ⟨F,continuous.mono ?_,holo.mono ?_,trace.mono (inter_subset_inter_right _ sub)⟩
  · rintro x ⟨hx,nonpos⟩
    obtain ⟨q,ratio⟩ := same hx
    obtain ⟨_,hq,eq⟩ := ratio.self_of_nhds
    rw [eq] at nonpos
    exact ⟨sub hx,le_of_not_gt fun hp => nonpos.not_gt (mul_pos hp hq)⟩
  · rintro x ⟨hx,neg⟩
    obtain ⟨q,ratio⟩ := same hx
    obtain ⟨_,hq,eq⟩ := ratio.self_of_nhds
    rw [eq] at neg
    exact ⟨sub hx,lt_of_not_ge fun hp => neg.not_ge (mul_nonneg hp hq.le)⟩

/-- Lewy's theorem, part (i), pp. 126–127. The neighborhood is
chosen before either the defining function or the smooth CR trace. -/
theorem theorem_3_4_1_i (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ r, DefinesOn M U r →
      ∀ f, SmoothCR M f → (∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) →
        ∃ F, ContinuousOn F {x ∈ U | r x ≤ 0} ∧ DifferentiableOn ℂ F {x ∈ U | r x < 0} ∧
          EqOn F f (M ∩ U) := by
  obtain ⟨K,_,_,patch,approximate⟩ := theorem_3_3_1 smooth point
  obtain ⟨r,hr⟩ := smooth p point
  have reverse := (p126_l25 hr).1
  -- Intersect the neighborhoods for both possible signs before
  -- looking at the equation supplied on the final ball.
  obtain ⟨V,nearV,negativeSide⟩ := chooseSide hr patch
  obtain ⟨W,nearW,positiveSide⟩ := chooseSide reverse patch
  obtain ⟨D,nearD,_,regular,level⟩ := hr.2
  obtain ⟨ε,pos,small⟩ := Metric.mem_nhds_iff.mp (inter_mem nearD (inter_mem nearV nearW))
  let U := ball p ε
  have center : p ∈ U := mem_ball_self pos
  have reference : DefinesOn M U r :=
    ⟨regular.mono (fun _ h => (small h).1),fun x hx => level x (small hx).1⟩
  refine ⟨U,isOpen_ball,center,fun s equation f cr positive => ?_⟩
  have hs := equation.atPoint isOpen_ball center point
  -- Restrict the extension on the appropriate side. Its boundary
  -- values come from uniform convergence on the original compact patch.
  obtain ⟨P,limit⟩ := approximate f cr
  rcases uniformAlignment isOpen_ball (convex_ball p ε).isPreconnected reference equation with
    same | opposite
  · exact restrictSide hr hs same center (fun _ h => (small h).2.1) negativeSide positive limit
  · exact restrictSide reverse hs opposite center (fun _ h => (small h).2.2) positiveSide positive limit
abbrev LewyNegativeSide := @theorem_3_4_1_i

lemma DefinesOn.neg (hr : DefinesOn M U r) : DefinesOn M U (fun x => -r x) := by
  refine ⟨hr.1.neg,fun x hx => ?_⟩
  simpa [fderiv_fun_neg] using hr.2 x hx

-- The reduction works on every patch with property (i). In particular
-- the two assertions hold on the same neighborhood of the given point.
lemma lewyReverseOn (op : IsOpen U) (center : p ∈ U) (point : p ∈ M)
    (extend : ∀ s, DefinesOn M U s → ∀ f, SmoothCR M f →
      (∃ v ∈ ComplexTangent s p, 0 < (ComplexHessian s p v v).re) →
        ∃ F, ContinuousOn F {x ∈ U | s x ≤ 0} ∧ DifferentiableOn ℂ F {x ∈ U | s x < 0} ∧
          EqOn F f (M ∩ U))
    (equation : DefinesOn M U r) {f : Space n → ℂ} (cr : SmoothCR M f)
    (negative : ∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) :
    ∃ F, ContinuousOn F {x ∈ U | 0 ≤ r x} ∧ DifferentiableOn ℂ F {x ∈ U | 0 < r x} ∧
      EqOn F f (M ∩ U) := by
  have positive := (p126_l25 (equation.atPoint op center point)).2.mp negative
  simpa only [neg_nonpos,neg_neg_iff_pos] using extend _ equation.neg f cr positive

/-- Lewy's theorem, part (ii), p. 126. A negative Levi direction
gives holomorphic extension to the positive side, continuous up to M. -/
theorem theorem_3_4_1_ii (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ r, DefinesOn M U r →
      ∀ f, SmoothCR M f → (∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) →
        ∃ F, ContinuousOn F {x ∈ U | 0 ≤ r x} ∧ DifferentiableOn ℂ F {x ∈ U | 0 < r x} ∧
          EqOn F f (M ∩ U) := by
  obtain ⟨U,op,center,extend⟩ := theorem_3_4_1_i smooth point
  exact ⟨U,op,center,fun _ equation _ cr => lewyReverseOn op center point extend equation cr⟩
abbrev LewyPositiveSide := @theorem_3_4_1_ii

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
