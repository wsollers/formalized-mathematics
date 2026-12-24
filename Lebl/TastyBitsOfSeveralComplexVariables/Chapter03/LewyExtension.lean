import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.CartanThullen
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.SmoothDivision
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.BaouendiTreves
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Lewy
import Mathlib.Analysis.Convex.PathConnected

/-!
# Lewy extension (Theorem 3.4.1, pp. 126–127)

We use the compact patch supplied by Baouendi–Trèves, then fill the
negative side by the translated discs of §3.4. The maximum principle
on their sublevel sets makes the same polynomials uniformly Cauchy
on the filled side. The neighborhood must also work for any choice
of defining equation. We handle both orientations before shrinking to
one connected patch. When both Levi signs occur, extend to one side
and then apply the translated-disc proof of the tomato can principle
from p. 77 locally to cross the hypersurface.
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

-- Keep the reference equation on this neighborhood for the continuation
-- argument in part (iii).
private lemma chooseLewyNeighborhood (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ (∃ r, DefinesOn M U r) ∧ ∀ r, DefinesOn M U r →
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
  refine ⟨U,isOpen_ball,center,⟨r,reference⟩,fun s equation f cr positive => ?_⟩
  have hs := equation.atPoint isOpen_ball center point
  -- Restrict the extension on the appropriate side. Its boundary
  -- values come from uniform convergence on the original compact patch.
  obtain ⟨P,limit⟩ := approximate f cr
  rcases uniformAlignment isOpen_ball (convex_ball p ε).isPreconnected reference equation with
    same | opposite
  · exact restrictSide hr hs same center (fun _ h => (small h).2.1) negativeSide positive limit
  · exact restrictSide reverse hs opposite center (fun _ h => (small h).2.2) positiveSide positive limit

/-- Lewy's theorem, part (i), pp. 126–127. The neighborhood is
chosen before either the defining function or the smooth CR trace. -/
theorem theorem_3_4_1_i (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ r, DefinesOn M U r →
      ∀ f, SmoothCR M f → (∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) →
        ∃ F, ContinuousOn F {x ∈ U | r x ≤ 0} ∧ DifferentiableOn ℂ F {x ∈ U | r x < 0} ∧
          EqOn F f (M ∩ U) := by
  obtain ⟨U,op,center,_,extend⟩ := chooseLewyNeighborhood smooth point
  exact ⟨U,op,center,extend⟩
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

-- A continuation patch gives agreement on an open part of the
-- overlap. To identify the branch near p, we show that every sufficiently
-- small ball cuts out a star-shaped negative side. The center is halfway
-- out along a fixed inward normal.
private lemma negativeSideConnected (hr : DefiningFunction ∞ M p r) :
    ∃ δ > (0:ℝ), ∀ s, 0 < s → ball p s ⊆ ball p δ → IsConnected {x ∈ ball p s | r x < 0} := by
  obtain ⟨dr,regular,zero,_⟩ := local_data hr
  let D := fderiv ℝ r p
  have nonzero : D.toLinearMap ≠ 0 :=
    fun h => regular (ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x)
  obtain ⟨v,hv⟩ := LinearMap.surjective nonzero (-1)
  change D v = -1 at hv
  have nv : v ≠ 0 := by intro e; simp [e] at hv
  let w := ‖v‖⁻¹ • v
  have unit : ‖w‖ = 1 := norm_smul_inv_norm nv
  let d := ‖v‖⁻¹
  have hd : 0 < d := inv_pos.mpr (norm_pos_iff.mpr nv)
  have inward : D w = -d := by simp [w,d,hv]
  have strict : HasStrictFDerivAt r D p := dr.hasStrictFDerivAt (by simp)
  obtain ⟨δ,pos,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (strict.isLittleO.def (show 0 < d/8 by positivity))
  refine ⟨δ,pos,fun s radius sub => ?_⟩
  have estimate {x y} (hx : x ∈ ball p s) (hy : y ∈ ball p s) :
      |r x - r y - D (x-y)| ≤ d/8 * ‖x-y‖ := by
    rw [← Real.norm_eq_abs]
    exact small (show (x,y) ∈ closedBall (p,p) δ by
      rw [mem_closedBall,Prod.dist_eq]
      exact max_le (mem_ball.mp (sub hx)).le (mem_ball.mp (sub hy)).le)
  let c := p + (s/2) • w
  have centerDistance : ‖c-p‖ = s/2 := by simp [c,norm_smul,unit,radius.le]
  have center : c ∈ ball p s := by
    rw [mem_ball,dist_eq_norm_sub,centerDistance]
    exact half_lt_self radius
  have linearCenter : D (c-p) = -(s/2)*d := by simp [c,inward]
  have negative : r c < 0 := by
    have bound := (abs_le.mp (estimate center (mem_ball_self radius))).2
    rw [centerDistance,linearCenter,zero] at bound
    nlinarith [mul_pos hd radius]
  -- Approximate the change from x to z by the linear part at p.
  -- Its error is at most d/8 times the step length. The inward
  -- displacement of the center absorbs this and the error at x.
  have star : StarConvex ℝ c {x ∈ ball p s | r x < 0} := by
    rintro x ⟨hx,rx⟩ a b ha hb sum
    let z := a • c + b • x
    have hz : z ∈ ball p s := convex_ball _ _ center hx ha hb sum
    refine ⟨hz,?_⟩
    have pointBound : ‖x-p‖ ≤ s := by rw [← dist_eq_norm_sub]; exact (mem_ball.mp hx).le
    have stepBound : ‖c-x‖ ≤ 2*s := by
      linarith [norm_sub_le_norm_sub_add_norm_sub c p x,norm_sub_rev p x]
    have displacement : z-x = a • (c-x) := by
      unfold z
      rw [show b = 1-a by linarith,sub_smul,one_smul,smul_sub]
      abel
    have linearStep : D (z-x) = a * (D (c-p) - D (x-p)) := by
      rw [displacement,map_smul,smul_eq_mul,← map_sub,sub_sub_sub_cancel_right]
    have right := (abs_le.mp (estimate hz hx)).2
    rw [linearStep,linearCenter,displacement,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at right
    have pointError : d/8 * ‖x-p‖ ≤ d/8 * s := by gcongr
    have stepError : d/8 * (a * ‖c-x‖) ≤ d/8 * (a * (2*s)) := by gcongr
    have lower : r x - D (x-p) ≤ d/8*s := by
      have bound := (abs_le.mp (estimate hx (mem_ball_self radius))).2
      rw [zero] at bound
      linarith
    have combined : r z ≤ b*r x - a*(d*s)/8 := by
      rw [show b = 1-a by linarith]
      linarith only [right,stepError,mul_le_mul_of_nonneg_left lower ha]
    change r z < 0
    rcases ha.eq_or_lt with ha | ha
    · rw [← ha,show b = 1 by linarith] at combined
      linarith
    exact combined.trans_lt (sub_neg.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos hb rx.le) (by positivity)))
  exact (star.isPathConnected ⟨center,negative⟩).isConnected

-- Local form of the tomato can argument on p. 77. We have only
-- a defining equation on a neighborhood, so the edge of the patch
-- need not be a smooth boundary. Translate a contact disc inward
-- before applying the continuity principle.
private lemma localTomatoCan (hr : DefiningFunction ∞ M p r)
    (negative : ∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0)
    (openSide : IsOpen U) (side : ∀ᶠ x in 𝓝 p, x ∈ U ↔ r x < 0) :
    ∃ s > 0, ∃ V, patch U (ball p s) V := by
  obtain ⟨opposite,reverse⟩ := p126_l25 hr
  obtain ⟨v,tangent,positive⟩ := reverse.mp negative
  obtain ⟨L,dL,center,contact⟩ := p126_l38 opposite tangent positive
  obtain ⟨dr,regular,zero,_⟩ := local_data hr
  have nonzero : (fderiv ℝ r p).toLinearMap ≠ 0 :=
    fun h => regular (ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x)
  obtain ⟨w,inwardDerivative⟩ := LinearMap.surjective nonzero (-1)
  change fderiv ℝ r p w = -1 at inwardDerivative
  have inwardNonzero : w ≠ 0 := by intro h; simp [h] at inwardDerivative
  have strict := dr.hasStrictFDerivAt (by simp)
  obtain ⟨ρ,radius,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (strict.isLittleO.def (show 0 < 1/(2*‖w‖) by positivity))
  let Z (q : ℝ × ℂ) := L q.2 + q.1 • w
  have tends : Tendsto Z (𝓝 0) (𝓝 p) := by
    have cl := dL.continuous
    simpa [Z,center] using (show Continuous Z by unfold Z; fun_prop).tendsto 0
  have along : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → r (L z) < 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp contact] with z hz
    exact fun ne => neg_pos.mp (hz ne)
  obtain ⟨R,hR,tube⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((tends.eventually side).and ((tends.eventually (eventually_mem_set.mpr
      (closedBall_mem_nhds p radius))).and ((continuous_snd.tendsto (0:ℝ × ℂ)).eventually along)))
  have info (t) (ht : t ∈ Icc (0:ℝ) R) (z) (hz : z ∈ closedBall (0:ℂ) R) :=
    tube (show (t,z) ∈ closedBall (0:ℝ × ℂ) R by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact max_le ht.2 (mem_closedBall_zero_iff.mp hz))
  -- At every point of the shrunken disc, translating by t • w
  -- changes r by at most −t + t/2. This includes the point of contact.
  have moves (t) (ht : t ∈ Ioc (0:ℝ) R) (z) (hz : z ∈ closedBall (0:ℂ) R) :
      L z + t • w ∈ U := by
    have moved := info t (Ioc_subset_Icc_self ht) z hz
    have atContact := info 0 (left_mem_Icc.mpr hR.le) z hz
    have onDisc : r (L z) ≤ 0 := by
      by_cases h : z = 0
      · simp [h,center,zero]
      exact (atContact.2.2 h).le
    have near : L z ∈ closedBall p ρ := by simpa [Z] using atContact.2.1
    have bound := small (show (L z + t • w,L z) ∈ closedBall (p,p) ρ by
      rw [mem_closedBall,Prod.dist_eq]
      exact max_le (mem_closedBall.mp moved.2.1) (mem_closedBall.mp near))
    change ‖r (L z + t • w) - r (L z) - fderiv ℝ r p (L z + t • w - L z)‖ ≤
      1/(2*‖w‖) * ‖L z + t • w - L z‖ at bound
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,inwardDerivative,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos ht.1,show 1/(2*‖w‖)*(t*‖w‖) = t/2 by
        field_simp [norm_ne_zero_iff.mpr inwardNonzero]] at bound
    apply moved.1.mpr
    change r (L z + t • w) < 0
    linarith [(abs_le.mp bound).2,ht.1]
  let D := Chapter00.UnitDisc
  let g := fun z : ℂ => L ((R:ℂ)*z)
  have parameterBound (z) (hz : z ∈ closure D) : (R:ℂ)*z ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz))
  have half : (1/2 : ℂ) ∈ D := by norm_num [D,Chapter00.p009_l21.1]
  have origin : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have discCenter : g 0 = p := by simp [g,center]
  have inside (z) (hz : z ∈ closure D) (nz : z ≠ 0) : g z ∈ U ∧ r (g z) < 0 := by
    have data := info 0 (left_mem_Icc.mpr hR.le) _ (parameterBound _ hz)
    have neg : r (g z) < 0 := data.2.2 (mul_ne_zero (by exact_mod_cast hR.ne') nz)
    have iff : g z ∈ U ↔ r (g z) < 0 := by simpa [g,Z] using data.1
    exact ⟨iff.mpr neg,neg⟩
  have nonconstant : g (1/2) ≠ g 0 := by
    intro eq
    have neg := (inside _ (subset_closure half) (by norm_num)).2
    rw [eq,discCenter,zero] at neg
    exact lt_irrefl _ neg
  have regularDisc : Differentiable ℂ g := by unfold g; fun_prop
  have disc : p034_l04 g :=
    ⟨⟨regularDisc.differentiableOn,_,half,_,origin,nonconstant⟩,
      regularDisc.continuous.continuousOn⟩
  let t := fun i : ℕ => R * (1 / ((i:ℝ)+1))
  let G := fun i z => g z + t i • w
  have discs (i) : p034_l04 (G i) := by
    have d := regularDisc.add (differentiable_const (t i • w))
    exact ⟨⟨d.differentiableOn,_,half,_,origin,fun eq => nonconstant (add_right_cancel eq)⟩,
      d.continuous.continuousOn⟩
  have interiorDiscs (i) : MapsTo (G i) (closure D) U := by
    have range : t i ∈ Ioc 0 R := by
      refine ⟨by unfold t; positivity,?_⟩
      exact mul_le_of_le_one_right hR.le (div_le_self zero_le_one (by simp))
    exact fun z hz => moves _ range _ (parameterBound _ hz)
  have rim : MapsTo g (frontier D) U := by
    intro z hz
    exact (inside _ (frontier_subset_closure hz)
      (fun eq => by rw [eq,Chapter00.p009_l21.2] at hz; simp at hz)).1
  have parameterLimit : Tendsto t atTop (𝓝 0) := by
    simpa only [t,mul_zero] using (tendsto_const_nhds (x := R) |>.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have uniform : TendstoUniformlyOn G g atTop (closure D) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    have shrink : Tendsto (fun i => t i • w) atTop (𝓝 0) := by
      simpa using parameterLimit.smul (tendsto_const_nhds (x := w))
    filter_upwards [shrink (ball_mem_nhds _ he)] with i hi
    intro z _
    simpa [G,dist_eq_norm_sub] using mem_ball_zero_iff.mp hi
  obtain ⟨s,hs,patches⟩ := theorem_2_1_7 openSide disc discs interiorDiscs rim uniform
  exact ⟨s,hs,patches p ⟨0,subset_closure origin,discCenter⟩⟩

-- The continuation patch supplies equality on an open part of the
-- overlap. The identity theorem propagates it throughout the negative
-- side. Approach the boundary along inward normals to recover the trace.
private lemma acrossBoundary (hr : DefiningFunction ∞ M p r)
    (negative : ∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0)
    (op : IsOpen U) (center : p ∈ U) (equation : DefinesOn M U r) :
    ∃ W ∈ 𝓝 p, IsOpen W ∧ W ⊆ U ∧ ∀ F : Space n → ℂ,
      ContinuousOn F {x ∈ U | r x ≤ 0} → DifferentiableOn ℂ F {x ∈ U | r x < 0} →
      ∃ G, DifferentiableOn ℂ G W ∧ EqOn G F (M ∩ W) := by
  obtain ⟨δ,hδ,connected⟩ := negativeSideConnected hr
  obtain ⟨a,ha,small⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (op.mem_nhds center) (ball_mem_nhds p hδ))
  let A := {x ∈ ball p a | r x < 0}
  have openSide : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,neg⟩
    have c := equation.1.continuousOn.continuousAt (op.mem_nhds (small hx).1)
    exact inter_mem (isOpen_ball.mem_nhds hx) (c.preimage_mem_nhds (gt_mem_nhds neg))
  have side : ∀ᶠ x in 𝓝 p, x ∈ A ↔ r x < 0 := by
    filter_upwards [ball_mem_nhds p ha] with x hx
    exact ⟨fun h => h.2, fun h => ⟨hx,h⟩⟩
  obtain ⟨s,hs,V,extension⟩ := localTomatoCan hr negative openSide side
  -- The ambient ball is a domain of holomorphy, so the continuation
  -- ball supplied for A cannot extend outside it.
  have outer := exercise_2_1_7
    (show Chapter00.p006_l08 (ball p a) from ⟨isOpen_ball,isConnected_ball ha⟩) (convex_ball p a)
  have sub : ball p s ⊆ ball p a :=
    outer.2 _ _ (extension.enlarge (show A ⊆ ball p a from fun _ h => h.1))
  let W := ball p s
  have contained : W ⊆ U := fun _ h => (small (sub h)).1
  refine ⟨W,ball_mem_nhds p hs,isOpen_ball,contained,fun F continuous holo => ?_⟩
  obtain ⟨oV,⟨x,hx⟩,incl,_,extend⟩ := extension
  have onSide : DifferentiableOn ℂ F A := holo.mono (fun _ h => ⟨(small h.1).1,h.2⟩)
  obtain ⟨G,extended,agree⟩ := extend F onSide
  let B := {x ∈ W | r x < 0}
  have overlap : B = A ∩ W := by
    ext y
    exact ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have openOverlap : IsOpen B := by rw [overlap]; exact openSide.inter isOpen_ball
  have connectedOverlap : IsConnected B := connected s hs (fun _ h => (small (sub h)).2)
  have agreement : EqOn G F B := by
    have inBall : B ⊆ W := fun _ h => h.1
    have inSide : B ⊆ A := fun _ h => ⟨sub h.1,h.2⟩
    exact p025_l23 ⟨openOverlap,connectedOverlap⟩
      (of_joint openOverlap (extended.mono inBall)) (of_joint openOverlap (onSide.mono inSide))
      (show x ∈ B by rw [overlap]; exact incl hx) (agree.eventuallyEq_of_mem (oV.mem_nhds hx))
  refine ⟨G,extended,?_⟩
  rintro y ⟨hy,inPatch⟩
  obtain ⟨v,slopes⟩ := (p054_l42 (equation.atPoint op (contained inPatch) hy)).1
  let approach := fun t : ℝ => y + t • (-v)
  have inwardLimit : Tendsto approach (𝓝[>] 0) (𝓝 y) := by
    simpa [approach] using (show Continuous approach by unfold approach; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have inside : ∀ᶠ t in 𝓝[>] 0, approach t ∈ B := by
    filter_upwards [inwardLimit (isOpen_ball.mem_nhds inPatch),slopes] with t ht signs
    exact ⟨ht,signs.1⟩
  have traceLimit : Tendsto (F ∘ approach) (𝓝[>] 0) (𝓝 (F y)) :=
    (continuous y ⟨contained inPatch,((equation.2 y (contained inPatch)).2.mp hy).le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨inwardLimit,inside.mono fun _ h => ⟨contained h.1,h.2.le⟩⟩)
  have extensionLimit :=
    (extended.continuousOn.continuousAt (isOpen_ball.mem_nhds inPatch)).tendsto.comp inwardLimit
  exact tendsto_nhds_unique (extensionLimit.congr' (inside.mono fun _ h => agreement h)) traceLimit

private def bothSigns (r : Space n → ℝ) (p : Space n) :=
  (∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) ∧
  (∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0)

-- Both signs occur for one equation exactly when they occur for
-- every equation. A negative quotient interchanges the two tests.
private lemma mixedIntrinsic (hr : DefiningFunction ∞ M p r) (hs : DefiningFunction ∞ M p s)
    (mixed : bothSigns s p) : bothSigns r p := by
  have cover : p ∈ aligned r s ∪ aligned (fun x => -r x) s := by
    obtain ⟨_,V,nearV,opV,dV,eV⟩ := hr
    obtain ⟨_,W,nearW,opW,dW,eW⟩ := hs
    exact alignmentCover (opV.inter opW)
      (M := M) ⟨dV.mono inter_subset_left,fun x hx => eV x hx.1⟩
      ⟨dW.mono inter_subset_right,fun x hx => eW x hx.2⟩
      ⟨mem_of_mem_nhds nearV,mem_of_mem_nhds nearW⟩
  have flip {a b : Space n → ℝ} (same : p ∈ aligned a b) :
      p ∈ aligned (fun x => -a x) (fun x => -b x) := by
    obtain ⟨q,ratio⟩ := same
    exact ⟨q,ratio.mono fun _ hx => ⟨hx.1,hx.2.1,by simp only [hx.2.2,neg_mul]⟩⟩
  obtain ⟨negR,flipR⟩ := p126_l25 hr
  obtain ⟨negS,flipS⟩ := p126_l25 hs
  have posNegS := flipS.mp mixed.2
  rcases cover with same | opposite
  · exact ⟨samePositiveDirection hr hs same mixed.1,
      flipR.mpr (samePositiveDirection negR negS (flip same) posNegS)⟩
  · have flipped : p ∈ aligned r (fun x => -s x) := by simpa only [neg_neg] using flip opposite
    exact ⟨samePositiveDirection hr negS flipped posNegS,
      flipR.mpr (samePositiveDirection negR hs opposite mixed.1)⟩

-- Use a single neighborhood for all three clauses. When both signs
-- occur, the continuation itself restricts to each of the two sides.
theorem lewyCommonNeighborhood (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ (∃ r, DefinesOn M U r) ∧ ∀ r, DefinesOn M U r → ∀ f, SmoothCR M f →
      ((∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) →
        ∃ F, ContinuousOn F {x ∈ U | r x ≤ 0} ∧ DifferentiableOn ℂ F {x ∈ U | r x < 0} ∧
          EqOn F f (M ∩ U)) ∧
      ((∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) →
        ∃ F, ContinuousOn F {x ∈ U | 0 ≤ r x} ∧ DifferentiableOn ℂ F {x ∈ U | 0 < r x} ∧
          EqOn F f (M ∩ U)) ∧
      ((∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) →
        (∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) →
        ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (M ∩ U)) := by
  obtain ⟨U,op,center,⟨r,equation⟩,extend⟩ := chooseLewyNeighborhood smooth point
  have hr := equation.atPoint op center point
  by_cases mixed : bothSigns r p
  · obtain ⟨W,near,opW,sub,across⟩ := acrossBoundary hr mixed.2 op center equation
    have reference : DefinesOn M W r :=
      ⟨equation.1.mono sub,fun x hx => equation.2 x (sub hx)⟩
    refine ⟨W,opW,mem_of_mem_nhds near,⟨r,reference⟩,fun _ _ f cr => ?_⟩
    obtain ⟨F,continuous,holo,trace⟩ := extend r equation f cr mixed.1
    obtain ⟨G,holomorphic,agree⟩ := across F continuous holo
    have values : EqOn G f (M ∩ W) := agree.trans (trace.mono (inter_subset_inter_right _ sub))
    exact ⟨fun _ => ⟨G,holomorphic.continuousOn.mono (fun _ h => h.1),
        holomorphic.mono (fun _ h => h.1),values⟩,
      fun _ => ⟨G,holomorphic.continuousOn.mono (fun _ h => h.1),
        holomorphic.mono (fun _ h => h.1),values⟩,fun _ _ => ⟨G,holomorphic,values⟩⟩
  refine ⟨U,op,center,⟨r,equation⟩,fun s hs f cr => ⟨extend s hs f cr,
    lewyReverseOn op center point extend hs cr,fun pos neg => ?_⟩⟩
  exact (mixed (mixedIntrinsic hr (hs.atPoint op center point) ⟨pos,neg⟩)).elim

/-- Lewy's theorem, part (iii), pp. 126–127. Both Levi signs give a
holomorphic extension of every smooth CR trace across the hypersurface. -/
theorem theorem_3_4_1_iii (smooth : Hypersurface ∞ M) (point : p ∈ M) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ r, DefinesOn M U r → ∀ f, SmoothCR M f →
      (∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re) →
      (∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) →
      ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (M ∩ U) := by
  obtain ⟨U,op,center,_,all⟩ := lewyCommonNeighborhood smooth point
  exact ⟨U,op,center,fun r eq f cr => (all r eq f cr).2.2⟩
abbrev LewyTwoSidedExtension := @theorem_3_4_1_iii

/-- Exercise 3.4.5, p. 128. On a real-analytic hypersurface with both
Levi signs, every smooth CR function is real-analytic near the point. -/
theorem exercise_3_4_5 (_dimension : 3 ≤ n) (analytic : Hypersurface ω M)
    (hr : DefiningFunction ∞ M p r)
    (positive : ∃ v ∈ ComplexTangent r p, 0 < (ComplexHessian r p v v).re)
    (negative : ∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ f, SmoothCR M f → RegularOnSubset ω (M ∩ U) f := by
  have smooth : Hypersurface ∞ M := by
    intro x hx
    obtain ⟨s,m,V,near,op,regular,level⟩ := analytic x hx
    exact ⟨s,m,V,near,op,regular.of_le (by simp),level⟩
  -- The equation witnessing the signs need only be defined near p.
  -- Transfer them to the equation on the neighborhood from Lewy's theorem.
  obtain ⟨U,op,center,⟨s,equation⟩,lewy⟩ := lewyCommonNeighborhood smooth hr.1
  have signs := mixedIntrinsic (equation.atPoint op center hr.1) hr ⟨positive,negative⟩
  refine ⟨U,op,center,fun f cr => ?_⟩
  obtain ⟨F,holomorphic,agrees⟩ := (lewy s equation f cr).2.2 signs.1 signs.2
  -- Restriction of scalars makes this single holomorphic extension
  -- an ambient real-analytic representative at every point of M ∩ U.
  have realAnalytic := p106_l38_real op holomorphic
  intro x hx
  exact ⟨F,⟨U,op.mem_nhds hx.2,op,fun y hy =>
    (realAnalytic y hy).contDiffAt.contDiffWithinAt⟩,Eventually.of_forall fun _ h => agrees h⟩
abbrev RealAnalyticMixedLeviTraces := @exercise_3_4_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
