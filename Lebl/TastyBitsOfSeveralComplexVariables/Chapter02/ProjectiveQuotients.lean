import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.ThinSets
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Cartan
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Polynomial representatives in Exercise 2.1.12(b)

Lebl gives no hint for this part. The supplied proof takes a regular point
`a` and studies the pencil `a + t • v`. A generic member has a meromorphic
restriction and, for regular `v`, a finite limit at infinity. Clear the
finitely many poles and apply Liouville to obtain a rational function of
`t`. Its denominator gives a recurrence for the homogeneous parts of the
Taylor series at `a`. Polynomial elimination in the direction variables
turns this recurrence into one polynomial pair on the original open set.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Filter Metric Complex
open scoped Topology
variable {n : ℕ} {U : Set (Space n)} {g h : Space n → ℂ}

private lemma inverseLimit : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

-- Taking (f(z) - f(0))/z lowers the power needed to control growth at
-- infinity. The value at zero is supplied by the removable singularity.
private lemma entirePolynomial {f : ℂ → ℂ} {c : ℂ} (d : ℕ)
    (df : Differentiable ℂ f)
    (lim : Tendsto (fun z : ℂ => z⁻¹ ^ d * f z) (cocompact ℂ) (𝓝 c)) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, P.eval z = f z := by
  induction d generalizing f with
  | zero =>
    have constant := df.eq_const_of_tendsto_cocompact (c := c) (by simpa using lim)
    exact ⟨Polynomial.C c,by simp [constant]⟩
  | succ d ih =>
    have slopeDiff : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr df.differentiableOn)
    have constantLimit : Tendsto (fun z : ℂ => z⁻¹ ^ (d+1) * f 0) (cocompact ℂ) (𝓝 0) := by
      simpa using (inverseLimit.pow (d+1)).mul_const (f 0)
    have newLimit : Tendsto (fun z : ℂ => z⁻¹ ^ d * dslope f 0 z) (cocompact ℂ) (𝓝 c) := by
      refine (show Tendsto _ _ (𝓝 c) from (sub_zero c) ▸ lim.sub constantLimit).congr' ?_
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      rw [dslope_of_ne _ (show z ≠ 0 from hz), slope_def_field,sub_zero,pow_succ]
      ring
    obtain ⟨P,hP⟩ := ih slopeDiff newLimit
    refine ⟨Polynomial.X * P + Polynomial.C (f 0),fun z => ?_⟩
    simpa [hP] using (show (z - 0) • dslope f 0 z + f 0 = f z by rw [sub_smul_dslope,sub_add_cancel])

-- Multiplying by a sufficient power of z - a removes one singularity.
-- The ratio (z - a)/z tends to one, so the induction retains a finite limit.
private lemma clearPoles {f : ℂ → ℂ} {c : ℂ} {S : Set ℂ} (finite : S.Finite)
    (mer : ∀ z, MeromorphicAt f z) (regular : ∀ z ∉ S, AnalyticAt ℂ f z)
    (d : ℕ) (lim : Tendsto (fun z : ℂ => z⁻¹ ^ d * f z) (cocompact ℂ) (𝓝 c)) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z : ℂ, P.eval z = Q.eval z * f z := by
  induction S, finite using Set.Finite.induction_on generalizing f d with
  | empty =>
    obtain ⟨P,hP⟩ := entirePolynomial d (fun z => (regular z (by simp)).differentiableAt) lim
    exact ⟨P,1,one_ne_zero,by simp [hP]⟩
  | @insert a S ha finite ih =>
    obtain ⟨k,removed⟩ := mer a
    let F (z : ℂ) := (z-a)^k * f z
    have poly (z : ℂ) : AnalyticAt ℂ (fun w => (w-a)^k) z :=
      (analyticAt_id.sub analyticAt_const).pow _
    have newRegular (z) (hz : z ∉ S) : AnalyticAt ℂ F z := by
      by_cases e : z = a
      · subst z; exact removed
      · exact (poly z).mul (regular z (by simp [e,hz]))
    have ratio : Tendsto (fun z : ℂ => z⁻¹ * (z-a)) (cocompact ℂ) (𝓝 1) := by
      refine (show Tendsto (fun z : ℂ => 1 - z⁻¹ * a) (cocompact ℂ) (𝓝 1) by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (inverseLimit.mul_const a)).congr' ?_
      filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
      rw [mul_sub,inv_mul_cancel₀ (show z ≠ 0 from hz)]
    have newLimit : Tendsto (fun z : ℂ => z⁻¹ ^ (k+d) * F z) (cocompact ℂ) (𝓝 c) := by
      have t := (ratio.pow k).mul lim
      rw [one_pow, one_mul] at t
      refine t.congr fun z => ?_
      simp only [F,pow_add,mul_pow]; ring
    obtain ⟨P,Q,hQ,e⟩ := ih (f := F) (fun z => (poly z).meromorphicAt.mul (mer z)) newRegular
      (k+d) newLimit
    refine ⟨P,Q * (Polynomial.X - Polynomial.C a)^k,
      mul_ne_zero hQ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)),fun z => ?_⟩
    simp [e,F,mul_assoc]

private lemma rationalOnLine {f : ℂ → ℂ} {c : ℂ}
    (mer : ∀ z, MeromorphicAt f z)
    (outside : ∀ᶠ z in cocompact ℂ, AnalyticAt ℂ f z)
    (lim : Tendsto f (cocompact ℂ) (𝓝 c)) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ z : ℂ, P.eval z = Q.eval z * f z := by
  obtain ⟨K,hK,regularOutside⟩ := mem_cocompact.mp outside
  have inside : MeromorphicOn f K := fun z _ => mer z
  apply clearPoles (hK.finite_sdiff_of_mem_codiscreteWithin
    inside.eventually_codiscreteWithin_analyticAt) mer _ 0 (c := c) (by simpa)
  intro z hz
  by_cases e : z ∈ K
  · exact Classical.byContradiction fun bad => hz ⟨e,bad⟩
  · exact regularOutside e

-- The density condition is the one in the definition on p. 27, applied
-- to the single holomorphic pair supplied by the exercise.
private structure ProjectiveData (U : Set (Space n)) (g h : Space n → ℂ) where
  op : IsOpen U
  numerator : DifferentiableOn ℂ g U
  denominator : DifferentiableOn ℂ h U
  dense : U ⊆ closure {z | z ∈ U ∧ h z ≠ 0}
  meets : ∀ z : Space n, z ≠ 0 → ∃ t : ℂ, t • z ∈ U
  invariant : ∀ z ∈ U, h z ≠ 0 → ∀ t : ℂ, t ≠ 0 → t • z ∈ U →
      h (t • z) ≠ 0 → g (t • z) / h (t • z) = g z / h z

private def regularSet (U : Set (Space n)) (h : Space n → ℂ) :=
  {z | z ∈ U ∧ h z ≠ 0}

-- Choose one regular representative of a direction if available.
-- The value at any other representative agrees by scale invariance.
private def directionalValue (U : Set (Space n)) (g h : Space n → ℂ) (z : Space n) : ℂ := by
  classical
  exact if e : ∃ t : ℂ, t ≠ 0 ∧ t • z ∈ regularSet U h then
    g (e.choose • z) / h (e.choose • z) else 0

namespace ProjectiveData
variable (p : ProjectiveData U g h)
include p

private lemma regularOpen : IsOpen (regularSet U h) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,ne⟩
  exact inter_mem (p.op.mem_nhds hz)
    ((p.denominator.differentiableAt (p.op.mem_nhds hz)).continuousAt.eventually_ne ne)

private lemma quotientDiff : DifferentiableOn ℂ (g/h) (regularSet U h) := by
  intro x hx
  rw [div_eq_mul_inv]
  exact ((p.numerator.differentiableAt (p.op.mem_nhds hx.1)).mul
    ((p.denominator.differentiableAt (p.op.mem_nhds hx.1)).inv hx.2)).differentiableWithinAt

private lemma value {z : Space n} {t : ℂ} (ne : t ≠ 0) (reg : t • z ∈ regularSet U h) :
    directionalValue U g h z = g (t • z) / h (t • z) := by
  have witness : ∃ t : ℂ, t ≠ 0 ∧ t • z ∈ regularSet U h := ⟨t,ne,reg⟩
  unfold directionalValue
  rw [dif_pos witness]
  have same : (witness.choose / t) • (t • z) = witness.choose • z := by
    rw [smul_smul,div_mul_cancel₀ _ ne]
  simpa only [same] using p.invariant _ reg.1 reg.2 (witness.choose / t)
    (div_ne_zero witness.choose_spec.1 ne) (by rw [same]; exact witness.choose_spec.2.1)
    (by rw [same]; exact witness.choose_spec.2.2)

private lemma valueHere {z : Space n} (reg : z ∈ regularSet U h) :
    directionalValue U g h z = g z / h z := by
  simpa using p.value (z := z) one_ne_zero (by simpa)

private lemma goodParameters (a : Space n) (t c : ℂ) (ht : t ≠ 0) (hc : c ≠ 0) :
    Dense {v | c • line a v t ∈ interior Uᶜ ∪ regularSet U h} := by
  let chart : Space n ≃ₜ Space n := ((Homeomorph.smulOfNeZero t ht).trans
    (Homeomorph.addLeft a)).trans (Homeomorph.smulOfNeZero c hc)
  apply dense_iff_inter_open.mpr
  intro W ow nw
  have openImage := chart.isOpenMap W ow
  by_cases meets : ((chart '' W) ∩ U).Nonempty
  · obtain ⟨z,hz,hu⟩ := meets
    obtain ⟨y,⟨v,hv,rfl⟩,hy⟩ := (_root_.mem_closure_iff.mp (p.dense hu)) (chart '' W) openImage hz
    exact ⟨v,hv,Or.inr hy⟩
  · obtain ⟨v,hv⟩ := nw
    refine ⟨v,hv,Or.inl (interior_maximal (show chart '' W ⊆ Uᶜ from ?_) openImage (mem_image_of_mem _ hv))⟩
    exact fun y hy hu => meets ⟨y,hy,hu⟩

omit p in
private lemma sample {r : ℕ → ℂ} (dense : DenseRange r) {z : ℂ} {S : Set ℂ} (near : S ∈ 𝓝 z) :
    ∃ i, r i ≠ 0 ∧ r i ∈ S := by
  obtain ⟨W,sub,openW,center⟩ := _root_.mem_nhds_iff.mp near
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ W, y ≠ 0 := by
    by_cases hz : z = 0
    · subst z
      exact ((eventually_mem_set.mpr (openW.mem_nhds center) |>.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
    · exact ⟨z,center,hz⟩
  obtain ⟨i,hi,hi'⟩ := dense.exists_mem_open (openW.sdiff (isClosed_singleton (x := (0 : ℂ))))
    ⟨y,hy,hy'⟩
  exact ⟨i,hi',sub hi⟩

-- Use a countable dense set of parameter values and rescalings. For a
-- direction passing all these tests, the denominator on each sampled
-- chart cannot vanish on a whole subdisc. The remaining zeros are isolated.
private lemma meromorphicLines {a : Space n} (baseRegular : a ∈ regularSet U h) :
    ∃ W : ℕ × ℕ → Set (Space n), (∀ i, IsOpen (W i)) ∧ (∀ i, Dense (W i)) ∧
      ∀ v ∈ ⋂ i, W i, ∀ t, MeromorphicAt (directionalValue U g h ∘ line a v) t := by
  obtain ⟨r,samplesDense⟩ := TopologicalSpace.exists_dense_seq ℂ
  let W (i : ℕ × ℕ) := {v : Space n | r i.1 ≠ 0 → r i.2 ≠ 0 →
    r i.2 • line a v (r i.1) ∈ interior Uᶜ ∪ regularSet U h}
  refine ⟨W,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    by_cases zeroTime : r i = 0
    · simp [W,zeroTime]
    by_cases zeroScale : r j = 0
    · simp [W,zeroScale]
    simp only [W,zeroTime,zeroScale,ne_eq,not_false_eq_true,true_implies]
    exact (isOpen_interior.union p.regularOpen).preimage
      (show Continuous (fun v : Space n => r j • line a v (r i)) by unfold line; fun_prop)
  · rintro ⟨i,j⟩
    by_cases zeroTime : r i = 0
    · simp [W,zeroTime]
    by_cases zeroScale : r j = 0
    · simp [W,zeroScale]
    simpa [W,zeroTime,zeroScale] using p.goodParameters a (r i) (r j) zeroTime zeroScale
  intro v hv t
  -- If a line runs through the missing origin, it has constant direction
  -- on the punctured parameter disc.
  by_cases e : line a v t = 0 ∧ (0 : Space n) ∉ U
  · refine (MeromorphicAt.const (g a / h a) t).congr ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have timeNonzero : t ≠ 0 := by
      rintro rfl
      exact e.2 ((show a = 0 by simpa [line] using e.1) ▸ baseRegular.1)
    have hs' : s ≠ t := hs
    have multiple : line a v s = ((t-s)/t) • a := by
      have throughZero := eq_neg_of_add_eq_zero_left (show a + t • v = 0 from e.1)
      rw [line,throughZero,smul_neg,smul_smul,div_mul_cancel₀ _ timeNonzero,sub_smul]
      abel
    have ne := div_ne_zero (sub_ne_zero.mpr hs'.symm) timeNonzero
    have recoverBase : ((t-s)/t)⁻¹ • line a v s = a := by rw [multiple,inv_smul_smul₀ ne]
    simpa only [Function.comp_apply,recoverBase] using (p.value (z := line a v s)
      (inv_ne_zero ne) (by rwa [recoverBase])).symm
  obtain ⟨c,hc⟩ : ∃ c : ℂ, c • line a v t ∈ U := by
    by_cases he : line a v t = 0
    · exact ⟨1,by simpa [he] using (not_not.mp (fun h => e ⟨he,h⟩))⟩
    · exact p.meets _ he
  obtain ⟨j,hj,hc'⟩ := sample samplesDense
    ((show ContinuousAt (fun u : ℂ => u • line a v t) c by fun_prop).preimage_mem_nhds
      (p.op.mem_nhds hc))
  let z (s : ℂ) := r j • line a v s
  have dz : Differentiable ℂ z := by unfold z line; fun_prop
  have inChart : z ⁻¹' U ∈ 𝓝 t := dz.continuous.continuousAt.preimage_mem_nhds
    (p.op.mem_nhds hc')
  have analyticDen := (p.denominator.comp dz.differentiableOn (mapsTo_preimage _ _)).analyticAt inChart
  have analyticNum := (p.numerator.comp dz.differentiableOn (mapsTo_preimage _ _)).analyticAt inChart
  refine (analyticNum.meromorphicAt.div analyticDen.meromorphicAt).congr ?_
  rcases analyticDen.eventually_eq_zero_or_eventually_ne_zero with bad | good
  · obtain ⟨i,hi,hi',hz⟩ := sample samplesDense (inter_mem inChart bad)
    rcases mem_iInter.mp hv (i,j) hi hj with out | yes
    · exact (interior_subset out hi').elim
    · exact (yes.2 hz).elim
  · filter_upwards [good,mem_nhdsWithin_of_mem_nhds inChart] with s hs hs'
    exact (p.value hj (z := line a v s) ⟨hs',hs⟩).symm

private lemma rationalLines {a v : Space n} (regularAtInfinity : v ∈ regularSet U h)
    (mer : ∀ t, MeromorphicAt (directionalValue U g h ∘ line a v) t) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      ∀ t : ℂ, P.eval t = Q.eval t * directionalValue U g h (line a v t) := by
  -- At infinity, rescale the line into the ordinary holomorphic chart at v.
  let z (t : ℂ) := t⁻¹ • a + v
  have lim : Tendsto z (cocompact ℂ) (𝓝 v) := by simpa [z] using (inverseLimit.smul_const a).add_const v
  have reg := lim.eventually (p.regularOpen.mem_nhds regularAtInfinity)
  have ne : ∀ᶠ t in cocompact ℂ, t ≠ 0 := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
  have chartEquality : (directionalValue U g h ∘ line a v) =ᶠ[cocompact ℂ] ((g / h) ∘ z) := by
    filter_upwards [reg,ne] with t ht hn
    have rescale : t⁻¹ • line a v t = z t := by rw [line,smul_add,inv_smul_smul₀ hn]
    simpa only [rescale,Function.comp_apply,Pi.div_apply] using
      p.value (z := line a v t) (inv_ne_zero hn) (by rwa [rescale])
  have quotientHolomorphic : DifferentiableOn ℂ (g/h) (regularSet U h) := p.quotientDiff
  apply rationalOnLine mer _ (((quotientHolomorphic.continuousOn.continuousAt
    (p.regularOpen.mem_nhds regularAtInfinity)).tendsto.comp lim).congr' chartEquality.symm)
  have dz : DifferentiableOn ℂ z {0}ᶜ := by
    intro t ht
    have ht' : t ≠ 0 := ht
    unfold z; fun_prop
  have chartHolomorphic := quotientHolomorphic.comp (dz.mono (inter_subset_left (t := z ⁻¹' regularSet U h)))
    (fun _ h => h.2)
  have sub : ({0}ᶜ ∩ z ⁻¹' regularSet U h) ∈ cocompact ℂ := inter_mem ne reg
  obtain ⟨K,hK,outside⟩ := mem_cocompact.mp (inter_mem sub chartEquality)
  filter_upwards [hK.compl_mem_cocompact] with t ht
  have outsideK := hK.isClosed.isOpen_compl.mem_nhds ht
  exact (chartHolomorphic.analyticAt (mem_of_superset outsideK (fun _ hz => (outside hz).1))).congr
    (EventuallyEq.symm (eventually_of_mem outsideK (fun _ hz => (outside hz).2)))

end ProjectiveData

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

-- Regroup the Taylor series by total degree as on p. 37. Each finite
-- homogeneous part supplies the corresponding polynomial in the direction.
private lemma directionalSeries {f : Space n → ℂ} {a : Space n}
    (op : IsOpen U) (df : DifferentiableOn ℂ f U) (ha : a ∈ U) :
    ∃ A : ℕ → Poly n, ∀ v : Space n, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasSum (fun j => t^j * MvPolynomial.eval v (A j)) (f (line a v t)) := by
  obtain ⟨r,hr,closedBallSubset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds ha)
  let b : Radius n := ⟨fun _ => r, fun _ => hr⟩
  have sub : closure (definition_1_1_1 a b) ⊆ U := by
    rw [show definition_1_1_1 a b = ball a r from p013_l21 a hr]
    exact closure_ball_subset_closedBall.trans closedBallSubset
  have taylor := (theorem_1_2_1 (df.continuousOn.mono sub)
    (of_joint (box_open a b) (df.mono (subset_closure.trans sub)))).1
  have nearCenter := (box_open a b).mem_nhds (show a ∈ definition_1_1_1 a b from fun _ => mem_ball_self hr)
  have homogeneous := (p037_l28 (taylor a (mem_of_mem_nhds nearCenter))).2
  let c := p022_l31 f a
  have pieces (j : ℕ) : ∃ P : Poly n, ∀ v, MvPolynomial.eval v P = p037_l34 j c v := by
    letI := (homogeneous j).1.fintype
    refine ⟨∑ α : (p018_l79 (n := n)) ⁻¹' {j}, MvPolynomial.C (c α.val) *
      ∏ i, MvPolynomial.X i ^ α.val i,fun v => ?_⟩
    simp [p037_l34,p018_l35,tsum_fintype]
  choose A hA using pieces
  refine ⟨A,fun v => ?_⟩
  have inBox := (line_diff a v).continuous.continuousAt.preimage_mem_nhds
    (x := 0) (show definition_1_1_1 a b ∈ 𝓝 (line a v 0) by simpa [line] using nearCenter)
  filter_upwards [inBox] with t ht
  refine (p037_l28 (taylor (line a v t) ht)).1.congr_fun ?_
  intro j
  rw [line,add_sub_cancel_left,(homogeneous j).2,hA]

private lemma polynomialRegular (P : Poly n) (v : Space n) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval w P) v := by
  simpa only [MvPolynomial.aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial
    (f := fun x : Space n => x) (𝕜 := ℂ) (z := v)
    (fun i => (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).analyticAt v) P

private lemma nonvanishingDirections {P : Poly n} {v : Space n} (ne : MvPolynomial.eval v P ≠ 0) :
    Dense {w | MvPolynomial.eval w P ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro W ow nw
  obtain ⟨w,hw⟩ := nw
  by_contra bad
  have vanishes : (fun x => MvPolynomial.eval x P) =ᶠ[𝓝 w] (fun _ => 0) := by
    filter_upwards [ow.mem_nhds hw] with x hx
    exact Classical.byContradiction fun h => bad ⟨x,hx,h⟩
  have analytic : AnalyticOnNhd ℂ (fun x => MvPolynomial.eval x P) univ := fun x _ => polynomialRegular P x
  exact ne (congrFun (analytic.eq_of_eventuallyEq analyticOnNhd_const vanishes) v)

private def dependentAt (S : Finset ℕ) (A : ℕ → ℕ → Poly n) (v : Space n) :=
  ∃ b : ℕ → ℂ, (∃ i ∈ S, b i ≠ 0) ∧
    ∀ m, ∑ i ∈ S, b i * MvPolynomial.eval v (A i m) = 0

-- Gaussian elimination in finitely many columns, allowing arbitrarily many rows.
-- Avoiding the finitely many pivot zeros keeps specialization faithful.
private lemma liftDependence (S : Finset ℕ) (A : ℕ → ℕ → Poly n) :
    ∃ W : Set (Space n), IsOpen W ∧ Dense W ∧ ∀ v ∈ W, dependentAt S A v →
      ∃ B : ℕ → Poly n, (∃ i ∈ S, MvPolynomial.eval v (B i) ≠ 0) ∧
        ∀ w : Space n, ∀ m, ∑ i ∈ S,
          MvPolynomial.eval w (B i) * MvPolynomial.eval w (A i m) = 0 := by
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨univ,isOpen_univ,dense_univ,by simp [dependentAt]⟩
  | @insert j S hj ih =>
    by_cases pivot : ∃ m v, MvPolynomial.eval v (A j m) ≠ 0
    · obtain ⟨r,u,hu⟩ := pivot
      let D := A j r
      let C (i m : ℕ) := D * A i m - A i r * A j m
      obtain ⟨W,openW,denseW,lift⟩ := ih C
      have op : IsOpen {w | MvPolynomial.eval w D ≠ 0} :=
        isOpen_ne_fun (continuous_iff_continuousAt.mpr
          (fun x => (polynomialRegular D x).continuousAt)) continuous_const
      refine ⟨W ∩ {w | MvPolynomial.eval w D ≠ 0},openW.inter op,
        denseW.inter_of_isOpen_left (nonvanishingDirections hu) openW,?_⟩
      rintro v ⟨hv,nonzeroPivot⟩ ⟨b,hb,relation⟩
      have restSum (m) : ∑ i ∈ S, b i * MvPolynomial.eval v (A i m) =
          -(b j * MvPolynomial.eval v (A j m)) := by
        have row := relation m
        rw [Finset.sum_insert hj] at row
        exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans row)
      have nontrivial : ∃ i ∈ S, b i ≠ 0 := by
        by_contra! h
        have row := relation r
        rw [Finset.sum_insert hj,Finset.sum_eq_zero (fun i hi => by rw [h i hi,zero_mul]),add_zero] at row
        have bj := (mul_eq_zero.mp row).resolve_right nonzeroPivot
        rcases hb with ⟨i,hi,hbi⟩
        rcases Finset.mem_insert.mp hi with rfl | h'
        · exact hbi bj
        · exact hbi (h i h')
      have reduced : dependentAt S C v := by
        refine ⟨b,nontrivial,fun m => ?_⟩
        calc
          _ = MvPolynomial.eval v D * (∑ i ∈ S, b i * MvPolynomial.eval v (A i m)) -
              (∑ i ∈ S, b i * MvPolynomial.eval v (A i r)) * MvPolynomial.eval v (A j m) := by
            rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [C,map_sub,map_mul]; ring
          _ = 0 := by rw [restSum,restSum]; unfold D; ring
      obtain ⟨B,⟨i,hi,hbi⟩,cancel⟩ := lift v hv reduced
      let T (i : ℕ) := if i = j then -(∑ k ∈ S, B k * A k r) else B i * D
      have rest (k) (hk : k ∈ S) : T k = B k * D :=
        if_neg (by rintro rfl; contradiction)
      refine ⟨T,⟨i,Finset.mem_insert_of_mem hi,?_⟩,fun w m => ?_⟩
      · rw [rest i hi,map_mul]; exact mul_ne_zero hbi nonzeroPivot
      · rw [Finset.sum_insert hj,show T j = _ from if_pos rfl,map_neg,map_sum,neg_mul,
          Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,← cancel w m]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [rest k hk]
        simp only [C,map_sub,map_mul]; ring
    · push Not at pivot
      refine ⟨univ,isOpen_univ,dense_univ,fun v _ _ =>
        ⟨fun i => if i = j then 1 else 0,⟨j,Finset.mem_insert_self _ _,by simp⟩,fun w m => ?_⟩⟩
      rw [Finset.sum_insert hj,pivot m w,mul_zero,zero_add]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [show i ≠ j by rintro rfl; contradiction]

private def shift (A : ℕ → Poly n) (i m : ℕ) : Poly n := if i ≤ m then A (m-i) else 0

private def convolution (A : ℕ → Poly n) (b : ℕ → ℂ) (d : ℕ) (v : Space n) (m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range d, b i * MvPolynomial.eval v (shift A i m)

private lemma multiplySeries {A : ℕ → Poly n} {v : Space n} {t y : ℂ}
    (b : ℕ → ℂ) (d : ℕ)
    (sum : HasSum (fun j => t^j * MvPolynomial.eval v (A j)) y) :
    HasSum (fun m => t^m * convolution A b d v m)
      ((∑ i ∈ Finset.range d, b i * t^i) * y) := by
  have each (i : ℕ) :
      HasSum (fun m => t^m * (b i * MvPolynomial.eval v (shift A i m))) (b i * t^i * y) := by
    apply (hasSum_nat_add_iff' i).mp
    rw [Finset.sum_eq_zero (fun m hm => by
      simp [shift,not_le.mpr (Finset.mem_range.mp hm)]),sub_zero]
    refine (sum.mul_left (b i * t^i)).congr_fun fun m => ?_
    simp [shift,pow_add]; ring
  rw [Finset.sum_mul]
  refine (hasSum_sum (s := Finset.range d) (f := fun i m =>
    t^m * (b i * MvPolynomial.eval v (shift A i m))) (fun i _ => each i)).congr_fun ?_
  intro m; rw [convolution,Finset.mul_sum]

private lemma polynomialSeries (P : Polynomial ℂ) :
    HasFPowerSeriesAt (fun t => P.eval t) (FormalMultilinearSeries.ofScalars ℂ P.coeff) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards with t
  simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add]
  rw [Polynomial.eval_eq_sum_range]
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (P.natDegree+1))
    (f := fun i => P.coeff i * t^i) ?_).congr_fun (fun i => mul_comm _ _)
  intro i hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi),zero_mul]

-- For d above both degrees the coefficients of Qf vanish from d onwards.
-- These are the linear equations on the unknown denominator coefficients.
private lemma recurrence {A : ℕ → Poly n} {v : Space n} {f : ℂ → ℂ}
    (sum : ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun j => t^j * MvPolynomial.eval v (A j)) (f t))
    {P Q : Polynomial ℂ} (nonzeroQ : Q ≠ 0) (identity : ∀ᶠ t in 𝓝 (0 : ℂ), P.eval t = Q.eval t * f t) :
    ∃ d, dependentAt (Finset.range d) (fun i m => shift A i (m+d)) v := by
  let d := max P.natDegree Q.natDegree + 1
  have degreeQ : Q.natDegree < d := by unfold d; omega
  have degreeP : P.natDegree < d := by unfold d; omega
  refine ⟨d,Q.coeff,⟨Q.natDegree,Finset.mem_range.mpr degreeQ,Polynomial.leadingCoeff_ne_zero.mpr nonzeroQ⟩,?_⟩
  have productSeries : HasFPowerSeriesAt (fun t => Q.eval t * f t)
      (FormalMultilinearSeries.ofScalars ℂ (convolution A Q.coeff d v)) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [sum] with t ht
    simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add,
      Polynomial.eval_eq_sum_range' degreeQ]
    exact multiplySeries Q.coeff d ht
  have equal := (polynomialSeries P).eq_formalMultilinearSeries_of_eventually productSeries identity
  intro m
  have coeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff (m+d)) equal.symm
  simpa only [FormalMultilinearSeries.coeff_ofScalars,convolution,
    Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (n := m+d) (by omega)] using coeff

-- A polynomial in t whose coefficients are polynomials in the direction.
private def jet (B : ℕ → Poly n) (d : ℕ) (t : ℂ) : Poly n :=
  ∑ i ∈ Finset.range d, B i * MvPolynomial.C (t^i)

private lemma jetValue (B : ℕ → Poly n) (d : ℕ) (v : Space n) (t : ℂ) :
    MvPolynomial.eval v (jet B d t) =
      ∑ i ∈ Finset.range d, MvPolynomial.eval v (B i) * t^i := by simp [jet]

private lemma jetRegular (B : ℕ → Poly n) (d : ℕ) (v : Space n) (t : ℂ) :
    AnalyticAt ℂ (fun s => MvPolynomial.eval v (jet B d s)) t := by
  simp_rw [jetValue]
  apply DifferentiableOn.analyticAt (s := univ) _ univ_mem
  fun_prop

private lemma jetNonzero {B : ℕ → Poly n} {d : ℕ} {v : Space n}
    (ne : ∃ i ∈ Finset.range d, MvPolynomial.eval v (B i) ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ MvPolynomial.eval v (jet B d t) ≠ 0 := by
  by_contra! away
  have vanishes : ∀ t : ℂ, MvPolynomial.eval v (jet B d t) = 0 := by
    intro t
    by_cases ht : t = 0
    · subst t
      have punctured : ∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval v (jet B d s) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact away s hs
      exact tendsto_nhds_unique_of_eventuallyEq
        ((jetRegular B d v 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        tendsto_const_nhds punctured
    · exact away t ht
  let q := ∑ i ∈ Finset.range d, Polynomial.C (MvPolynomial.eval v (B i)) * Polynomial.X^i
  have zero : q = 0 := by
    apply Polynomial.funext
    intro t
    simpa [q,Polynomial.eval_finsetSum,jetValue] using vanishes t
  obtain ⟨i,hi,neq⟩ := ne
  apply neq
  have eq := congrArg (fun p : Polynomial ℂ => p.coeff i) zero
  simpa [q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,hi] using eq

private def productCoefficients (A B : ℕ → Poly n) (d m : ℕ) : Poly n :=
  ∑ i ∈ Finset.range d, B i * shift A i m

private lemma truncateProduct {A B : ℕ → Poly n} {d : ℕ} {v : Space n} {f : ℂ → ℂ}
    (sum : ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun j => t^j * MvPolynomial.eval v (A j)) (f t))
    (zero : ∀ m, ∑ i ∈ Finset.range d,
      MvPolynomial.eval v (B i) * MvPolynomial.eval v (shift A i (m+d)) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), MvPolynomial.eval v (jet (productCoefficients A B d) d t) =
      MvPolynomial.eval v (jet B d t) * f t := by
  let b i := MvPolynomial.eval v (B i)
  filter_upwards [sum] with t ht
  have finite : HasSum (fun m => t^m * convolution A b d v m)
      (∑ m ∈ Finset.range d, t^m * convolution A b d v m) := by
    apply hasSum_sum_of_ne_finset_zero
    intro m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ m by simpa using hm)
    rw [show convolution A b d v (k+d) = 0 from zero k,mul_zero]
  rw [jetValue,jetValue,← finite.unique (multiplySeries b d ht)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [productCoefficients,map_sum,map_mul,convolution,b]
  exact mul_comm _ _

private lemma propagateIdentity {a v : Space n} {F : Space n → ℂ}
    {A B : ℕ → Poly n} {d : ℕ}
    (mer : ∀ t, MeromorphicAt (F ∘ line a v) t)
    (localEq : ∀ᶠ t in 𝓝 (0 : ℂ), MvPolynomial.eval v (jet A d t) =
      MvPolynomial.eval v (jet B d t) * F (line a v t))
    {s : ℂ} (regular : ContinuousAt (F ∘ line a v) s) :
    MvPolynomial.eval v (jet A d s) = MvPolynomial.eval v (jet B d s) * F (line a v s) := by
  let R (t : ℂ) := MvPolynomial.eval v (jet A d t) -
    MvPolynomial.eval v (jet B d t) * F (line a v t)
  have meromorphic : _root_.MeromorphicOn R univ := fun t _ =>
    (jetRegular A d v t).meromorphicAt.sub ((jetRegular B d v t).meromorphicAt.mul (mer t))
  have zero : meromorphicOrderAt R 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact (localEq.mono (fun t ht => sub_eq_zero.mpr ht)).filter_mono nhdsWithin_le_nhds
  have vanishesAtS : meromorphicOrderAt R s = ⊤ := by
    by_contra h
    exact meromorphic.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ _) (mem_univ _) h zero
  have continuous : ContinuousAt R s := (jetRegular A d v s).continuousAt.sub
    ((jetRegular B d v s).continuousAt.mul regular)
  exact sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq
    (continuous.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    (meromorphicOrderAt_eq_top_iff.mp vanishesAtS))

namespace ProjectiveData

variable (p : ProjectiveData U g h)
include p

-- A single choice of v must work before the degrees of its rational
-- restriction are known. Baire permits avoiding every possible pivot zero
-- simultaneously with the exceptional directions in meromorphicLines.
private lemma projectiveRelation {a : Space n} (baseRegular : a ∈ regularSet U h) :
    ∃ (P Q : ℕ → Poly n) (d : ℕ) (v : Space n),
      (∃ i ∈ Finset.range d, MvPolynomial.eval v (Q i) ≠ 0) ∧
      ∀ w : Space n, ∀ᶠ t in 𝓝 (0 : ℂ), MvPolynomial.eval w (jet P d t) =
        MvPolynomial.eval w (jet Q d t) * directionalValue U g h (line a w t) := by
  obtain ⟨A,sum⟩ := directionalSeries p.regularOpen p.quotientDiff baseRegular
  have series (w : Space n) : ∀ᶠ t in 𝓝 (0 : ℂ), HasSum
      (fun j => t^j * MvPolynomial.eval w (A j)) (directionalValue U g h (line a w t)) := by
    have regular := (line_diff a w).continuous.continuousAt.preimage_mem_nhds (x := 0)
      (p.regularOpen.mem_nhds (show line a w 0 ∈ regularSet U h by simpa [line]))
    filter_upwards [sum w,regular] with t ht hr
    rw [p.valueHere hr]
    exact ht
  obtain ⟨W,openW,denseW,mer⟩ := p.meromorphicLines baseRegular
  choose V openV denseV lift using fun d =>
    liftDependence (Finset.range d) (fun i m => shift A i (m+d))
  have both : Dense ((⋂ i, W i) ∩ ⋂ j, V j) := by
    have d := dense_iInter_of_isOpen
      (f := fun k : (ℕ × ℕ) ⊕ ℕ => Sum.elim W V k)
      (by rintro (i|j); exact openW i; exact openV j)
      (by rintro (i|j); exact denseW i; exact denseV j)
    exact d.mono (fun _ h => ⟨mem_iInter.mpr fun i => mem_iInter.mp h (.inl i),
      mem_iInter.mpr fun j => mem_iInter.mp h (.inr j)⟩)
  obtain ⟨v,⟨hw,hv⟩,regular⟩ := both.exists_mem_open p.regularOpen ⟨a,baseRegular⟩
  obtain ⟨P,Q,denominatorNe,identity⟩ := p.rationalLines regular (mer v hw)
  obtain ⟨d,dependence⟩ := recurrence (series v) denominatorNe (Eventually.of_forall identity)
  obtain ⟨B,nonzero,h⟩ := lift d v (mem_iInter.mp hv d) dependence
  exact ⟨productCoefficients A B d,B,d,v,nonzero,fun w => truncateProduct (series w) (h w)⟩

private lemma continuousValue {x : Space n} (hx : x ∈ regularSet U h) :
    ContinuousAt (directionalValue U g h) x := by
  apply (p.quotientDiff.continuousOn.continuousAt (p.regularOpen.mem_nhds hx)).congr
  filter_upwards [p.regularOpen.mem_nhds hx] with z hz
  exact (p.valueHere hz).symm

omit p in
private lemma changeVariables (a : Space n) (s : ℂ) (hs : s ≠ 0) (P : Poly n) :
    ∃ R : Poly n, ∀ w : Space n, MvPolynomial.eval (line a w s) R = MvPolynomial.eval w P := by
  let L (i : Fin n) : Poly n := MvPolynomial.C s⁻¹ * (MvPolynomial.X i - MvPolynomial.C (a i))
  refine ⟨MvPolynomial.bind₁ L P,fun w => ?_⟩
  have translate : (fun i => MvPolynomial.eval (line a w s) (L i)) = w := by
    funext i
    simp [L,line,hs]
  simpa only [MvPolynomial.aeval_eq_eval,translate] using MvPolynomial.aeval_bind₁ (line a w s) L P

private lemma polynomialPair {a : Space n} (baseRegular : a ∈ regularSet U h) :
    ∃ P Q : Poly n, (∃ x, MvPolynomial.eval x Q ≠ 0) ∧
      ∀ z ∈ U, MvPolynomial.eval z P * h z = MvPolynomial.eval z Q * g z := by
  obtain ⟨A,B,d,v,hv,relation⟩ := p.projectiveRelation baseRegular
  -- Fix a nonzero parameter before substituting w = (z - a)/s. Taking
  -- s = 1 without checking could annihilate the whole denominator.
  obtain ⟨s,parameterNe,nonzero⟩ := jetNonzero hv
  obtain ⟨P,evaluateP⟩ := changeVariables a s parameterNe (jet A d s)
  obtain ⟨Q,evaluateQ⟩ := changeVariables a s parameterNe (jet B d s)
  refine ⟨P,Q,⟨line a v s,by rwa [evaluateQ]⟩,?_⟩
  obtain ⟨W,ow,dw,mer⟩ := p.meromorphicLines baseRegular
  let E := ⋂ i, W i
  have denseE : Dense E := dense_iInter_of_isOpen ow dw
  let L (w : Space n) := line a w s
  have continuousL : Continuous L := by unfold L line; fun_prop
  have surj : Function.Surjective L := by
    intro x
    exact ⟨s⁻¹ • (x-a),by simp [L,line,smul_inv_smul₀ parameterNe]⟩
  let T := regularSet U h ∩ (L '' E)
  have denseT : U ⊆ closure T := by
    refine p.dense.trans (closure_minimal ?_ isClosed_closure)
    intro x hx
    apply _root_.mem_closure_iff.mpr
    intro V ov hxV
    have op := (ov.inter p.regularOpen).preimage continuousL
    obtain ⟨w,hw⟩ := surj x
    obtain ⟨y,hy,hy'⟩ := denseE.exists_mem_open op ⟨w,by
      rw [mem_preimage,hw]; exact ⟨hxV,hx⟩⟩
    exact ⟨L y,hy'.1,hy'.2,y,hy,rfl⟩
  -- Continue along each good line, then use density in U. This does not
  -- require U itself to be connected.
  have onT : EqOn (fun z => MvPolynomial.eval z P * h z)
      (fun z => MvPolynomial.eval z Q * g z) T := by
    rintro _ ⟨reg,w,hw,rfl⟩
    have continuousAtPoint := (p.continuousValue reg).comp (f := line a w)
      (line_diff a w).continuous.continuousAt
    have continued := propagateIdentity (mer w hw) (relation w) continuousAtPoint
    rw [p.valueHere reg] at continued
    change MvPolynomial.eval (line a w s) P * h (line a w s) =
      MvPolynomial.eval (line a w s) Q * g (line a w s)
    rw [evaluateP,evaluateQ,continued,mul_assoc,div_mul_cancel₀ _ reg.2]
  have cont (R : Poly n) : ContinuousOn (fun z => MvPolynomial.eval z R) U :=
    fun z _ => (polynomialRegular R z).continuousAt.continuousWithinAt
  exact fun _ hz => onT.of_subset_closure ((cont P).mul p.denominator.continuousOn)
    ((cont Q).mul p.numerator.continuousOn) (fun _ ht => ht.1.1) denseT hz

end ProjectiveData

/-- Exercise 2.1.12(b), p. 51. A scale-invariant meromorphic quotient admits
polynomial representatives. The displayed factors in the question may have
a common holomorphic unit, as shown in `exercise_2_1_12_b_counterexample`. -/
theorem exercise_2_1_12_b_corrected
    (openU : IsOpen U) (numerator : DifferentiableOn ℂ g U) (denominator : DifferentiableOn ℂ h U)
    (dense : U ⊆ closure {z | z ∈ U ∧ h z ≠ 0})
    (meet : ∀ z : Space n, z ≠ 0 → ∃ t : ℂ, t • z ∈ U)
    (invariant : ∀ z ∈ U, h z ≠ 0 → ∀ t : ℂ, t ≠ 0 → t • z ∈ U →
      h (t • z) ≠ 0 → g (t • z) / h (t • z) = g z / h z) :
    ∃ P Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      (∀ z ∈ U, MvPolynomial.eval z P * h z = MvPolynomial.eval z Q * g z) ∧
      (∀ z ∈ U, h z ≠ 0 → MvPolynomial.eval z Q ≠ 0 →
        g z / h z = MvPolynomial.eval z P / MvPolynomial.eval z Q) ∧
      U ⊆ closure {z | z ∈ U ∧ h z ≠ 0 ∧ MvPolynomial.eval z Q ≠ 0} := by
  by_cases nonemptyU : U.Nonempty
  · let p : ProjectiveData U g h := ⟨openU,numerator,denominator,dense,meet,invariant⟩
    obtain ⟨a,ha⟩ := (nonemptyU.mono dense).of_closure
    obtain ⟨P,Q,⟨x,hx⟩,identity⟩ := p.polynomialPair (a := a) ha
    refine ⟨P,Q,by rintro rfl; simp at hx,identity,?_,?_⟩
    · intro z hz denNonzero polyNonzero
      rw [div_eq_div_iff denNonzero polyNonzero,mul_comm (g z)]
      exact (identity z hz).symm
    refine dense.trans (closure_minimal ?_ isClosed_closure)
    intro z hz
    apply _root_.mem_closure_iff.mpr
    intro V ov hzV
    obtain ⟨y,ne,hV,hu,hy⟩ := (nonvanishingDirections hx).exists_mem_open
      (ov.inter p.regularOpen) ⟨z,hzV,hz⟩
    exact ⟨y,hV,hu,hy,ne⟩
  · exact ⟨0,1,one_ne_zero,fun z hz => (nonemptyU ⟨z,hz⟩).elim,
      fun z hz => (nonemptyU ⟨z,hz⟩).elim,fun z hz => (nonemptyU ⟨z,hz⟩).elim⟩

abbrev RationalProjectiveQuotient := @exercise_2_1_12_b_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
