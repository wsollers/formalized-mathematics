import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Angles
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric Bornology
open scoped Topology ComplexConjugate

def mixed (c : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range n, c j z * conj z ^ j

private def lower (c : ℕ → ℂ → ℂ) (j : ℕ) (z : ℂ) := (j+1:ℂ)*c (j+1) z

private lemma mixedReal (c : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ)
    (d : ∀ i, DifferentiableAt ℂ (c i) z) : DifferentiableAt ℝ (mixed c n) z := by
  induction n with
  | zero => unfold mixed; simp
  | succ n ih =>
    have e : mixed c (n+1) = fun w => mixed c n w + c n w * conj w^n := by
      funext w; simp [mixed,Finset.sum_range_succ]
    rw [e]
    exact ih.add ((d n).real_of_complex.mul ((differentiable_conj z).pow n))

private lemma mixedBar (c : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ)
    (d : ∀ i, DifferentiableAt ℂ (c i) z) : Dbar (mixed c (n+1)) z = mixed (lower c) n z := by
  induction n with
  | zero => rw [show mixed c 1 = c 0 by funext w; simp [mixed]]; simpa [mixed] using (p033_l03 (d 0)).2.1
  | succ n ih =>
    have e : mixed c (n+2) = fun w => mixed c (n+1) w + c (n+1) w * conj w^(n+1) := by
      funext w; simp [mixed,Finset.sum_range_succ]
    have D := mixedReal c (n+1) z d
    have k := D.hasFDerivAt.add ((d (n+1)).hasDerivAt.complexToReal_fderiv.mul
      ((conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).pow (n+1)))
    rw [e]
    refine (exercise_2_2_6 k.differentiableAt
      (Dz (mixed c (n+1)) z + deriv (c (n+1)) z * conj z^(n+1)) _ ?_).2
    intro v
    rw [k.fderiv]
    simp only [ContinuousLinearMap.add_apply]
    rw [splitD D,ih]
    simp [mixed,Finset.sum_range_succ,lower,nsmul_eq_mul]; ring

private lemma mixedZero {U : Set ℂ} (o : IsOpen U) (n : ℕ) (c : ℕ → ℂ → ℂ)
    (h : ∀ i, Holomorphic (c i) U) (e : EqOn (mixed c n) 0 U) :
    ∀ j < n, EqOn (c j) 0 U := by
  induction n generalizing c with
  | zero => intro j hj; omega
  | succ n ih =>
    have d : Holomorphic (mixed c (n+1)) U := by
      intro z hz
      exact (differentiableAt_const (c := (0:ℂ))).congr_of_eventuallyEq
        ((o.eventually_mem hz).mono fun _ hx => e hx)
    have t : EqOn (mixed (lower c) n) 0 U := by
      intro z hz
      rw [← mixedBar c n z (fun i => h i z hz)]
      exact (p033_l03 (d z hz)).2.1
    have l := ih (lower c) (fun i z hz => (differentiableAt_const (i+1:ℂ)).mul (h (i+1) z hz)) t
    have a (j : ℕ) (hj : j < n) (z : ℂ) (hz : z ∈ U) : c (j+1) z = 0 := by
      have k : (j+1:ℂ)*c (j+1) z = 0 := l j hj hz
      exact (mul_eq_zero.mp k).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)
    intro j hj z hz
    cases j with
    | succ j => exact a j (by omega) z hz
    | zero =>
      have k : mixed c (n+1) z = 0 := e hz
      unfold mixed at k
      rw [Finset.sum_eq_single_of_mem 0 (by simp)] at k
      · simpa using k
      rintro (_|j) hi hn
      · exact (hn rfl).elim
      rw [a j (by have := Finset.mem_range.mp hi; omega) z hz,zero_mul]

theorem p033_l129 {U : Set ℂ} (o : IsOpen U) (n : ℕ) (c : ℕ → ℂ → ℂ)
    (h : ∀ i, Holomorphic (c i) U) :
    Holomorphic (mixed c (n+1)) U ↔ ∀ j < n, EqOn (c (j+1)) 0 U := by
  constructor
  · intro k
    have t : EqOn (mixed (lower c) n) 0 U := by
      intro z hz
      rw [← mixedBar c n z (fun i => h i z hz)]
      exact (p033_l03 (k z hz)).2.1
    intro j hj z hz
    have v : (j+1:ℂ)*c (j+1) z = 0 :=
      mixedZero o n (lower c) (fun i z hz => (differentiableAt_const (i+1:ℂ)).mul (h (i+1) z hz))
        t j hj hz
    exact (mul_eq_zero.mp v).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)
  intro k z hz
  apply (h 0 z hz).congr_of_eventuallyEq
  filter_upwards [o.mem_nhds hz] with w hw
  unfold mixed
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  rintro (_|j) hi hn
  · exact (hn rfl).elim
  have a : c (j+1) w = 0 := k j (by have := Finset.mem_range.mp hi; omega) hw
  rw [a,zero_mul]
abbrev IndependentOfConjugate := @p033_l129

theorem p035_l42 {f : ℂ → ℂ} {p : ℂ} (h : DifferentiableAt ℂ f p) :
    Jacobian f p = Chapter01.RealMatrix (deriv f p) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Jacobian,p027_l46,h.hasDerivAt.complexToReal_fderiv.fderiv,
      Chapter01.RealMatrix,Chapter01.p013_l09]
abbrev HolomorphicMatrix := @p035_l42

theorem p035_l54 {U V : Set ℂ} {f : ℂ → ℂ} (o : IsOpen U)
    (h : Holomorphic f U) (b : BijOn f U V) : Biholomorphism f U V := by
  let g := Function.invFunOn f U
  have i : InvOn g f U V := b.invOn_invFunOn
  have A := ((p027_l15 o).mp h).analyticOnNhd o
  refine ⟨b,h,g,i,?_⟩
  intro y hy
  obtain ⟨p,hp,rfl⟩ := b.surjOn hy
  have nonconstant : ¬∀ᶠ z in 𝓝 p, f z = f p := by
    intro k
    obtain ⟨z,hn,hz,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin :
      ∀ᶠ z in 𝓝[≠] p, z ∈ ({p} : Set ℂ)ᶜ).and
      (((o.eventually_mem hp).and k).filter_mono nhdsWithin_le_nhds)).exists
    exact hn (b.injOn hz hp he)
  have m := (A p hp).eventually_constant_or_nhds_le_map_nhds.resolve_left nonconstant
  have c : ContinuousAt g (f p) := by
    rw [ContinuousAt,i.1 hp]
    apply Tendsto.mono_left _ m
    rw [tendsto_map'_iff]
    exact tendsto_id.congr' ((o.eventually_mem hp).mono fun _ hx => (i.1 hx).symm)
  have d : ∀ᶠ z in 𝓝[≠] p, deriv f z ≠ 0 := by
    apply (A p hp).deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro k
    obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem hp).and k)
    have a : p ∈ ball p r := mem_ball_self hr
    obtain ⟨v,e⟩ := proposition_2_2_1 isOpen_ball (convex_ball p r).isPreconnected
      (fun z hz => h z (s hz).1) (fun z hz => (s hz).2)
    exact nonconstant ((isOpen_ball.eventually_mem a).mono fun z hz =>
      (e z hz).trans (e p a).symm)
  apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ c).differentiableAt
  apply eventually_nhdsWithin_iff.mpr
  apply Eventually.filter_mono m
  rw [eventually_map]
  filter_upwards [o.mem_nhds hp,eventually_nhdsWithin_iff.mp d] with z hz k hn
  have ne : z ≠ p := fun e => hn (congrArg f e)
  exact ((A z hz).hasStrictDerivAt.to_local_left_inverse (k ne)
    ((o.eventually_mem hz).mono fun _ ht => i.1 ht)).hasDerivAt.differentiableAt
abbrev AutomaticInverse := @p035_l54

theorem p036_l30 (μ : MeasureTheory.Measure ℂ) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (a : ℂ) (S : Set ℂ) :
    μ ((fun z => a*z) '' S) = ENNReal.ofReal (‖a‖^2) * μ S := by
  have e := μ.addHaar_image_linearMap (Chapter01.LeftMultiplication a) S
  rw [← LinearMap.det_toMatrix Complex.basisOneI,(Chapter01.p013_l19 a 0).1,
    Chapter01.exercise_1_1_8_a,abs_of_nonneg (sq_nonneg _)] at e
  exact e
abbrev ScalarArea := p036_l30

theorem p036_l32 {f : ℂ → ℂ} {p : ℂ} (A : ℂ ≃L[ℝ] ℂ)
    (h : ContDiffAt ℝ 1 f p) (d : HasFDerivAt f (A : ℂ →L[ℝ] ℂ) p) :
    ∃ u : OpenPartialHomeomorph ℂ ℂ, (u : ℂ → ℂ) = f ∧ p ∈ u.source ∧
      HasFDerivAt u.symm (A.symm : ℂ →L[ℝ] ℂ) (f p) ∧
      ∀ᶠ q in 𝓝 p, q ∈ u.source ∧ ContDiffAt ℝ 1 u.symm (f q) ∧
        (fderiv ℝ u.symm (f q)).comp (fderiv ℝ f q) = ContinuousLinearMap.id ℝ ℂ ∧
        (fderiv ℝ f q).comp (fderiv ℝ u.symm (f q)) = ContinuousLinearMap.id ℝ ℂ := by
  let u := h.toOpenPartialHomeomorph f d one_ne_zero
  have a : p ∈ u.source := h.mem_toOpenPartialHomeomorph_source d one_ne_zero
  have b : ContDiffAt ℝ 1 u.symm (f p) := h.to_localInverse d one_ne_zero
  refine ⟨u,rfl,a,(h.hasStrictFDerivAt' d one_ne_zero).to_localInverse.hasFDerivAt,?_⟩
  filter_upwards [u.open_source.mem_nhds a,h.eventually (by simp),
    h.continuousAt.eventually (b.eventually (by simp))] with q hq x y
  have D := (x.differentiableAt one_ne_zero).hasFDerivAt
  have E := (y.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨hq,y,(E.comp q D).unique ((hasFDerivAt_id q).congr_of_eventuallyEq
    ((u.open_source.eventually_mem hq).mono fun _ hz => u.left_inv hz)),?_⟩
  have v : HasFDerivAt f (fderiv ℝ f q) (u.symm (f q)) := by rw [show u.symm (f q) = q from u.left_inv hq]; exact D
  exact (v.comp (f q) E).unique ((hasFDerivAt_id (f q)).congr_of_eventuallyEq
    ((u.open_target.eventually_mem (u.map_source hq)).mono fun _ hz => u.right_inv hz))
abbrev RealLocalInverse := @p036_l32

theorem p036_l37 (a : ℂ) (h : a ≠ 0) :
    Chapter01.RealMatrix a * Chapter01.RealMatrix a⁻¹ = 1 ∧
    Chapter01.RealMatrix a⁻¹ * Chapter01.RealMatrix a = 1 := by
  have k := Chapter01.exercise_1_1_5_c a (fun e => h
    (by have q := congrArg Matrix.det e; rw [Chapter01.exercise_1_1_8_a] at q; simpa using q))
  exact ⟨k.1,k.2.1⟩
abbrev InverseScalarMatrix := p036_l37

theorem p036_l63 (f : ℂ → ℂ) :
    f ∈ Automorphisms univ ↔ ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z = a*z+b := by
  constructor
  · rintro ⟨b,d,g,i,e⟩
    have df : Differentiable ℂ f := fun z => d z trivial
    have dg : Differentiable ℂ g := fun z => e z trivial
    have ne := (p035_l26 isOpen_univ d e b.mapsTo i.1 (mem_univ 0)).2.1
    have n (z : ℂ) (hz : z ≠ 0) : f z - f 0 ≠ 0 :=
      sub_ne_zero.mpr fun k => hz (b.injOn trivial trivial k)
    have proper : Tendsto (fun z => f z-f 0) (cobounded ℂ) (cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      intro S hS
      obtain ⟨K,k,s⟩ := mem_cocompact.mp hS
      exact mem_cocompact.mpr ⟨(fun y => g (y+f 0)) '' K,
        k.image (dg.continuous.comp (continuous_id.add continuous_const)),fun z hz =>
        s (fun t => hz ⟨_,t,by dsimp only; rw [sub_add_cancel]; exact i.1 trivial⟩)⟩
    let F := fun z : ℂ => (f z⁻¹-f 0)⁻¹
    have cont : ContinuousAt F 0 := by
      rw [continuousAt_iff_punctured_nhds]
      simpa [F,Function.comp_def] using tendsto_inv₀_cobounded.comp
        (proper.comp tendsto_inv₀_nhdsNE_zero)
    have H : DifferentiableAt ℂ F 0 := by
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ cont).differentiableAt
      filter_upwards [self_mem_nhdsWithin] with z hz
      have k : z ≠ 0 := hz
      exact (((df _).comp z (differentiableAt_id.inv k)).sub_const _).inv (n _ (inv_ne_zero k))
    have D : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr df.differentiableOn)
    have t : Differentiable ℂ (fun z => (dslope f 0 z)⁻¹) := by
      intro z; apply (D z).inv
      by_cases hz : z = 0
      · rw [hz,dslope_same]; exact ne
      rw [dslope_of_ne _ hz,slope_def_field,sub_zero]; exact div_ne_zero (n _ hz) hz
    have L : Tendsto (fun z => (dslope f 0 z)⁻¹) (cocompact ℂ) (𝓝 (deriv F 0)) := by
      rw [← Metric.cobounded_eq_cocompact]
      apply ((p027_l05.mp H.hasDerivAt).comp tendsto_inv₀_cobounded').congr'
      filter_upwards [tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz
      have k : z ≠ 0 := by simpa using (show z⁻¹ ≠ 0 from hz)
      simp [Function.comp_def,F,dslope_of_ne f k,slope_def_field,div_eq_mul_inv,mul_comm]
    refine ⟨deriv f 0,f 0,ne,fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    have u := inv_injective ((t.apply_eq_of_tendsto_cocompact z L).trans
      (t.apply_eq_of_tendsto_cocompact 0 L).symm)
    rw [dslope_of_ne _ hz,dslope_same,slope_def_field,sub_zero,div_eq_iff hz] at u
    exact sub_eq_iff_eq_add.mp u
  rintro ⟨a,b,h,e⟩
  rw [show f = fun z => a*z+b from funext e]
  exact exercise_2_2_14 a b h
abbrev EntireAutomorphisms := p036_l63

theorem p038_l03 {f : ℂ → ℂ} {p : ℂ} {γ : ℝ → ℂ} {v : ℂ}
    (d : DifferentiableAt ℝ f p) (e : γ 0 = p) (k : HasDerivAt γ v 0) :
    HasDerivAt (f ∘ γ) (fderiv ℝ f p v) 0 := by
  subst p; exact d.hasFDerivAt.comp_hasDerivAt 0 k
abbrev CurveTangentTransport := @p038_l03

theorem p039_l16 (L : ℂ →L[ℝ] ℂ) (a b : ℂ) (e : ∀ z, L z = a*z+b*conj z) :
    (0 < area L ∧ KeepsAngles L) ↔ b = 0 ∧ a ≠ 0 := by
  rw [proposition_2_2_9]
  constructor
  · rintro ⟨c,n,t⟩
    have h := (e 1).symm.trans (t 1)
    have k := (e I).symm.trans (t I)
    rw [map_one,mul_one,mul_one,mul_one] at h
    rw [conj_I] at k
    have z : 2*b*I = 0 := by linear_combination I*h - k
    have m : b = 0 := by simpa [I_ne_zero] using z
    exact ⟨m,by simpa [m,← h] using n⟩
  rintro ⟨rfl,n⟩
  exact ⟨a,n,by simp [e]⟩
abbrev DirectInSplitCoordinates := p039_l16

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
