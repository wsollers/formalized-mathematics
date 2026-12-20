import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Calculus
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Partials
import Mathlib.Analysis.Calculus.FDeriv.Pow

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set
open scoped Topology ComplexConjugate

variable {f g : ℂ → ℂ} {U : Set ℂ} {p : ℂ}

abbrev X (f : ℂ → ℂ) (p : ℂ) := lineDeriv ℝ f p 1
abbrev Y (f : ℂ → ℂ) (p : ℂ) := lineDeriv ℝ f p I

def p032_l07 (f : ℂ → ℂ) (p : ℂ) := (X f p - I * Y f p)/2
abbrev Dz := p032_l07
def p032_l18 (f : ℂ → ℂ) (p : ℂ) := (X f p + I * Y f p)/2
abbrev Dbar := p032_l18

theorem p032_l51 (f : ℂ → ℂ) (z : ℂ) :
    Dbar f z = ((X f z).re - (Y f z).im : ℝ)/2 +
      I*(((X f z).im + (Y f z).re : ℝ) : ℂ)/2 := by
  apply Complex.ext <;> simp [Dbar,p032_l18,div_re,div_im] <;> ring
abbrev AntilinearComponents := p032_l51

theorem p032_l82 : Dbar f p = 0 ↔ CauchyRiemann (X f p) (Y f p) := by
  rw [p028_l03]
  simp only [Dbar,p032_l18,div_eq_zero_iff,show (2:ℂ) ≠ 0 by norm_num,or_false]
  constructor
  · intro h
    linear_combination Y f p * I_mul_I - I * h
  · intro h; simp [h, ← mul_assoc]
abbrev WirtingerZero := @p032_l82

theorem proposition_2_2_6 : Holomorphic f U ↔
    ∀ p ∈ U, DifferentiableAt ℝ f p ∧ Dbar f p = 0 := by
  have e (z : ℂ) (h : DifferentiableAt ℝ f z) :
      Dbar f z = 0 ↔ CauchyRiemann (fderiv ℝ f z 1) (fderiv ℝ f z I) := by
    rw [p032_l82,X,Y,(h.hasFDerivAt.hasLineDerivAt 1).lineDeriv,
      (h.hasFDerivAt.hasLineDerivAt I).lineDeriv]
  exact ⟨fun h z hz => ⟨(h z hz).real_of_complex,
    (e z (h z hz).real_of_complex).mpr (proposition_2_1_4.1.mp (h z hz)).2⟩,
    fun h z hz => proposition_2_1_4.1.mpr ⟨(h z hz).1,(e z (h z hz).1).mp (h z hz).2⟩⟩
abbrev WirtingerHolomorphy := @proposition_2_2_6

theorem exercise_2_2_6 (h : DifferentiableAt ℝ f p) (a b : ℂ)
    (e : ∀ v, fderiv ℝ f p v = a*v+b*conj v) : Dz f p = a ∧ Dbar f p = b := by
  simp only [Dz,Dbar,p032_l07,p032_l18,X,Y,(h.hasFDerivAt.hasLineDerivAt 1).lineDeriv,
    (h.hasFDerivAt.hasLineDerivAt I).lineDeriv,e,conj_I,map_one]
  constructor
  · linear_combination (-a/2+b/2)*I_mul_I
  · linear_combination (a/2-b/2)*I_mul_I
abbrev DifferentialCoefficients := @exercise_2_2_6

theorem splitD (h : DifferentiableAt ℝ f p) (v : ℂ) :
    fderiv ℝ f p v = Dz f p*v + Dbar f p*conj v := by
  obtain ⟨a,b,e⟩ := Chapter01.exercise_1_1_7 (fderiv ℝ f p).toLinearMap
  obtain ⟨u,w⟩ := exercise_2_2_6 h a b e
  rw [u,w]; exact e v

theorem p033_l03 (h : DifferentiableAt ℂ f p) :
    Dz f p = deriv f p ∧ Dbar f p = 0 ∧ X f p = deriv f p ∧ Y f p = I * deriv f p := by
  have d := h.hasDerivAt.complexToReal_fderiv
  have e := exercise_2_2_6 h.real_of_complex (deriv f p) 0 (fun v => by simp [d.fderiv])
  exact ⟨e.1,e.2, by simpa [X] using (d.hasLineDerivAt 1).lineDeriv,
    by simpa [Y,mul_comm] using (d.hasLineDerivAt I).lineDeriv⟩
abbrev HolomorphicWirtinger := @p033_l03

theorem p033_l38 (h : DifferentiableAt ℂ f p) {v : ℂ} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ => (f (p+t • v) - f p)/(t • v)) (𝓝[≠] 0) (𝓝 (deriv f p)) := by
  apply (p027_l05.mp h.hasDerivAt).comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (show ContinuousAt (fun t : ℝ => t • v) 0 by fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact smul_ne_zero (show t ≠ 0 from ht) hv
abbrev DirectionalQuotient := @p033_l38

theorem p033_l107_counterexample :
    (∀ (f : ℂ → ℂ) (U : Set ℂ),
      (∃ d : ℂ → ℂ, ∀ z ∈ U, HasDerivAt f (d z) z) ↔ Holomorphic f U) ∧
    DifferentiableAt ℂ (fun z : ℂ => z * conj z) 0 ∧
      ∀ U ∈ 𝓝 (0:ℂ), ¬Holomorphic (fun z => z * conj z) U := by
  refine ⟨fun f U => ⟨?_,fun a => ⟨deriv f,fun z hz => (a z hz).hasDerivAt⟩⟩,
    (exercise_2_1_3 0).mpr rfl,fun U hU h => ?_⟩
  · rintro ⟨d,hd⟩ z hz
    exact (hd z hz).differentiableAt
  obtain ⟨z,hz,ne⟩ := ((eventually_mem_set.mpr hU).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0) |>.and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ne ((exercise_2_1_3 z).mp (h z hz))
abbrev PointwiseWithoutHolomorphy := p033_l107_counterexample

theorem p032_l32 (z : ℂ) : Dz id z = 1 ∧ Dbar id z = 0 ∧
    Dz conj z = 0 ∧ Dbar conj z = 1 ∧
    ∀ (a b : ℂ) (g : ℂ → ℂ), a * X g z + b * Y g z =
      (a + b*I) * Dz g z + (a - b*I) * Dbar g z := by
  have h := exercise_2_2_6 (differentiable_conj z) 0 1 (fun v => by
    rw [show fderiv ℝ (conj : ℂ → ℂ) z = conjCLE.toContinuousLinearMap from
      conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv]; simp)
  refine ⟨by simpa using (p033_l03 (differentiableAt_id (𝕜 := ℂ) (x := z))).1,
    (p033_l03 (differentiableAt_id (𝕜 := ℂ) (x := z))).2.1,h.1,h.2,?_⟩
  intro a b g
  unfold Dz Dbar p032_l07 p032_l18
  linear_combination b * Y g z * I_mul_I
abbrev CoordinateTable := p032_l32

theorem exercise_2_2_5 (m n : ℕ) (z : ℂ) :
    Dz (fun w => w^m * conj w^n) z = m*z^(m-1)*conj z^n ∧
    Dbar (fun w => w^m * conj w^n) z = z^m*n*conj z^(n-1) := by
  have d := ((hasFDerivAt_id (𝕜 := ℝ) z).pow m).mul
    ((conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).pow n)
  apply exercise_2_2_6 d.differentiableAt
  intro v
  rw [d.fderiv]; simp [nsmul_eq_mul]; ring
abbrev MixedPowers := exercise_2_2_5

theorem p033_l118 (z : ℂ) :
    Dz (fun w => w^2 * conj w^3 + w^10) z = 2*z*conj z^3 + 10*z^9 ∧
    Dbar (fun w => w^2 * conj w^3 + w^10) z = z^2*(3*conj z^2) := by
  have d := (((hasFDerivAt_id (𝕜 := ℝ) z).pow 2).mul
    ((conjCLE.toContinuousLinearMap.hasFDerivAt (x := z)).pow 3)).add
      ((hasFDerivAt_id (𝕜 := ℝ) z).pow 10)
  apply exercise_2_2_6 d.differentiableAt
  intro v
  rw [d.fderiv]; norm_num [nsmul_eq_mul]; ring
abbrev MixedExample := p033_l118

private lemma mixedDifferentiable (z : ℂ) :
    DifferentiableAt ℂ (fun w => w^2 * conj w^3 + w^10) z ↔ z = 0 := by
  constructor
  · intro h
    have k := (p033_l03 h).2.1
    rw [(p033_l118 z).2] at k
    simpa using k
  · rintro rfl
    have d : DifferentiableAt ℝ (fun w : ℂ => w^2 * conj w^3 + w^10) 0 :=
      (((differentiableAt_id.pow 2).mul ((differentiable_conj 0).pow 3))).add
        (differentiableAt_id.pow 10)
    refine (proposition_2_2_6 (f := fun w => w^2 * conj w^3 + w^10) (U := {0})).mpr ?_ 0 rfl
    intro z hz
    obtain rfl : z = 0 := hz
    exact ⟨d, by rw [(p033_l118 0).2]; simp⟩

theorem p033_l130_corrected :
    let F := fun w : ℂ => w^2 * conj w^3 + w^10
    (∀ z, DifferentiableAt ℂ F z ↔ z = 0) ∧ ¬Holomorphic F univ ∧
      ¬∃ d : ℂ → ℂ, ∀ z ∈ (univ : Set ℂ), HasDerivAt F (d z) z := by
  intro F
  have n : ¬Holomorphic F univ :=
    fun h => one_ne_zero ((mixedDifferentiable 1).mp (h 1 trivial))
  exact ⟨mixedDifferentiable,n,fun h => n ((p033_l107_counterexample.1 F univ).mp h)⟩
abbrev MixedExampleException := p033_l130_corrected

theorem exercise_2_2_7 :
    let F := fun z : ℂ => I*(z.re:ℂ)^2 - 2*(z.re:ℂ)*z.im - I*(z.im:ℂ)^2 +
      3*(z.re:ℂ) + 3*I*z.im + I
    (∀ z, F z = I*z^2 + 3*z + I) ∧ Holomorphic F univ := by
  intro F
  have e (z : ℂ) : F z = I*z^2 + 3*z + I := by
    let x := (z + conj z)/2
    let y := (z - conj z)/(2*I)
    have k : x + I*y = z := by unfold x y; field_simp; ring
    unfold F
    simp only [re_eq_add_conj,im_eq_sub_conj]
    conv_rhs => rw [← k]
    change I*x^2 - 2*x*y - I*y^2 + 3*x + 3*I*y + I = _
    linear_combination -(2*x*y + I*y^2)*I_mul_I
  refine ⟨e, ?_⟩
  let P := Polynomial.C I * Polynomial.X^2 + Polynomial.C (3:ℂ) * Polynomial.X + Polynomial.C I
  have k : F = fun z => P.eval z := by funext z; simp [e,P]
  rw [k]; exact proposition_2_1_2 P
abbrev EliminateConjugates := exercise_2_2_7

theorem exercise_2_2_8 (h : DifferentiableAt ℝ f p) :
    conj (Dz f p) = Dbar (conj ∘ f) p ∧ conj (Dbar f p) = Dz (conj ∘ f) p := by
  have d := conjCLE.toContinuousLinearMap.hasFDerivAt.comp p h.hasFDerivAt
  obtain ⟨a,b⟩ := exercise_2_2_6 d.differentiableAt (conj (Dbar f p)) (conj (Dz f p))
    (fun v => by
      rw [d.fderiv]
      change conj (fderiv ℝ f p v) = _
      rw [splitD h]; simp [add_comm])
  exact ⟨b.symm,a.symm⟩
abbrev ConjugateExchange := @exercise_2_2_8

theorem exercise_2_2_9 (o : IsOpen U) (c : IsPreconnected U) (h : Holomorphic f U)
    (k : Holomorphic (conj ∘ f) U) : ∃ a, ∀ z ∈ U, f z = a := by
  apply proposition_2_2_1 o c h
  intro z hz
  have e := (exercise_2_2_8 (h z hz).real_of_complex).1
  rw [(p033_l03 (h z hz)).1,(p033_l03 (k z hz)).2.1] at e
  simpa using e
abbrev BothHolomorphicConstant := @exercise_2_2_9

theorem exercise_2_2_10 (h : DifferentiableAt ℝ f p) (k : DifferentiableAt ℝ g (f p)) :
    DifferentiableAt ℝ (g ∘ f) p ∧
    Dz (g ∘ f) p = Dz g (f p)*Dz f p + Dbar g (f p)*Dz (conj ∘ f) p ∧
    Dbar (g ∘ f) p = Dz g (f p)*Dbar f p + Dbar g (f p)*Dbar (conj ∘ f) p := by
  refine ⟨k.comp p h,exercise_2_2_6 (k.comp p h) _ _ ?_⟩
  intro v
  rw [(k.hasFDerivAt.comp p h.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    splitD k,splitD h,← (exercise_2_2_8 h).1,← (exercise_2_2_8 h).2]
  simp; ring
abbrev WirtingerChainRule := @exercise_2_2_10

def p034_l94 (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ z ∈ U, DifferentiableAt ℝ f z ∧ Dz f z = 0
abbrev Antiholomorphic := p034_l94

theorem exercise_2_2_11 {a : ℂ}
    (e : Tendsto (fun h => (f (p+h)-f p)/conj h) (𝓝[≠] (0:ℂ)) (𝓝 a)) :
    DifferentiableAt ℝ f p ∧ Dz f p = 0 ∧ Dbar f p = a := by
  have k : HasDerivAt (conj ∘ f) (conj a) p := by
    apply p027_l05.mpr
    simpa [Function.comp_def] using (continuous_conj.tendsto a).comp e
  have d := conjCLE.toContinuousLinearMap.hasFDerivAt.comp p k.complexToReal_fderiv
  have eq : (conj : ℂ → ℂ) ∘ (conj ∘ f) = f := by ext; simp
  change HasFDerivAt ((conj : ℂ → ℂ) ∘ (conj ∘ f)) _ p at d
  rw [eq] at d
  exact ⟨d.differentiableAt, exercise_2_2_6 d.differentiableAt 0 a
    (fun v => by rw [d.fderiv]; simp)⟩
abbrev ConjugateIncrementLimit := @exercise_2_2_11

theorem exercise_2_2_12_a (h : Holomorphic f U) (e : ContinuousOn (Dz f) U) :
    ContinuousOn (X f) U ∧ ContinuousOn (Y f) U := by
  constructor
  · exact e.congr fun z hz => (p033_l03 (h z hz)).2.2.1.trans (p033_l03 (h z hz)).1.symm
  · exact ((continuousOn_const (c := I)).mul e).congr fun z hz => by
      simp only [Pi.mul_apply, (p033_l03 (h z hz)).1,(p033_l03 (h z hz)).2.2.2]
abbrev ContinuousWirtingerPartials := @exercise_2_2_12_a

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
