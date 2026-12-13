import Bruckner.ElementaryRealAnalysis.Chapter12.SystemImplicit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The scalar elimination in the proof of Theorem 12.48. Here the
parentheses are `((x,u),v)` with `x : Rn 2`, so each application of the
scalar theorem removes the last coordinate. We distinguish the two
transcription/sign errors from the identities that the argument needs. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : E × ℝ → ℝ} {a : E} {b : ℝ}

abbrev sysLast (F : E × ℝ → ℝ) (p : E × ℝ) := fderiv ℝ F p (0, 1)

abbrev LastScalarDerivative := @sysLast

theorem p784_l72 [CompleteSpace E] (hc : ContDiffAt ℝ 1 F (a, b))
    (hz : F (a, b) = 0) (hd : sysLast F (a, b) ≠ 0) :
    ∃ g : E → ℝ, g a = b ∧ ContDiffAt ℝ 1 g a ∧
      ∀ᶠ t in 𝓝 a, F (t, g t) = 0 ∧ sysLast F (t, g t) ≠ 0 ∧
        ∀ w, fderiv ℝ g t w = -fderiv ℝ F (t, g t) (w, 0) / sysLast F (t, g t) := by
  let L := fderiv ℝ F (a, b) ∘L .inr ℝ E ℝ
  have hi : Function.Injective L := by
    have hl (r : ℝ) : L r = r * sysLast F (a, b) := by
      change L r = r * L 1
      simpa only [smul_eq_mul, mul_one] using L.map_smul r (1 : ℝ)
    intro r s h
    rw [hl, hl] at h
    exact mul_right_cancel₀ hd h
  have hinv : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hd' : ContinuousAt (sysLast F) (a, b) :=
    (hc.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hw : {p | ContDiffAt ℝ 1 F p ∧ sysLast F p ≠ 0} ∈ 𝓝 (a, b) :=
    (hc.eventually (by simp)).and (hd'.eventually_ne hd)
  obtain ⟨I, J, g, hI, ha, _, _, hs, hb, hj, hg, he⟩ := sysRectangle hc hz hinv hw
  have hg' (t) (ht : t ∈ I) := hg.contDiffAt (hI.mem_nhds ht)
  have hz' (t) (ht : t ∈ I) := (he t ht (g t) (hj ht)).mpr rfl
  refine ⟨g, hb, hg' a ha, ?_⟩
  filter_upwards [hI.mem_nhds ha] with t ht
  have hp := hs (show (t, g t) ∈ I ×ˢ J from ⟨ht, hj ht⟩)
  refine ⟨hz' t ht, hp.2, fun w => ?_⟩
  have hsol : ∀ᶠ s in 𝓝 t, F (s, g s) = 0 :=
    (eventually_mem_set.mpr (hI.mem_nhds ht)).mono hz'
  have h := sysChain hp.1.differentiableAt_one (hg' t ht).differentiableAt_one hsol w
  rw [eq_div_iff hp.2, eq_neg_iff_add_eq_zero]
  change fderiv ℝ g t w • fderiv ℝ F (t, g t) (0, 1) +
    fderiv ℝ F (t, g t) (w, 0) = 0
  rw [← map_smul, ← map_add, show fderiv ℝ g t w • ((0 : E), (1 : ℝ)) + (w, 0) =
    (w, fderiv ℝ g t w) by ext <;> simp]
  exact h

abbrev SolveForLastCoordinateAndDifferentiate := @p784_l72

abbrev sysPivotMinor (F G : E × ℝ → ℝ) (p : E × ℝ) (w : E) : ℝ :=
  fderiv ℝ F p (w, 0) * sysLast G p - sysLast F p * fderiv ℝ G p (w, 0)

abbrev MinorWithTheLastScalarColumn := @sysPivotMinor

theorem p785_l08 {g : E → ℝ}
    (hG : DifferentiableAt ℝ G (a, g a)) (hg : DifferentiableAt ℝ g a)
    (hd : sysLast F (a, g a) ≠ 0)
    (h : ∀ w, fderiv ℝ g a w = -fderiv ℝ F (a, g a) (w, 0) / sysLast F (a, g a))
    (w : E) :
    fderiv ℝ (fun t => G (t, g t)) a w =
        fderiv ℝ G (a, g a) (w, 0) + sysLast G (a, g a) * fderiv ℝ g a w ∧
    fderiv ℝ (fun t => G (t, g t)) a w =
        -sysPivotMinor F G (a, g a) w / sysLast F (a, g a) := by
  have e : fderiv ℝ (fun t => G (t, g t)) a w =
      fderiv ℝ G (a, g a) (w, 0) + sysLast G (a, g a) * fderiv ℝ g a w := by
    have hc := hG.hasFDerivAt.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk hg.hasFDerivAt)
    have he : (w, fderiv ℝ g a w) = (w, (0 : ℝ)) + fderiv ℝ g a w • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    refine (DFunLike.congr_fun hc.fderiv w).trans ?_
    change fderiv ℝ G (a, g a) (w, fderiv ℝ g a w) = _
    rw [he, map_add, map_smul, smul_eq_mul, mul_comm]
    <;> rfl
  refine ⟨e, ?_⟩
  rw [e, h, sysPivotMinor]
  field_simp
  <;> ring

abbrev ReducedEquationDerivativeIsJacobianQuotient := @p785_l08

theorem p785_l17 {p : E × ℝ} {w : E}
    (hf : ContDiffAt ℝ 1 F p) (hg : ContDiffAt ℝ 1 G p)
    (hd : sysLast F p ≠ 0) (hj : sysPivotMinor F G p w ≠ 0) :
    ∀ᶠ q in 𝓝 p, sysLast F q ≠ 0 ∧ sysPivotMinor F G q w ≠ 0 := by
  have cf (v : E × ℝ) : ContinuousAt (fun q => fderiv ℝ F q v) p :=
    (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have cg (v : E × ℝ) : ContinuousAt (fun q => fderiv ℝ G q v) p :=
    (hg.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have cj : ContinuousAt (fun q => sysPivotMinor F G q w) p :=
    ((cf (w, 0)).mul (cg (0, 1))).sub ((cf (0, 1)).mul (cg (w, 0)))
  exact ((cf (0, 1)).eventually_ne hd).and (cj.eventually_ne hj)

abbrev PivotAndMinorStayNonzeroOnAnAmbientNeighborhood := @p785_l17

end Scalar

theorem p785_l19_corrected {F G : (Rn 2 × ℝ) × ℝ → ℝ} {a : Rn 2} {u v : ℝ}
    (hF : ContDiffAt ℝ 1 F ((a, u), v)) (hG : ContDiffAt ℝ 1 G ((a, u), v))
    (hf : F ((a, u), v) = 0) (hg : G ((a, u), v) = 0)
    (hd : sysLast F ((a, u), v) ≠ 0) (hj : sysPivotMinor F G ((a, u), v) (0, 1) ≠ 0) :
    ∃ (g : Rn 2 × ℝ → ℝ) (φ ψ : Rn 2 → ℝ),
      g (a, u) = v ∧ φ a = u ∧ ψ a = v ∧ ψ = (fun x => g (x, φ x)) ∧
      ContDiffAt ℝ 1 φ a ∧ ContDiffAt ℝ 1 ψ a ∧
      (∀ᶠ t in 𝓝 (a, u), sysLast F (t, g t) ≠ 0 ∧
        sysPivotMinor F G (t, g t) (0, 1) ≠ 0 ∧ sysLast (fun s => G (s, g s)) t ≠ 0) ∧
      ∀ᶠ x in 𝓝 a, F ((x, φ x), ψ x) = 0 ∧ G ((x, φ x), ψ x) = 0 := by
  obtain ⟨g, hga, hcg, heg⟩ := p784_l72 hF hf hd
  let H (t : Rn 2 × ℝ) := G (t, g t)
  have hG' : ContDiffAt ℝ 1 G ((a, u), g (a, u)) := by rwa [hga]
  have hcH : ContDiffAt ℝ 1 H (a, u) := hG'.comp (f := fun t => (t, g t)) _ (contDiffAt_id.prodMk hcg)
  have hzH : H (a, u) = 0 := by simp only [H, hga, hg]
  have h3 : sysLast H (a, u) ≠ 0 := by
    have h₁ := heg.self_of_nhds
    have h₂ := (p785_l08 hG'.differentiableAt_one hcg.differentiableAt_one h₁.2.1
      h₁.2.2 (0, 1)).2
    change fderiv ℝ H (a, u) (0, 1) ≠ 0
    rw [show fderiv ℝ H (a, u) (0, 1) = _ from h₂, hga]
    exact div_ne_zero (neg_ne_zero.mpr hj) hd
  obtain ⟨φ, hφa, hcφ, heφ⟩ := p784_l72 hcH hzH h3
  have hgraph : ContDiffAt ℝ 1 (fun x => (x, φ x)) a := contDiffAt_id.prodMk hcφ
  have hgφ : ContDiffAt ℝ 1 g (a, φ a) := by rwa [hφa]
  refine ⟨g, φ, fun x => g (x, φ x), hga, hφa, by simp [hφa, hga], rfl, hcφ,
    hgφ.comp (f := fun x => (x, φ x)) _ hgraph, ?_, ?_⟩
  · have hc : ContinuousAt (sysLast H) (a, u) :=
      (hcH.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have ht : ContinuousAt (fun t => (t, g t)) (a, u) :=
      continuousAt_id.prodMk hcg.continuousAt
    filter_upwards [heg, hc.eventually_ne h3, hcg.eventually (by simp),
      ht.eventually (hG'.eventually (by simp))] with t h₁ h₂ h₃ h₄
    refine ⟨h₁.2.1, ?_, h₂⟩
    intro hz
    have he := (p785_l08 h₄.differentiableAt_one h₃.differentiableAt_one h₁.2.1
      h₁.2.2 (0, 1)).2
    rw [hz, neg_zero, zero_div] at he
    exact h₂ he
  · have hgt : Tendsto (fun x => (x, φ x)) (𝓝 a) (𝓝 (a, u)) := by
      rw [← hφa]
      exact hgraph.continuousAt
    filter_upwards [heφ, hgt.eventually heg] with x hx hy
    exact ⟨hy.1, hx.1⟩

abbrev EliminateThenBackSubstituteInTheRightOrder := @p785_l19_corrected

/-- For `F = v - 1`, `G = u` the pivot is one and the Jacobian is
minus one. Interchanging `φ` and `ψ` in the substitution gives `0 = 1`. -/
theorem p785_l19_counterexample :
    let F : (Rn 2 × ℝ) × ℝ → ℝ := fun p => p.2 - 1
    let G : (Rn 2 × ℝ) × ℝ → ℝ := fun p => p.1.2
    ContDiff ℝ 1 F ∧ ContDiff ℝ 1 G ∧
    (∀ p, sysLast F p = 1 ∧ sysPivotMinor F G p (0, 1) = -1) ∧
    ∃ (g : Rn 2 × ℝ → ℝ) (φ ψ : Rn 2 → ℝ),
      (∀ x u v, F ((x, u), v) = 0 ↔ v = g (x, u)) ∧
      (∀ x, F ((x, φ x), ψ x) = 0 ∧ G ((x, φ x), ψ x) = 0 ∧ ψ x = g (x, φ x)) ∧
      ∀ x, φ x ≠ g (x, ψ x) := by
  let L := ContinuousLinearMap.snd ℝ (Rn 2 × ℝ) ℝ
  let M := ContinuousLinearMap.snd ℝ (Rn 2) ℝ ∘L ContinuousLinearMap.fst ℝ (Rn 2 × ℝ) ℝ
  refine ⟨L.contDiff.sub contDiff_const, M.contDiff, ?_, ?_⟩
  · intro p
    have hf : HasFDerivAt (fun q : (Rn 2 × ℝ) × ℝ => q.2 - 1) L p :=
      L.hasFDerivAt.sub_const 1
    have hg : HasFDerivAt (fun q : (Rn 2 × ℝ) × ℝ => q.1.2) M p := M.hasFDerivAt
    unfold sysPivotMinor sysLast
    rw [hf.fderiv, hg.fderiv]
    norm_num [L, M]
  · exact ⟨fun _ => 1, fun _ => 0, fun _ => 1, by simp [sub_eq_zero]⟩

abbrev ReversedSubstitutionFailsForConstantBranches := p785_l19_counterexample

theorem p786_l04_corrected (f₁ f₄ g₁ g₄ J : ℝ) (hf : f₄ ≠ 0) (hJ : J ≠ 0) :
    -(g₁ + g₄ * (-f₁ / f₄)) / (-J / f₄) = (f₄ * g₁ - g₄ * f₁) / J ∧
    (f₄ * g₁ - g₄ * f₁) / J = -(f₁ * g₄ - f₄ * g₁) / J := by
  constructor <;> field_simp <;> ring

abbrev EliminationProducesTheNegativeReplacedMinor := p786_l04_corrected

theorem p786_l04_counterexample :
    ∃ f₁ f₃ f₄ g₁ g₃ g₄ J : ℝ, J = f₃ * g₄ - f₄ * g₃ ∧ f₄ ≠ 0 ∧ J ≠ 0 ∧
      -(g₁ + g₄ * (-f₁ / f₄)) / (-J / f₄) ≠
        -(g₁ - g₄ * (-f₁ / f₄)) / (-J / f₄) ∧
      -(f₄ * g₁ - g₄ * f₁) / J ≠ -(f₁ * g₄ - f₄ * g₁) / J := by
  exact ⟨1, 1, 1, 0, 0, 1, 1, by norm_num⟩

abbrev IncorrectIntermediateSignsReverseTheAnswer := p786_l04_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter12
