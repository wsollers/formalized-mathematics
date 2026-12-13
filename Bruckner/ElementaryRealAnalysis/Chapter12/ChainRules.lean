import Bruckner.ElementaryRealAnalysis.Chapter07.MeanValue
import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Bruckner.ElementaryRealAnalysis.Chapter12.LinearApproximation
import Bruckner.ElementaryRealAnalysis.Chapter12.Gradient
import Bruckner.ElementaryRealAnalysis.Chapter12.DirectionalExamples
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Piecewise

/-! §§12.5.4–6. The error is measured in the one-norm. A curve can return
to its base point arbitrarily often, even with nonzero parameter increments.
The coordinate rules use derivatives on individual lines only. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology RealInnerProductSpace

variable {F : Rn 2 → ℝ} {z : Rn 2}

section Curves

variable {f g : ℝ → ℝ} {t₀ a b : ℝ}

theorem p761_l08 (hF : DifferentiableAt ℝ F z) :
    ∃ ε : Rn 2 → ℝ, Tendsto ε (𝓝 z) (𝓝 0) ∧ ∀ w : Rn 2,
      F w - F z = Partial F 0 z * (w 0 - z 0) + Partial F 1 z * (w 1 - z 1) +
        ε w * (|w 0 - z 0| + |w 1 - z 1|) ∧
      ∀ d : ℝ, (F w - F z) / d =
        Partial F 0 z * ((w 0 - z 0) / d) + Partial F 1 z * ((w 1 - z 1) / d) +
        ε w * (|w 0 - z 0| / d + |w 1 - z 1| / d) := by
  obtain ⟨e, he, h⟩ := p740_l05 hF
  have ht : Tendsto (fun w => w - z) (𝓝 z) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (tendsto_id (x := 𝓝 z)).sub_const z
  refine ⟨fun w => e (w - z), he.comp ht, fun w => ?_⟩
  have hw := h (w - z)
  rw [add_comm z, sub_add_cancel] at hw
  refine ⟨hw, fun d => ?_⟩
  rw [hw]
  change (Partial F 0 z * (w 0 - z 0) + Partial F 1 z * (w 1 - z 1) +
    e (w - z) * (|w 0 - z 0| + |w 1 - z 1|)) / d = _
  ring

abbrev PlanarIncrementAndDividedIncrementAtTheImagePoint := @p761_l08

theorem p761_l27 (hf : HasDerivAt f a t₀) (hg : HasDerivAt g b t₀) :
    Tendsto (fun t => (!₂[f t, g t] : Rn 2)) (𝓝 t₀) (𝓝 !₂[f t₀, g t₀]) ∧
    Tendsto (fun t => (f t - f t₀) / (t - t₀)) (𝓝[≠] t₀) (𝓝 a) ∧
    Tendsto (fun t => (g t - g t₀) / (t - t₀)) (𝓝[≠] t₀) (𝓝 b) := by
  have hp : HasDerivAt (fun t => ![f t, g t]) ![a, b] t₀ := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
  let L := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  exact ⟨(L.hasFDerivAt.comp_hasDerivAt t₀ hp).continuousAt.tendsto,
    (Chapter07.p419_l15 _ _ _).mp hf, (Chapter07.p419_l15 _ _ _).mp hg⟩

abbrev ImagePointAndBothComponentSecantsConverge := @p761_l27

theorem p761_l46 (hf : HasDerivAt f a t₀) (hg : HasDerivAt g b t₀)
    {ε : Rn 2 → ℝ} (he : Tendsto ε (𝓝 !₂[f t₀, g t₀]) (𝓝 0)) :
    Tendsto (fun t => ε !₂[f t, g t]) (𝓝[≠] t₀) (𝓝 0) :=
  (he.comp (p761_l27 hf hg).1).mono_left nhdsWithin_le_nhds

abbrev NormalizedErrorAlongTheParametrizedCurve := @p761_l46

theorem p762_l04 (hf : HasDerivAt f a t₀) (hg : HasDerivAt g b t₀) :
    (∀ t : ℝ, |(|f t - f t₀| / (t - t₀) + |g t - g t₀| / (t - t₀))| =
      |(f t - f t₀) / (t - t₀)| + |(g t - g t₀) / (t - t₀)|) ∧
    Tendsto (fun t => |(f t - f t₀) / (t - t₀)| + |(g t - g t₀) / (t - t₀)|)
      (𝓝[≠] t₀) (𝓝 (|a| + |b|)) := by
  obtain ⟨_, hx, hy⟩ := p761_l27 hf hg
  refine ⟨fun t => ?_, hx.abs.add hy.abs⟩
  rw [← add_div, abs_div, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
    add_div, abs_div (f t - f t₀), abs_div (g t - g t₀)]

abbrev AbsoluteSecantsControlTheSignedErrorFactor := @p762_l04

theorem p762_l35 (hf : HasDerivAt f a t₀) (hg : HasDerivAt g b t₀)
    {ε : Rn 2 → ℝ} (he : Tendsto ε (𝓝[≠] !₂[f t₀, g t₀]) (𝓝 0)) :
    Tendsto (fun t => ε !₂[f t, g t] *
      (|f t - f t₀| / (t - t₀) + |g t - g t₀| / (t - t₀))) (𝓝[≠] t₀) (𝓝 0) := by
  classical
  let p : Rn 2 := !₂[f t₀, g t₀]
  have h₀ : Tendsto (Function.update ε p 0) (𝓝 p) (𝓝 0) := by
    simpa only [Function.update_self] using (continuousAt_update_same.mpr he).tendsto
  obtain ⟨hbound, hlim⟩ := p762_l04 hf hg
  have h := (p761_l46 hf hg h₀).abs.mul hlim
  rw [abs_zero, zero_mul] at h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h.congr' (Eventually.of_forall ?_))
  intro t
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, hbound t]
  by_cases hp : (!₂[f t, g t] : Rn 2) = p
  · have hx : f t = f t₀ := congrArg (fun q : Rn 2 => q 0) hp
    have hy : g t = g t₀ := congrArg (fun q : Rn 2 => q 1) hp
    simp only [hx, hy, sub_self, zero_div, abs_zero, add_zero, mul_zero]
  · rw [Function.update_of_ne hp]

abbrev VanishingRemainderEvenWhenTheCurveReturnsToItsBase := @p762_l35

theorem p762_l44 (hf : HasDerivAt f a t₀) (hg : HasDerivAt g b t₀)
    (hF : DifferentiableAt ℝ F !₂[f t₀, g t₀]) :
    Tendsto (fun t => (F !₂[f t, g t] - F !₂[f t₀, g t₀]) / (t - t₀))
      (𝓝[≠] t₀) (𝓝 (Partial F 0 !₂[f t₀, g t₀] * a + Partial F 1 !₂[f t₀, g t₀] * b)) := by
  obtain ⟨ε, he, hq⟩ := p761_l08 hF
  obtain ⟨_, hx, hy⟩ := p761_l27 hf hg
  have hr := p762_l35 hf hg (he.mono_left nhdsWithin_le_nhds)
  have h := ((hx.const_mul (Partial F 0 !₂[f t₀, g t₀])).add
    (hy.const_mul (Partial F 1 !₂[f t₀, g t₀]))).add hr
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun t => ((hq !₂[f t, g t]).2 (t - t₀)).symm)

abbrev LimitOfTheThreeTermCompositeQuotient := @p762_l44

theorem theorem_12_34 (hf : HasDerivAt f a t₀) (hg : HasDerivAt g b t₀)
    (hF : DifferentiableAt ℝ F !₂[f t₀, g t₀]) :
    HasDerivAt (fun t => F !₂[f t, g t])
      (Partial F 0 !₂[f t₀, g t₀] * a + Partial F 1 !₂[f t₀, g t₀] * b) t₀ :=
  (Chapter07.p419_l15 _ _ _).mpr (p762_l44 hf hg hF)

abbrev ChainRuleAlongAPlanarCurve := @theorem_12_34

theorem exercise_12_5_9 {h : ℝ → ℝ} {c : ℝ} {H : Rn 3 → ℝ}
    (hf : HasDerivAt f a t₀) (hg : HasDerivAt g b t₀) (hh : HasDerivAt h c t₀)
    (hH : DifferentiableAt ℝ H !₂[f t₀, g t₀, h t₀]) :
    HasDerivAt (fun t => H !₂[f t, g t, h t])
      (Partial H 0 !₂[f t₀, g t₀, h t₀] * a + Partial H 1 !₂[f t₀, g t₀, h t₀] * b +
        Partial H 2 !₂[f t₀, g t₀, h t₀] * c) t₀ := by
  have hp : HasDerivAt (fun t => ![f t, g t, h t]) ![a, b, c] t₀ := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  have hγ : HasDerivAt (fun t => (!₂[f t, g t, h t] : Rn 3)) !₂[a, b, c] t₀ :=
    L.hasFDerivAt.comp_hasDerivAt t₀ hp
  refine (hH.hasFDerivAt.comp_hasDerivAt t₀ hγ).congr_deriv ?_
  rw [p736_l13 hH, Fin.sum_univ_three] <;> rfl

abbrev ChainRuleAlongASpaceCurve := @exercise_12_5_9

end Curves

section MeanValue

theorem p762_l57 {f : ℝ → ℝ} {x h : ℝ} (hc : ContinuousOn f (uIcc x (x + h)))
    (hd : DifferentiableOn ℝ f (uIoo x (x + h))) :
    ∃ ξ ∈ openSegment ℝ x (x + h), f (x + h) - f x = deriv f ξ * h := by
  rcases lt_trichotomy x (x + h) with hlt | heq | hgt
  · rw [uIcc_of_le hlt.le] at hc
    rw [uIoo_of_lt hlt] at hd
    obtain ⟨ξ, hξ, he⟩ := Chapter07.theorem_7_20 hlt hc hd
    rw [openSegment_eq_Ioo hlt]
    refine ⟨ξ, hξ, ?_⟩
    rw [he, add_sub_cancel_left, div_mul_cancel₀ _ (show h ≠ 0 by linarith)]
  · have hh : h = 0 := by linarith
    subst h
    exact ⟨x, by simp, by simp⟩
  · rw [uIcc_of_ge hgt.le] at hc
    rw [uIoo_of_gt hgt] at hd
    obtain ⟨ξ, hξ, he⟩ := Chapter07.theorem_7_20 hgt hc hd
    rw [openSegment_symm, openSegment_eq_Ioo hgt]
    refine ⟨ξ, hξ, ?_⟩
    have he' := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp he
    linarith

abbrev ScalarMeanValueForAnIncrementOfEitherSign := @p762_l57

variable {x v : Rn 2} {D : Set (Rn 2)}

theorem p763_l10 (x v : Rn 2) :
    segment ℝ x (x + v) = (fun t : ℝ => x + t • v) '' Icc (0 : ℝ) 1 ∧
    openSegment ℝ x (x + v) = (fun t : ℝ => x + t • v) '' Ioo (0 : ℝ) 1 ∧
    ∀ t : ℝ, x + t • v = !₂[x 0 + t * v 0, x 1 + t * v 1] := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [segment_eq_image', add_sub_cancel_left]
  · rw [openSegment_eq_image', add_sub_cancel_left]
  · ext i
    fin_cases i <;> rfl

abbrev ParametrizeBothPlanarSegmentsByOneParameter := p763_l10

theorem p763_l17 {t : ℝ} (hF : DifferentiableAt ℝ F (x + t • v)) :
    HasDerivAt (fun u : ℝ => F (x + u • v))
      (v 0 * Partial F 0 (x + t • v) + v 1 * Partial F 1 (x + t • v)) t := by
  have hd (i : Fin 2) : HasDerivAt (fun u => x i + u * v i) (v i) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (v i)).const_add (x i)
  have he := (p763_l10 x v).2.2
  rw [he t] at hF
  simp only [he]
  rw [mul_comm (v 0), mul_comm (v 1)]
  exact theorem_12_34 (hd 0) (hd 1) hF

abbrev DerivativeOfTheRestrictionToAnAffineSegment := @p763_l17

theorem p763_l20 (hd : ∀ q ∈ segment ℝ x (x + v), DifferentiableAt ℝ F q) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      deriv (fun u : ℝ => F (x + u • v)) t = F (x + v) - F x ∧
      F (x + v) - F x =
        v 0 * Partial F 0 (x + t • v) + v 1 * Partial F 1 (x + t • v) := by
  let G := fun u : ℝ => F (x + u • v)
  have hG (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt G (v 0 * Partial F 0 (x + u • v) + v 1 * Partial F 1 (x + u • v)) u := by
    apply p763_l17 (x := x) (v := v) (t := u) (F := F)
    apply hd
    rw [(p763_l10 x v).1]
    exact ⟨u, hu, rfl⟩
  have hc : ContinuousOn G (Icc (0 : ℝ) 1) :=
    fun u hu => (hG u hu).continuousAt.continuousWithinAt
  have hi : DifferentiableOn ℝ G (Ioo (0 : ℝ) 1) :=
    fun u hu => (hG u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := Chapter07.theorem_7_20 zero_lt_one hc hi
  have he' : deriv G t = F (x + v) - F x := by
    simpa only [G, one_smul, zero_smul, add_zero, sub_zero, div_one] using he
  exact ⟨t, ht, he', he'.symm.trans (hG t (Ioo_subset_Icc_self ht)).deriv⟩

abbrev SegmentChangeIsTheRateAtOneInteriorParameter := @p763_l20

-- An open segment of coincident endpoints is a singleton. Thus a stationary
-- coordinate stays fixed, while each moving coordinate is strictly between its ends.
theorem theorem_12_35 (hD : IsOpen D) (hs : segment ℝ x (x + v) ⊆ D)
    (hF : ∀ q ∈ segment ℝ x (x + v), DifferentiableWithinAt ℝ F D q) :
    ∃ q ∈ openSegment ℝ x (x + v),
      (∀ i : Fin 2, q i ∈ openSegment ℝ (x i) (x i + v i)) ∧
      F (x + v) - F x = Partial F 0 q * v 0 + Partial F 1 q * v 1 := by
  have hd (q) (hq : q ∈ segment ℝ x (x + v)) :=
    (hF q hq).differentiableAt (hD.mem_nhds (hs hq))
  obtain ⟨t, ht, _, he⟩ := p763_l20 hd
  refine ⟨x + t • v, ?_, fun i => ?_, ?_⟩
  · rw [(p763_l10 x v).2.1]
    exact ⟨t, ht, rfl⟩
  · rw [openSegment_eq_image', add_sub_cancel_left]
    exact ⟨t, ht, rfl⟩
  · rw [he, mul_comm (v 0), mul_comm (v 1)]

abbrev PlanarMeanValueAtOnePointOfTheSegment := @theorem_12_35

theorem exercise_12_5_10_counterexample :
    ∃ (H : Rn 2 → ℝ) (P₁ P₂ : Rn 2), Differentiable ℝ H ∧ P₁ ≠ P₂ ∧
      ∀ P₀ : Rn 2, H P₂ - H P₁ ≠ ⟪gradient H P₀, P₁ - P₂⟫ := by
  let X : Rn 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e : Rn 2 := !₂[1, 0]
  have he : X e = 1 := rfl
  refine ⟨X, 0, e, X.differentiable, ?_, fun p => ?_⟩
  · intro h
    have hh := congrArg X h
    rw [map_zero, he] at hh
    exact zero_ne_one hh
  · rw [inner_gradient_left, X.fderiv, map_sub, map_zero, he]
    norm_num

abbrev FirstProjectionRefutesTheReversedDisplacement := exercise_12_5_10_counterexample

theorem exercise_12_5_10_corrected {P₁ P₂ : Rn 2} (hD : IsOpen D)
    (hs : segment ℝ P₁ P₂ ⊆ D)
    (hF : ∀ q ∈ segment ℝ P₁ P₂, DifferentiableWithinAt ℝ F D q) :
    ∃ P₀ ∈ openSegment ℝ P₁ P₂, F P₂ - F P₁ = ⟪gradient F P₀, P₂ - P₁⟫ := by
  have he : P₁ + (P₂ - P₁) = P₂ := by rw [add_comm, sub_add_cancel]
  have h := theorem_12_35 (x := P₁) (v := P₂ - P₁) (F := F) hD
    (by rw [he]; exact hs) (by rw [he]; exact hF)
  rw [he] at h
  obtain ⟨q, hq, _, heq⟩ := h
  have hq' := openSegment_subset_segment ℝ P₁ P₂ hq
  have hd := (hF q hq').differentiableAt (hD.mem_nhds (hs hq'))
  refine ⟨q, hq, ?_⟩
  rw [inner_gradient_left, p736_l13 hd, Fin.sum_univ_two]
  exact heq

abbrev GradientMeanValueWithForwardDisplacement := @exercise_12_5_10_corrected

end MeanValue

section PartialRules

variable {f g : Rn 2 → ℝ} {i : Fin 2} {a b : ℝ}

theorem p765_l08 (hF : DifferentiableAt ℝ F !₂[f z, g z]) (i : Fin 2) :
    ∃ ε : Rn 2 → ℝ, Tendsto ε (𝓝 !₂[f z, g z]) (𝓝 0) ∧ ∀ r : ℝ,
      let q := z + r • Axis i
      let p : Rn 2 := !₂[f z, g z]
      F !₂[f q, g q] - F p =
        Partial F 0 p * (f q - f z) + Partial F 1 p * (g q - g z) +
          ε !₂[f q, g q] * (|f q - f z| + |g q - g z|) ∧
      (F !₂[f q, g q] - F p) / r =
        Partial F 0 p * ((f q - f z) / r) + Partial F 1 p * ((g q - g z) / r) +
          ε !₂[f q, g q] * (|f q - f z| / r + |g q - g z| / r) := by
  obtain ⟨ε, he, h⟩ := p761_l08 hF
  refine ⟨ε, he, fun r => ?_⟩
  have hr := h !₂[f (z + r • Axis i), g (z + r • Axis i)]
  exact ⟨hr.1, hr.2 r⟩

abbrev CoordinateIncrementAndItsThreeTermQuotient := @p765_l08

theorem p765_l40 (hf : HasPartialAt f i z a) (hg : HasPartialAt g i z b)
    {ε : Rn 2 → ℝ} (he : Tendsto ε (𝓝[≠] !₂[f z, g z]) (𝓝 0)) :
    Tendsto (fun r : ℝ =>
      let q := z + r • Axis i
      ε !₂[f q, g q] * (|f q - f z| / r + |g q - g z| / r)) (𝓝[≠] 0) (𝓝 0) := by
  change HasDerivAt (fun r : ℝ => f (z + r • Axis i)) a 0 at hf
  change HasDerivAt (fun r : ℝ => g (z + r • Axis i)) b 0 at hg
  have h := p762_l35 hf hg (ε := ε) (by simpa only [zero_smul, add_zero] using he)
  simpa only [zero_smul, add_zero, sub_zero] using h

abbrev CoordinateRemainderVanishesWithoutJointContinuity := @p765_l40

theorem p765_l36 (hf : HasPartialAt f i z a) (hg : HasPartialAt g i z b)
    (hF : DifferentiableAt ℝ F !₂[f z, g z]) :
    HasLineDerivAt ℝ (fun p => F !₂[f p, g p])
      (Partial F 0 !₂[f z, g z] * a + Partial F 1 !₂[f z, g z] * b) z (Axis i) := by
  obtain ⟨ε, he, hq⟩ := p765_l08 (f := f) (g := g) (z := z) hF i
  have hx := (p713_l12.mp hf).const_mul (Partial F 0 !₂[f z, g z])
  have hy := (p713_l12.mp hg).const_mul (Partial F 1 !₂[f z, g z])
  have hr := p765_l40 hf hg (he.mono_left nhdsWithin_le_nhds)
  have h := (hx.add hy).add hr
  rw [add_zero] at h
  exact (p713_l12 (f := fun p => F !₂[f p, g p]) (i := i) (x := z)).mpr
    (h.congr' (Eventually.of_forall fun r => (hq r).2.symm))

abbrev ChainRuleNeedsOnlyTheChosenPairOfPartials := @p765_l36

theorem exercise_12_5_11 (hf : HasPartialAt f 1 z a) (hg : HasPartialAt g 1 z b)
    (hF : DifferentiableAt ℝ F !₂[f z, g z]) :
    HasPartialAt (fun p => F !₂[f p, g p]) 1 z
      (Partial F 0 !₂[f z, g z] * a + Partial F 1 !₂[f z, g z] * b) :=
  p765_l36 hf hg hF

abbrev ChainRuleInTheSecondIndependentVariable := @exercise_12_5_11

private theorem horizontalSlice {s₀ t₀ : ℝ} (hf : HasPartialAt f 0 !₂[s₀, t₀] a) :
    HasDerivAt (fun s => f !₂[s, t₀]) a s₀ := by
  change HasDerivAt (fun r : ℝ => f (!₂[s₀, t₀] + r • Axis 0)) a 0 at hf
  have h := hf.comp_of_eq s₀ ((hasDerivAt_id' s₀).sub_const s₀) (sub_self _).symm
  have he (s : ℝ) : (!₂[s₀, t₀] : Rn 2) + (s - s₀) • Axis 0 = !₂[s, t₀] := by
    ext j
    rw [p713_l08]
    fin_cases j <;> simp <;> ring
  simpa only [Function.comp_def, he, mul_one] using h

theorem exercise_12_5_12 {s₀ t₀ : ℝ}
    (hf : HasPartialAt f 0 !₂[s₀, t₀] a) (hg : HasPartialAt g 0 !₂[s₀, t₀] b)
    {ε : Rn 2 → ℝ} (he : Tendsto ε (𝓝[≠] !₂[f !₂[s₀, t₀], g !₂[s₀, t₀]]) (𝓝 0)) :
    Tendsto (fun s => ε !₂[f !₂[s, t₀], g !₂[s, t₀]] *
      (|f !₂[s, t₀] - f !₂[s₀, t₀]| / (s - s₀) +
       |g !₂[s, t₀] - g !₂[s₀, t₀]| / (s - s₀))) (𝓝[≠] s₀) (𝓝 0) :=
  p762_l35 (horizontalSlice hf) (horizontalSlice hg) he

abbrev HorizontalRemainderWithTheOriginalSignedDenominator := @exercise_12_5_12

theorem theorem_12_36 {D : Set (Rn 2)} (hD : IsOpen D) (hp : (!₂[f z, g z] : Rn 2) ∈ D)
    (hF : DifferentiableWithinAt ℝ F D !₂[f z, g z])
    (hf : ∀ i, ∃ a, HasPartialAt f i z a) (hg : ∀ i, ∃ b, HasPartialAt g i z b) :
    ∀ i : Fin 2, HasPartialAt (fun p => F !₂[f p, g p]) i z
      (Partial F 0 !₂[f z, g z] * Partial f i z + Partial F 1 !₂[f z, g z] * Partial g i z) := by
  intro i
  obtain ⟨a, ha⟩ := hf i
  obtain ⟨b, hb⟩ := hg i
  rw [p713_l18 ha, p713_l18 hb]
  exact p765_l36 ha hb (hF.differentiableAt (hD.mem_nhds hp))

abbrev TwoInputChainRuleAssumingOnlyInnerPartials := @theorem_12_36

theorem p764_l43 (hF : DifferentiableAt ℝ F !₂[f z, g z])
    (hf : ∀ i, ∃ a, HasPartialAt f i z a) (hg : ∀ i, ∃ b, HasPartialAt g i z b)
    (i : Fin 2) :
    Partial (fun p => F !₂[f p, g p]) i z =
      Partial F 0 !₂[f z, g z] * Partial f i z + Partial F 1 !₂[f z, g z] * Partial g i z :=
  p713_l18 (theorem_12_36 (f := f) (g := g) (z := z) (F := F)
    isOpen_univ (mem_univ _) hF.differentiableWithinAt hf hg i)

abbrev OuterPartialsAtTheImageInnerPartialsAtTheInput := @p764_l43

theorem p764_l45 :
    ∃ f g F : Rn 2 → ℝ,
      (∀ i, ∃ a, HasPartialAt f i 0 a) ∧ (∀ i, ∃ b, HasPartialAt g i 0 b) ∧
      DifferentiableAt ℝ F !₂[f 0, g 0] ∧
      (∀ i, ∃ c, HasPartialAt (fun p => F !₂[f p, g p]) i 0 c) ∧
      ¬ DifferentiableAt ℝ (fun p => F !₂[f p, g p]) 0 := by
  obtain ⟨f, _, hf, _, hn⟩ := p742_l12
  let X : Rn 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact ⟨f, f, X, hf, hf, X.differentiableAt, hf, hn⟩

abbrev PartialChainRulesDoNotImplyTotalDifferentiability := p764_l45

theorem p764_l47 (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hF : DifferentiableAt ℝ F !₂[f z, g z]) :
    HasFDerivAt (fun p => F !₂[f p, g p])
      ((fderiv ℝ F !₂[f z, g z]).comp (fderiv ℝ (fun p => (!₂[f p, g p] : Rn 2)) z)) z := by
  have h : DifferentiableAt ℝ (fun p => (!₂[f p, g p] : Rn 2)) z := by
    refine (differentiableAt_piLp 2).mpr fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
  exact hF.hasFDerivAt.comp z h.hasFDerivAt

abbrev DifferentiableInnerFunctionsGiveATotalChainRule := @p764_l47

end PartialRules

section Triangular

variable {f : Rn 2 → ℝ} {g : ℝ → ℝ} {a b c : ℝ}

private theorem secondInputOnly (hg : HasDerivAt g c (z 1)) :
    HasPartialAt (fun p : Rn 2 => g (p 1)) 0 z 0 ∧
    HasPartialAt (fun p : Rn 2 => g (p 1)) 1 z c := by
  constructor
  · change HasDerivAt (fun r : ℝ => g (((z + r • Axis (0 : Fin 2)) : Rn 2) 1)) 0 0
    simp only [p713_l08, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    exact hasDerivAt_const _ _
  · change HasDerivAt (fun r : ℝ => g (((z + r • Axis (1 : Fin 2)) : Rn 2) 1)) c 0
    simp only [p713_l08, if_true]
    have h := hg.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add (z 1)) (add_zero _).symm
    simpa only [Function.comp_def, mul_one] using h

-- First proof: take the two three-term quotient limits separately. On the
-- horizontal slice the y-increment vanishes identically.
theorem exercise_12_5_13_a (hs : HasPartialAt f 0 z a) (ht : HasPartialAt f 1 z b)
    (hg : HasDerivAt g c (z 1)) (hF : DifferentiableAt ℝ F !₂[f z, g (z 1)]) :
    HasPartialAt (fun p => F !₂[f p, g (p 1)]) 0 z (Partial F 0 !₂[f z, g (z 1)] * a) ∧
    HasPartialAt (fun p => F !₂[f p, g (p 1)]) 1 z
      (Partial F 0 !₂[f z, g (z 1)] * b + Partial F 1 !₂[f z, g (z 1)] * c) := by
  obtain ⟨hy₀, hy₁⟩ := secondInputOnly (z := z) hg
  constructor
  · apply p713_l12.mpr
    have h := p762_l44 (F := F) (t₀ := 0) (a := a) (b := 0)
      (f := fun r : ℝ => f (z + r • Axis 0)) (g := fun r : ℝ => g (((z + r • Axis (0 : Fin 2)) : Rn 2) 1))
      hs hy₀ (by simpa only [zero_smul, add_zero] using hF)
    simpa only [zero_smul, add_zero, sub_zero, mul_zero] using h
  · apply p713_l12.mpr
    have h := p762_l44 (F := F) (t₀ := 0) (a := b) (b := c)
      (f := fun r : ℝ => f (z + r • Axis 1)) (g := fun r : ℝ => g (((z + r • Axis (1 : Fin 2)) : Rn 2) 1))
      ht hy₁ (by simpa only [zero_smul, add_zero] using hF)
    simpa only [zero_smul, add_zero, sub_zero] using h

abbrev TriangularChainRuleByTheTwoRemainderLimits := @exercise_12_5_13_a

theorem exercise_12_5_13_b (hs : HasPartialAt f 0 z a) (ht : HasPartialAt f 1 z b)
    (hg : HasDerivAt g c (z 1)) (hF : DifferentiableAt ℝ F !₂[f z, g (z 1)]) :
    HasPartialAt (fun p => F !₂[f p, g (p 1)]) 0 z (Partial F 0 !₂[f z, g (z 1)] * a) ∧
    HasPartialAt (fun p => F !₂[f p, g (p 1)]) 1 z
      (Partial F 0 !₂[f z, g (z 1)] * b + Partial F 1 !₂[f z, g (z 1)] * c) := by
  obtain ⟨hy₀, hy₁⟩ := secondInputOnly (z := z) hg
  have hf : ∀ i, ∃ d, HasPartialAt f i z d := by
    intro i
    fin_cases i
    · exact ⟨a, hs⟩
    · exact ⟨b, ht⟩
  have hy : ∀ i, ∃ d, HasPartialAt (fun p : Rn 2 => g (p 1)) i z d := by
    intro i
    fin_cases i
    · exact ⟨0, hy₀⟩
    · exact ⟨c, hy₁⟩
  have h := theorem_12_36 (f := f) (g := fun p => g (p 1)) (z := z) (F := F)
    isOpen_univ (mem_univ _) hF.differentiableWithinAt hf hy
  exact ⟨by simpa only [p713_l18 hs, p713_l18 hy₀, mul_zero, add_zero] using h 0,
    by simpa only [p713_l18 ht, p713_l18 hy₁] using h 1⟩

abbrev TriangularChainRuleBySpecializingTheTwoInputRule := @exercise_12_5_13_b

end Triangular

end Bruckner.ElementaryRealAnalysis.Chapter12
