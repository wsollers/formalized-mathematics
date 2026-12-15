import Zorich.MathematicalAnalysis1.Chapter05.Motion

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Filter Topology Set Asymptotics Chapter03
variable {E : Set ℝ} {a b c d h : ℝ} {f g : ℝ → ℝ}

-- 197:4-14 definition PreliminaryDifferentiability | Definition 0₁ uses the error relative to displacement on the punctured domain.
theorem definition_5_1_01 (ha : a ∈ E) (he : accum E a) :
    DifferentiableWithinAt ℝ f E a ↔ ∃ d : ℝ,
      (fun x => f x - f a - (x-a)*d) =o[approach E a] (fun x => x-a) := by
  simp only [← smul_eq_mul, approach, ← hasDerivWithinAt_iff_isLittleO,
    hasDerivWithinAt_sdiff_singleton]
  exact ⟨fun u => ⟨_,u.hasDerivWithinAt⟩,fun ⟨_,u⟩ => u.differentiableWithinAt⟩

-- 197:15-16 definition PreliminaryDifferential | Definition 0₂ assigns a real linear map to the coefficient, not a scalar.
abbrev definition_5_1_02 (d : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ d

-- 197:34-40 definition RelativeDerivative | The derivative is the limit of difference quotients, excluding the base point.
theorem definition_5_1_1 : HasDerivWithinAt f d E a ↔
    Tendsto (fun x => (f x-f a)/(x-a)) (approach E a) (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp_rw [show slope f a = fun x => (f x-f a)/(x-a) from funext (slope_def_field f a)]

-- 197:17-33 claim UniqueDifferential | Accumulation ensures uniqueness of the coefficient and hence the map.
theorem p197_l17 (he : accum E a) (u : HasDerivWithinAt f c E a)
    (v : HasDerivWithinAt f d E a) : c = d ∧ definition_5_1_02 c = definition_5_1_02 d := by
  letI : (approach E a).NeBot := he
  have e := tendsto_nhds_unique (definition_5_1_1.mp u) (definition_5_1_1.mp v)
  exact ⟨e,congrArg _ e⟩

-- 197:41-198:6 claim VanishingSlopeError | (5.11) Shift the quotient by its limit; existence is equivalent to differentiability.
theorem p197_l41 : (HasDerivWithinAt f d E a ↔
    Tendsto (fun x => (f x-f a)/(x-a)-d) (approach E a) (𝓝 0)) ∧
    (DifferentiableWithinAt ℝ f E a ↔ ∃ r, HasDerivWithinAt f r E a) := by
  rw [definition_5_1_1]
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.trans tendsto_zero_iff_norm_tendsto_zero.symm,
    fun u => ⟨_,u.hasDerivWithinAt⟩,fun ⟨_,u⟩ => u.differentiableWithinAt⟩

-- 198:12-19 definition Increment | The increment has the current point and the step as independent inputs.
def p198_l12 (f : ℝ → ℝ) (a h : ℝ) := f (a+h) - f a

-- 198:7-22 definition AdmissibleSteps | (5.12) Translate both the neighborhood and the domain by the current base point.
theorem definition_5_1_2 : HasDerivWithinAt f d E a ↔
    (fun h => p198_l12 f a h - h*d) =o[𝓝[(fun h => a+h) ⁻¹' E] 0] (fun h => h) := by
  rw [hasDerivWithinAt_iff_isLittleO]
  constructor
  · intro u
    have k : Tendsto (fun h => a+h) (𝓝[(fun h => a+h) ⁻¹' E] 0) (𝓝[E] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [Pi.add_def] using ((continuous_const.add continuous_id : Continuous (fun t : ℝ => a+t)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := (fun h => a+h) ⁻¹' E)))
        self_mem_nhdsWithin
    simpa [Function.comp_def,p198_l12] using u.comp_tendsto k
  intro u
  have k : Tendsto (fun x => x-a) (𝓝[E] a) (𝓝[(fun h => a+h) ⁻¹' E] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[E] a) (𝓝 a) from
        tendsto_id.mono_left nhdsWithin_le_nhds).sub_const a
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  simpa [Function.comp_def,p198_l12] using u.comp_tendsto k

-- 198:23-26 definition DifferentialMap | Use the actual continuous linear derivative on the domain.
abbrev definition_5_1_3 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) := fderivWithin ℝ f E a

-- 198:27-199:6 claim PrincipalLinearPart | The error is higher order; the coefficient is the derivative in the increment formula.
theorem p198_l27 (u : HasDerivWithinAt f d E a) :
    (fun h => p198_l12 f a h - definition_5_1_02 d h)
      =o[𝓝[(fun h => a+h) ⁻¹' E] 0] (fun h => h) ∧
    Tendsto (fun h => p198_l12 f a h/h) (𝓝[(fun h => a+h) ⁻¹' (E \ {a})] 0) (𝓝 d) := by
  refine ⟨definition_5_1_2.mp u,?_⟩
  have v := definition_5_1_2.mp (hasDerivWithinAt_sdiff_singleton.mpr u)
  have k := v.tendsto_div_nhds_zero.add_const d
  rw [zero_add] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := by intro e; exact hh.2 (by simp [e])
  field_simp
  ring

-- 199:7-31 notation LeibnizNotation | Identity differential, equality of linear maps and the quotient at nonzero steps.
theorem p199_l07 (d : ℝ) : HasDerivAt id 1 a ∧ p198_l12 id a h = h ∧
    definition_5_1_02 d = d • definition_5_1_02 1 ∧
    (h ≠ 0 → definition_5_1_02 d h / definition_5_1_02 1 h = d) := by
  refine ⟨hasDerivAt_id _,by simp [p198_l12],?_,?_⟩
  · ext; simp [definition_5_1_02,mul_comm]
  intro hn
  simp [definition_5_1_02,hn,mul_comm]

-- 199:34-200:12 claim BestConstantTerm | (5.17) The constant term is the deleted limit.
theorem p199_l34 : (fun x => f x-c) =o[approach E a] (fun _ => (1 : ℝ)) ↔
    Tendsto f (approach E a) (𝓝 c) := by
  rw [isLittleO_one_iff]
  exact tendsto_zero_iff_norm_tendsto_zero.trans tendsto_iff_norm_sub_tendsto_zero.symm

-- 200:13-49 claim ExtractCoefficient | (5.19) At each degree subtract the preceding polynomial, divide and take the unique limit.
theorem p200_l13 (n : ℕ) (P : ℝ → ℝ) (u :
    (fun x => f x - P x - c*(x-a)^n) =o[approach E a] (fun x => (x-a)^n)) :
    Tendsto (fun x => (f x-P x)/(x-a)^n) (approach E a) (𝓝 c) := by
  have v := u.tendsto_div_nhds_zero.add_const c
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : x-a ≠ 0 := sub_ne_zero.mpr hx.2
  field_simp
  ring

-- 200:4-201:15 proposition BestLinearFit | Proposition 1 and uniqueness in (5.18–21); continuity fixes the intercept.
theorem proposition_5_1_1 (ha : a ∈ E) (he : accum E a) (u : ContinuousWithinAt f E a) :
    (fun x => f x - c - d*(x-a)) =o[approach E a] (fun x => x-a) ↔
      c = f a ∧ HasDerivWithinAt f d E a := by
  letI : (approach E a).NeBot := he
  rw [← hasDerivWithinAt_sdiff_singleton,hasDerivWithinAt_iff_isLittleO]
  have v : Tendsto f (approach E a) (𝓝 (f a)) := u.mono sdiff_subset
  have k : Tendsto (fun x => x-a) (approach E a) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := E \ {a}) (a := a))).sub_const a
  constructor
  · intro w
    have z := tendsto_nhds_unique ((v.sub_const c).sub (k.const_mul d)) (w.trans_tendsto k)
    have e : c = f a := by linarith
    exact ⟨e,by simpa [e,mul_comm,approach] using w⟩
  rintro ⟨rfl,w⟩
  simpa [mul_comm,approach] using w

-- 201:16-25 definition TangentGraph | (5.22) Evaluate the line determined by the base value and slope.
def definition_5_1_4 (f : ℝ → ℝ) (a d x : ℝ) := f a + d*(x-a)

-- 201:4-31 figure SecantAndTangent | Fig. 5.3: secant gives the actual increment and tangent gives the differential.
theorem figure_5_3 (hn : h ≠ 0) :
    definition_5_1_4 f a (p198_l12 f a h/h) (a+h) = f (a+h) ∧
    definition_5_1_4 f a d (a+h) - f a = definition_5_1_02 d h := by
  simp [definition_5_1_4,p198_l12,definition_5_1_02,hn,mul_comm]
  field_simp <;> ring

-- 202:4-8 definition OrderOfContact | At least n, with both functions continuous at an accumulating member.
def definition_5_1_5 (E : Set ℝ) (a : ℝ) (f g : ℝ → ℝ) (n : ℕ) :=
  a ∈ E ∧ accum E a ∧ ContinuousWithinAt f E a ∧ ContinuousWithinAt g E a ∧
  (fun x => f x-g x) =o[approach E a] (fun x => (x-a)^n)

-- 202:9-32 claim TangentContact | First contact with the tangent; the same error after translation compares maps of displacements.
theorem p202_l09 (ha : a ∈ E) (he : accum E a) (u : HasDerivWithinAt f d E a) :
    definition_5_1_5 E a f (definition_5_1_4 f a d) 1 := by
  refine ⟨ha,he,u.continuousWithinAt,by unfold definition_5_1_4; fun_prop,?_⟩
  simpa [definition_5_1_4,sub_add_eq_sub_sub] using
    (proposition_5_1_1 ha he u.continuousWithinAt).mpr ⟨rfl,u⟩

-- 202:34-203:10 claim LimitingSecant | For graphs the finite limit of secant slopes is precisely the analytic tangent slope.
theorem p202_l34 (u : HasDerivWithinAt f d E a) (x : ℝ) :
    Tendsto (fun y => definition_5_1_4 f a ((f y-f a)/(y-a)) x)
      (approach E a) (𝓝 (definition_5_1_4 f a d x)) :=
  ((definition_5_1_1.mp u).mul_const (x-a)).const_add _

-- 203:11-204:12 claim VelocityCoordinates | A fixed linear coordinate change takes the velocity to the same vector in new coordinates.
theorem p203_l11 {r : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (p : ℝ × ℝ) (u : HasDerivAt r v a) : HasDerivAt (fun t => p + L (r t)) (L v) a :=
  (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a u).const_add _

abbrev PreliminaryDifferentiability := @definition_5_1_01
abbrev PreliminaryDifferential := @definition_5_1_02
abbrev RelativeDerivative := @definition_5_1_1
abbrev UniqueDifferential := @p197_l17
abbrev VanishingSlopeError := @p197_l41
abbrev Increment := @p198_l12
abbrev AdmissibleSteps := @definition_5_1_2
abbrev DifferentialMap := @definition_5_1_3
abbrev PrincipalLinearPart := @p198_l27
abbrev LeibnizNotation := @p199_l07
abbrev BestConstantTerm := @p199_l34
abbrev ExtractCoefficient := @p200_l13
abbrev BestLinearFit := @proposition_5_1_1
abbrev TangentGraph := @definition_5_1_4
abbrev SecantAndTangent := @figure_5_3
abbrev OrderOfContact := @definition_5_1_5
abbrev TangentContact := @p202_l09
abbrev LimitingSecant := @p202_l34
abbrev VelocityCoordinates := @p203_l11

end
end Zorich.MathematicalAnalysis1.Chapter05
