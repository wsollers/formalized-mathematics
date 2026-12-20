import Trench.IntroductionToRealAnalysis.Chapter05.RelativeLimits
import Trench.IntroductionToRealAnalysis.Chapter05.Sizes

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real Metric
open scoped Topology
variable {n : ℕ}

theorem vecLimit {ι : Type*} {F : Filter ι} {g : ι → E n} {x : E n} :
    Tendsto g F (𝓝 x) ↔ ∀ i, Tendsto (fun t => g t i) F (𝓝 (x i)) := by
  rw [(PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds

theorem reach {D : Set (E n)} {x : E n} {c : ℝ → E n}
    (t : Tendsto c (𝓝[>] 0) (𝓝 x)) (m : ∀ᶠ s in 𝓝[>] 0, c s ∈ D ∧ c s ≠ x) :
    (puncture D x).NeBot := (show Tendsto c (𝓝[>] 0) (puncture D x) from tendsto_nhdsWithin_iff.mpr ⟨t,m⟩).neBot

theorem regularLimit {f g : E n → ℝ} {x : E n} {D : Set (E n)} {b : ℝ}
    (a : (puncture D x).NeBot) (c : ContinuousAt g x) (hx : g x = b)
    (e : EqOn g f D) : definition_5_2_1 D f x b := by
  subst b
  exact ⟨a,(c.continuousWithinAt (s := D \ {x})).tendsto.congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun _ h => e h.1)⟩

theorem full [NeZero n] (x : E n) : (puncture univ x).NeBot := by
  simp only [puncture,← compl_eq_univ_sdiff]; infer_instance

def roof (p : E 2) := 1-p 0^2-2*p 1^2

theorem example_5_2_9 : Continuous roof := by unfold roof; fun_prop

theorem example_5_2_1 (x : E 2) : definition_5_2_1 univ roof x (roof x) :=
  regularLimit (full x) example_5_2_9.continuousAt rfl (fun _ _ => rfl)

theorem example_5_2_12 : roof ⁻¹' Ici 0 = {p | p 0 ^ 2+2*p 1 ^ 2 ≤ 1} ∧
    ContinuousOn (fun p => √(roof p)) (roof ⁻¹' Ici 0) := by
  refine ⟨?_,example_5_2_9.sqrt.continuousOn⟩
  ext; simp [roof]; constructor <;> intro h <;> linarith

def cap (p : E 2) := sinc (√(roof p))

theorem example_5_2_13 : ContinuousOn cap {p | 0 ≤ roof p} ∧
    ∀ p, 0 < roof p → cap p = sin (√(roof p))/√(roof p) :=
  ⟨(continuous_sinc.comp example_5_2_9.sqrt).continuousOn,
    fun _ h => sinc_of_ne_zero (sqrt_pos.mpr h).ne'⟩

theorem example_5_2_10 (p : E 2) (e : roof p = 0) :
    cap p = 1 ∧ ContinuousWithinAt cap {q | 0 ≤ roof q} p :=
  ⟨by simp [cap,e],example_5_2_13.1 p e.ge⟩

theorem example_5_2_2 (p : E 2) (e : roof p = 0) :
    definition_5_2_1 {q | 0 < roof q} (fun q => sin (√(roof q))/√(roof q)) p 1 := by
  apply regularLimit (g := cap) _ (continuous_sinc.comp example_5_2_9.sqrt).continuousAt
    (example_5_2_10 p e).1 (fun q h => example_5_2_13.2 q h)
  apply reach (c := fun t : ℝ => (1-t) • p)
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_const.sub continuous_id).smul (continuous_const (y := p))).tendsto (0:ℝ))
      (s := Ioi 0) (f := fun t : ℝ => (1-t) • p))
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t ht h
    have k : 0 < roof ((1-t) • p) := by
      unfold roof at *; simp
      have a : 0 < t := ht
      have b : t < 1 := h
      nlinarith [congrArg (fun z : ℝ => (1-t)^2*z) e]
    exact ⟨k,fun l => by rw [l,e] at k; exact k.false⟩

def affine3 (x : E 3) := 3*x 0 + 4*x 1 + x 2 - 2
def cubes (x : E 2) := x 0^2 + x 0*x 1 + x 1^2
def phase (x : E 3) := x 0+4*x 1+2*x 2
def logWeight (x : E 2) := ‖x‖^2 * log (√(‖x‖^2))
def rootTrace (x : E 2) := √(x 0-x 1)*sinc (x 0-x 1)
def flatExp (x : E n) := ‖x‖⁻¹ * exp (-‖x‖⁻¹)

theorem exercise_5_2_9_a : Continuous affine3 := by unfold affine3; fun_prop

theorem exercise_5_2_9_b : Continuous cubes ∧
    ∀ x : E 2, x 0 ≠ x 1 → cubes x = (x 0^3-x 1^3)/(x 0-x 1) := by
  refine ⟨by unfold cubes; fun_prop,fun x h => ?_⟩
  unfold cubes; rw [eq_div_iff (sub_ne_zero.mpr h)]; ring

theorem exercise_5_2_9_c : Continuous (sinc ∘ phase) ∧
    ∀ x, phase x ≠ 0 → sinc (phase x) = sin (phase x)/phase x :=
  ⟨continuous_sinc.comp (by unfold phase; fun_prop),fun _ h => sinc_of_ne_zero h⟩

theorem exercise_5_2_9_d : Continuous logWeight := by
  have h := (Real.continuous_mul_log.comp
    (show Continuous (fun x : E 2 => ‖x‖^2) by fun_prop)).div_const 2
  convert h using 1; funext x; simp [logWeight,Real.log_sqrt (sq_nonneg _)]; ring

theorem exercise_5_2_9_e : Continuous rootTrace ∧
    (∀ x : E 2, x 1 < x 0 → rootTrace x = sin (x 0-x 1)/√(x 0-x 1)) ∧
    (∀ x : E 2, x 0 ≤ x 1 → rootTrace x = 0) := by
  have c : Continuous (fun x : E 2 => x 0 - x 1) := by fun_prop
  refine ⟨c.sqrt.mul (continuous_sinc.comp c),
    fun x h => ?_,fun x h => by simp [rootTrace,sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]⟩
  have p := sub_pos.mpr h
  rw [rootTrace,sinc_of_ne_zero p.ne',eq_div_iff (sqrt_pos.mpr p).ne']
  field_simp; nlinarith [congrArg (fun y => y*sin (x 0-x 1)) (sq_sqrt p.le)]

theorem normRight [NeZero n] :
    Tendsto (fun x : E n => ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_norm.tendsto (0:E n)).mono_left (nhdsWithin_le_nhds (s := {(0:E n)}ᶜ)),(eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => norm_pos_iff.mpr h⟩

theorem exercise_5_2_9_f [NeZero n] : Continuous (flatExp (n := n)) := by
  rw [continuous_iff_continuousAt]
  intro x; by_cases h : x = 0
  · subst x
    rw [← continuousWithinAt_univ,← continuousWithinAt_sdiff_self,← compl_eq_univ_sdiff]
    unfold flatExp
    simpa [ContinuousWithinAt,Function.comp_def] using
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_inv_nhdsGT_zero.comp (normRight (n := n)))
  · unfold flatExp; fun_prop (disch := exact norm_ne_zero_iff.mpr h)

-- A scalar modulus yields a radius for all coordinates, including singular formulas
-- which agree with the continuous comparison only on the admitted domain.
def epsDelta (D : Set (E n)) (f : E n → ℝ) (x : E n) (b : ℝ) :=
  AccPt x (𝓟 D) ∧ ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y ∈ D,
    y ≠ x → ‖y-x‖ < δ → |f y-b| < ε

private theorem viaRadius {D : Set (E n)} {f g : E n → ℝ} {x : E n} {b : ℝ}
    (a : (puncture D x).NeBot) (c : Continuous g) (hx : g x = b)
    (e : EqOn g f D) : epsDelta D f x b := by
  refine ⟨accPt_principal_iff_nhdsWithin.mpr a,fun ε h => ?_⟩
  obtain ⟨δ,p,k⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := x)) ε h
  refine ⟨δ,p,fun y hy _ d => ?_⟩
  rw [← hx,← e hy,← Real.dist_eq]; exact k (by rwa [dist_eq_norm])

theorem exercise_5_2_1_a : epsDelta univ affine3 !₂[1,2,1] 10 := by
  refine ⟨accPt_principal_iff_nhdsWithin.mpr (full _),fun ε h =>
    ⟨ε/8,by positivity,fun y _ _ d => ?_⟩⟩
  have H (i : Fin 3) := abs_lt.mp ((boundCoord _ i).trans_lt d)
  have a := H 0; have b := H 1; have c := H 2
  change -(ε/8) < y 2 - 1 ∧ y 2 - 1 < ε/8 at c
  norm_num at a b c; unfold affine3; rw [abs_lt]; constructor <;> linarith

theorem offDiag (a : ℝ) (D : Set (E 2)) (h : ∀ x ∈ Ioi a, (!₂[x,a] : E 2) ∈ D) :
    (puncture D !₂[a,a]).NeBot := by
  apply reach (c := fun t => !₂[a+t,a])
  · apply vecLimit.mpr; intro i; fin_cases i
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_add a)
        (s := Ioi (0:ℝ)) (a := 0))
    · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have p := lt_add_of_pos_right a (show 0 < t from ht)
    exact ⟨h _ p,fun e => p.ne' (congrArg (fun x : E 2 => x 0) e)⟩

theorem exercise_5_2_1_b : epsDelta {x : E 2 | x 0 ≠ x 1}
    (fun x => (x 0^3-x 1^3)/(x 0-x 1)) !₂[1,1] 3 :=
  viaRadius (offDiag 1 _ fun x h => (show 1 < x from h).ne') exercise_5_2_9_b.1
    (by norm_num [cubes]) (fun x h => exercise_5_2_9_b.2 x h)

theorem exercise_5_2_1_c : epsDelta {x | phase x ≠ 0} (fun x => sin (phase x)/phase x)
    !₂[-2,1,-1] 1 := by
  refine viaRadius ?_ exercise_5_2_9_c.1 (by change sinc (-2+4*1+2*(-1)) = 1; norm_num) (fun x h => exercise_5_2_9_c.2 x h)
  apply reach (c := fun t => !₂[-2+t,1,-1])
  · apply vecLimit.mpr; intro i; fin_cases i
    · simpa [Pi.add_def] using! ((continuous_const.add continuous_id).tendsto (0:ℝ) :
        Tendsto (fun t : ℝ => -2+t) (𝓝 0) (𝓝 (-2+0))).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
    all_goals exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    have e : phase !₂[-2+t,1,-1] ≠ 0 := by change -2+t+4*1+2*(-1) ≠ 0; linarith
    exact ⟨e,fun eq => e (by rw [eq]; change (-2:ℝ)+4*1+2*(-1) = 0; norm_num)⟩

theorem exercise_5_2_1_d : epsDelta {0}ᶜ logWeight 0 0 :=
  viaRadius (by simp [puncture,Set.sdiff_eq]; infer_instance) exercise_5_2_9_d
    (by simp [logWeight]) (fun _ _ => rfl)

theorem exercise_5_2_1_e : epsDelta {x : E 2 | x 1 < x 0}
    (fun x => sin (x 0-x 1)/√(x 0-x 1)) !₂[2,2] 0 :=
  viaRadius (offDiag 2 _ fun _ h => h) exercise_5_2_9_e.1
    (by simp [rootTrace]) (fun x h => exercise_5_2_9_e.2.1 x h)

theorem exercise_5_2_1_f [NeZero n] : epsDelta {(0:E n)}ᶜ flatExp 0 0 :=
  viaRadius (by simp [puncture,Set.sdiff_eq]; infer_instance) exercise_5_2_9_f
    (by simp [flatExp]) (fun _ _ => rfl)

abbrev ContinuousQuadraticRoof := @example_5_2_9 -- 320:14-16
abbrev QuadraticRoofLimit := @example_5_2_1 -- 313:3-42
abbrev EllipticalRootDomain := @example_5_2_12 -- 322:32-45
abbrev ContinuousEllipticalSinc := @example_5_2_13 -- 323:3-39
abbrev EllipticalBoundaryValue := @example_5_2_10 -- 320:17-33
abbrev InteriorTraceAtEllipse := @example_5_2_2 -- 313:45-314:42
abbrev AffineContinuation := @exercise_5_2_9_a -- 326:29-31
abbrev DiagonalContinuationOfCubes := @exercise_5_2_9_b -- 326:29-31
abbrev SincAcrossAPlane := @exercise_5_2_9_c -- 326:29-31
abbrev LogWeightContinuation := @exercise_5_2_9_d -- 326:29-31
abbrev HalfPlaneTraceAndGlobalExtension := @exercise_5_2_9_e -- 326:29-31
abbrev ExponentialSuppressionAtZero := @exercise_5_2_9_f -- 326:29-31
abbrev AffineRadius := @exercise_5_2_1_a -- 324:32-34
abbrev CubeDifferenceRadius := @exercise_5_2_1_b -- 324:35-38
abbrev HyperplaneSincRadius := @exercise_5_2_1_c -- 324:39-43
abbrev RadialLogRadius := @exercise_5_2_1_d -- 325:3-5
abbrev RootQuotientRadius := @exercise_5_2_1_e -- 325:6-9
abbrev FlatExponentialRadius := @exercise_5_2_1_f -- 325:10-14

end Trench.IntroductionToRealAnalysis.Chapter05
