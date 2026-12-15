import Bartle.RealAnalysis.Chapter05.PointExercises

/-! §5.2. Algebra on a fixed domain and composition between domains. -/
namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Real Chapter04
variable {f g h : ℝ → ℝ} {A B : Set ℝ} {c : ℝ}

theorem p137_l20 (f g h : ℝ → ℝ) (b : ℝ) (z : ∀ x ∈ A, h x ≠ 0) (hc : c ∈ A) :
    (f+g) c = f c+g c ∧ (f-g) c = f c-g c ∧ (f*g) c = f c*g c ∧
      (b • f) c = b*f c ∧ (f/h) c = f c/h c := by
  simp [smul_eq_mul]

theorem theorem_5_2_1_a (_ : c ∈ A) (p : ContinuousWithinAt f A c)
    (q : ContinuousWithinAt g A c) (b : ℝ) :
    ContinuousWithinAt (f+g) A c ∧ ContinuousWithinAt (f-g) A c ∧
      ContinuousWithinAt (f*g) A c ∧ ContinuousWithinAt (fun x => b*f x) A c :=
  ⟨p.add q,p.sub q,p.mul q,continuousWithinAt_const.mul p⟩
theorem theorem_5_2_1_b (hc : c ∈ A) (p : ContinuousWithinAt f A c)
    (q : ContinuousWithinAt h A c) (z : ∀ x ∈ A, h x ≠ 0) :
    ContinuousWithinAt (f/h) A c := p.div q (z c hc)

theorem theorem_5_2_2_a (p : ContinuousOn f A) (q : ContinuousOn g A) (b : ℝ) :
    ContinuousOn (f+g) A ∧ ContinuousOn (f-g) A ∧ ContinuousOn (f*g) A ∧
      ContinuousOn (fun x => b*f x) A :=
  ⟨p.add q,p.sub q,p.mul q,continuousOn_const.mul p⟩
theorem theorem_5_2_2_b (p : ContinuousOn f A) (q : ContinuousOn h A) (z : ∀ x ∈ A, h x ≠ 0) :
    ContinuousOn (f/h) A := p.div q z
theorem p138_l17_counterexample :
    let d : ℝ → ℝ := fun _ => 1
    ContinuousAt d 0 ∧ d 0 ≠ 0 ∧ ¬ ContinuousWithinAt (Real.sign/d) {x | d x ≠ 0} 0 := by
  refine ⟨continuousAt_const,one_ne_zero,?_⟩
  simpa [Pi.div_def,continuousWithinAt_univ] using example_5_1_6_f.2
theorem p138_l10 (hc : c ∈ A) (z : h c ≠ 0) (q : ContinuousWithinAt h A c) :
    c ∈ {x ∈ A | h x ≠ 0} ∧ ContinuousWithinAt h {x ∈ A | h x ≠ 0} c ∧
      ∀ x ∈ {x ∈ A | h x ≠ 0}, (f/h) x = f x/h x :=
  ⟨⟨hc,z⟩,q.mono (fun _ hx => hx.1),fun _ _ => rfl⟩
theorem p138_l17_corrected (hc : c ∈ A) (z : h c ≠ 0) (p : ContinuousWithinAt f A c)
    (q : ContinuousWithinAt h A c) :
    ContinuousWithinAt h {x ∈ A | h x ≠ 0} c ∧ ContinuousWithinAt (f/h) {x ∈ A | h x ≠ 0} c :=
  ⟨(p138_l10 (f := f) hc z q).2.1,(p.div q z).mono fun _ hx => hx.1⟩
theorem p138_l20 (p : ContinuousOn f A) (q : ContinuousOn h A) :
    ContinuousOn (f/h) {x ∈ A | h x ≠ 0} :=
  fun x hx => (p138_l17_corrected hx.1 hx.2 (p x hx.1) (q x hx.1)).2

theorem example_5_2_3_a (p : Polynomial ℝ) : Continuous p.eval := p.continuous
theorem p138_l35_counterexample : {x : ℝ | (0 : Polynomial ℝ).eval x = 0}.Infinite := by
  simpa using (infinite_univ : (univ : Set ℝ).Infinite)
theorem p138_l35_corrected (q : Polynomial ℝ) (h : q ≠ 0) : {x | q.eval x = 0}.Finite :=
  Polynomial.finite_setOf_isRoot h
theorem example_5_2_3_b (p q : Polynomial ℝ) :
    ContinuousOn (fun x => p.eval x/q.eval x) {x | q.eval x ≠ 0} :=
  p.continuous.continuousOn.div q.continuous.continuousOn fun _ hx => hx

theorem halfAngles (u v : ℝ) :
    sin (u+v)-sin (u-v) = 2*sin v*cos u ∧ cos (u+v)-cos (u-v) = -2*sin u*sin v := by
  rw [sin_add,sin_sub,cos_add,cos_sub]; constructor <;> ring
theorem p138_l54 (x y z : ℝ) : |sin z| ≤ |z| ∧ |cos z| ≤ 1 ∧
    sin x-sin y = 2*sin ((x-y)/2)*cos ((x+y)/2) ∧ |sin x-sin y| ≤ |x-y| := by
  refine ⟨abs_sin_le_abs,abs_cos_le_one _,?_,abs_sin_sub_sin_le _ _⟩
  convert (halfAngles ((x+y)/2) ((x-y)/2)).1 using 2 <;> congr 1 <;> ring
theorem example_5_2_3_c : Continuous sin := continuous_sin
theorem p139_l03 (x y z : ℝ) : |sin z| ≤ |z| ∧ |sin z| ≤ 1 ∧
    cos x-cos y = -2*sin ((x+y)/2)*sin ((x-y)/2) ∧ |cos x-cos y| ≤ |x-y| ∧
    cos x = sin (x+π/2) := by
  refine ⟨abs_sin_le_abs,abs_sin_le_one _,?_,abs_cos_sub_cos_le _ _,(sin_add_pi_div_two _).symm⟩
  convert (halfAngles ((x+y)/2) ((x-y)/2)).2 using 2 <;> congr 1 <;> ring
theorem example_5_2_3_d : Continuous cos := continuous_cos
theorem example_5_2_3_e :
    ContinuousOn tan {x | cos x ≠ 0} ∧ ContinuousOn (fun x => cos x/sin x) {x | sin x ≠ 0} ∧
    ContinuousOn (fun x => 1/cos x) {x | cos x ≠ 0} ∧ ContinuousOn (fun x => 1/sin x) {x | sin x ≠ 0} ∧
    ∀ x : ℝ, sin x ≠ 0 ↔ ∀ n : ℤ, x ≠ n*π := by
  refine ⟨?_,continuous_cos.continuousOn.div continuous_sin.continuousOn (fun _ h => h),
    continuousOn_const.div continuous_cos.continuousOn (fun _ h => h),
    continuousOn_const.div continuous_sin.continuousOn (fun _ h => h),fun x => ?_⟩
  · simp_rw [show tan = fun x => sin x/cos x from funext tan_eq_sin_div_cos]
    exact continuous_sin.continuousOn.div continuous_cos.continuousOn fun _ h => h
  · rw [ne_eq, sin_eq_zero_iff, not_exists]
    exact forall_congr' fun _ => ne_comm

theorem theorem_5_2_4_a (_ : c ∈ A) (p : ContinuousWithinAt f A c) :
    ContinuousWithinAt (fun x => |f x|) A c := p.abs
theorem theorem_5_2_4_b (p : ContinuousOn f A) : ContinuousOn (fun x => |f x|) A := p.abs
theorem theorem_5_2_5_a (_ : c ∈ A) (_ : ∀ x ∈ A, 0 ≤ f x) (p : ContinuousWithinAt f A c) :
    ContinuousWithinAt (fun x => √(f x)) A c := p.sqrt
theorem theorem_5_2_5_b (_ : ∀ x ∈ A, 0 ≤ f x) (p : ContinuousOn f A) :
    ContinuousOn (fun x => √(f x)) A := p.sqrt

theorem theorem_5_2_6 (s : MapsTo f A B) (_ : c ∈ A) (p : ContinuousWithinAt f A c)
    (q : ContinuousWithinAt g B (f c)) : ContinuousWithinAt (g ∘ f) A c := q.comp p s
theorem figure_5_2_1 (s : MapsTo f A B) (hc : c ∈ A) (p : ContinuousWithinAt f A c)
    (q : ContinuousWithinAt g B (f c)) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∃ r > 0, MapsTo f (A ∩ Metric.ball c r) (B ∩ Metric.ball (f c) d) ∧
      MapsTo g (B ∩ Metric.ball (f c) d) (Metric.ball (g (f c)) ε) := by
  obtain ⟨d,hd,D⟩ := figure_5_1_1 (s hc) q he
  obtain ⟨r,hr,R⟩ := figure_5_1_1 hc p hd
  exact ⟨d,hd,r,hr,fun x hx => ⟨s hx.1,R hx⟩,D⟩
theorem theorem_5_2_7 (p : ContinuousOn f A) (q : ContinuousOn g B) (s : MapsTo f A B) :
    ContinuousOn (g ∘ f) A := q.comp p s
theorem example_5_2_8_a (p : ContinuousOn f A) : (∀ x y : ℝ, abs (|x| - |y|) ≤ |x-y|) ∧
    ContinuousOn (abs ∘ f) A := ⟨hint_5_1_10,theorem_5_2_7 p
      (continuous_iff_continuousAt.mpr exercise_5_1_10).continuousOn (mapsTo_univ _ _)⟩
theorem example_5_2_8_b (p : ContinuousOn f A) (s : ∀ x ∈ A, 0 ≤ f x) :
    ContinuousOn sqrt (Ici 0) ∧ ContinuousOn (sqrt ∘ f) A :=
  ⟨continuous_sqrt.continuousOn,theorem_5_2_7 p (continuous_sqrt.continuousOn (s := Ici 0)) (fun x hx => s x hx)⟩
theorem example_5_2_8_c (p : ContinuousOn f A) : ContinuousOn (sin ∘ f) A :=
  theorem_5_2_7 p example_5_2_3_c.continuousOn (mapsTo_univ _ _)
theorem p140_l33 : ContinuousOn waves {0}ᶜ ∧ ∀ L, ¬ ContinuousAt (Function.update waves 0 L) 0 :=
  ⟨example_5_2_8_c (continuousOn_const.div continuousOn_id fun _ hx => hx),example_5_1_8_a⟩

abbrev DenominatorAlone := @p138_l17_counterexample
abbrev QuotientOnNonzeroSet := @p138_l17_corrected
abbrev PointwiseFunctionArithmetic := @p137_l20
abbrev PointAlgebra := @theorem_5_2_1_a
abbrev PointQuotient := @theorem_5_2_1_b
abbrev DomainAlgebra := @theorem_5_2_2_a
abbrev DomainQuotient := @theorem_5_2_2_b
abbrev RestrictedQuotient := @p138_l10
abbrev RemoveZeros := @p138_l20
abbrev PolynomialContinuous := @example_5_2_3_a
abbrev ZeroPolynomialRoots := @p138_l35_counterexample
abbrev NonzeroPolynomialRoots := @p138_l35_corrected
abbrev RationalContinuous := @example_5_2_3_b
abbrev SineDifferences := @p138_l54
abbrev SineContinuous := @example_5_2_3_c
abbrev CosineDifferences := @p139_l03
abbrev CosineContinuous := @example_5_2_3_d
abbrev TrigonometricQuotients := @example_5_2_3_e
abbrev PointAbs := @theorem_5_2_4_a
abbrev DomainAbs := @theorem_5_2_4_b
abbrev PointRoot := @theorem_5_2_5_a
abbrev DomainRoot := @theorem_5_2_5_b
abbrev PointComposition := @theorem_5_2_6
abbrev CompositionWindows := @figure_5_2_1
abbrev DomainComposition := @theorem_5_2_7
abbrev ComposeAbsolute := @example_5_2_8_a
abbrev ComposeRoot := @example_5_2_8_b
abbrev ComposeSine := @example_5_2_8_c
abbrev PuncturedWave := @p140_l33

end
end Bartle.RealAnalysis.Chapter05
