import Bartle.RealAnalysis.Chapter08.ParitySections

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Real Set Filter Topology Chapter06
variable {s x : ℝ} {f g : ℝ → ℝ}

abbrev p258_l64 (x : ℝ) := ((cos x)⁻¹,(sin x)⁻¹)
abbrev SecantAndCosecant := @p258_l64
theorem p258_l71 (x : ℝ) : (cos x ≠ 0 → tan x = sin x/cos x ∧
    (SecantAndCosecant x).1*cos x = 1) ∧
    (sin x ≠ 0 → cot x = cos x/sin x ∧ (SecantAndCosecant x).2*sin x = 1) :=
  ⟨fun p => ⟨tan_eq_sin_div_cos _,inv_mul_cancel₀ p⟩,
    fun p => ⟨cot_eq_cos_div_sin _,inv_mul_cancel₀ p⟩⟩
abbrev CircularQuotients := @p258_l71

-- The second derivative notation includes existence of the first derivative everywhere.
def oscillator (s : ℝ) (f : ℝ → ℝ) :=
  Differentiable ℝ f ∧ ∀ x, HasDerivAt (deriv f) (s*f x) x

lemma oscOf {v : ℝ → ℝ} (d : ∀ x, HasDerivAt f (v x) x)
    (e : ∀ x, HasDerivAt v (s*f x) x) : oscillator s f :=
  ⟨fun x => (d x).differentiableAt,by
    rw [show deriv f = v from funext fun x => (d x).deriv]; exact e⟩

lemma circlePair : oscillator (-1) cos ∧ oscillator (-1) sin := by
  refine ⟨oscOf (v := fun y => -sin y) hasDerivAt_cos (fun t => ?_),
    oscOf (v := cos) hasDerivAt_sin (fun t => ?_)⟩
  · simpa [Pi.neg_def] using (hasDerivAt_sin t).neg
  simpa using hasDerivAt_cos t

theorem theorem_8_4_1 : ∃ C S : ℝ → ℝ, oscillator (-1) C ∧ oscillator (-1) S ∧
    C 0 = 1 ∧ deriv C 0 = 0 ∧ S 0 = 0 ∧ deriv S 0 = 1 ∧
    Pointwise Cn C univ ∧ Pointwise Sn S univ :=
  ⟨cos,sin,circlePair.1,circlePair.2,cos_zero,by simp [(hasDerivAt_cos 0).deriv],
    sin_zero,by simp [(hasDerivAt_sin 0).deriv],(p259_l54 one_pos).2.2.1,(p260_l07 one_pos).2.1⟩
abbrev NormalizedOscillatorsExist := @theorem_8_4_1

theorem corollary_8_4_2 (x : ℝ) : HasDerivAt cos (-sin x) x ∧ HasDerivAt sin (cos x) x ∧
    ∀ n, Differentiable ℝ (iteratedDeriv n cos) ∧ Differentiable ℝ (iteratedDeriv n sin) :=
  ⟨hasDerivAt_cos _,hasDerivAt_sin _,fun n =>
    ⟨differentiable_iteratedDeriv_cos n,differentiable_iteratedDeriv_sin n⟩⟩
abbrev CircularDerivativeCycle := @corollary_8_4_2

theorem corollary_8_4_3 (x : ℝ) : cos x ^ 2 + sin x ^ 2 = 1 ∧
    HasDerivAt (fun t => cos t ^ 2 + sin t ^ 2) 0 x := by
  refine ⟨cos_sq_add_sin_sq _,?_⟩
  simp_rw [cos_sq_add_sin_sq]; exact hasDerivAt_const x 1
abbrev UnitCircleInvariant := @corollary_8_4_3

def oscJet (s : ℝ) (f : ℝ → ℝ) : Jet
  | 0 => f
  | 1 => deriv f
  | i+2 => fun t => s*oscJet s f i t

lemma oscOrders (h : oscillator s f) : AllOrders (oscJet s f) := by
  intro i x
  induction i using Nat.twoStepInduction with
  | zero => exact (h.1 x).hasDerivAt
  | one => exact h.2 x
  | more i ih _ => exact ih.const_mul s

theorem p261_l03 (h : oscillator s f) (k : oscillator s g) (u : f 0 = g 0)
    (v : deriv f 0 = deriv g 0) : oscillator s (f-g) ∧ ∀ i, oscJet s (f-g) i 0 = 0 := by
  have d : deriv (f-g) = fun x => deriv f x-deriv g x :=
    funext fun x => (((h.1 x).hasDerivAt).sub (k.1 x).hasDerivAt).deriv
  refine ⟨⟨h.1.sub k.1,fun x => ?_⟩,fun i => ?_⟩
  · rw [d,Pi.sub_apply,mul_sub]; exact (h.2 x).sub (k.2 x)
  induction i using Nat.twoStepInduction with
  | zero => simp [oscJet,u]
  | one => simp [oscJet,d,v]
  | more i ih _ => simp [oscJet,ih]
abbrev DifferenceHasZeroJet := @p261_l03

theorem p261_l07 (p : |s| = 1) (h : oscillator s f) (z : ∀ i, oscJet s f i 0 = 0) (x : ℝ) :
    ∃ K > 0, (∀ t ∈ uIcc 0 x, |f t| ≤ K ∧ |deriv f t| ≤ K) ∧
    ∀ n : ℕ, ∃ c ∈ uIcc 0 x, f x = oscJet s f (n+1) c * mon (n+1) x ∧
      (|oscJet s f (n+1) c| = |f c| ∨ |oscJet s f (n+1) c| = |deriv f c|) ∧
      |f x| ≤ K * mon (n+1) |x| := by
  have C : Continuous (deriv f) := continuous_iff_continuousAt.mpr fun t => (h.2 t).continuousAt
  obtain ⟨a,ha,ba⟩ := Chapter05.theorem_5_3_2 (h.1.continuous.continuousOn (s := uIcc 0 x))
  obtain ⟨b,hb,bb⟩ := Chapter05.theorem_5_3_2 (C.continuousOn (s := uIcc 0 x))
  have B (t) (i : t ∈ uIcc 0 x) : |f t| ≤ a+b ∧ |deriv f t| ≤ a+b :=
    ⟨by linarith [ba t i],by linarith [bb t i]⟩
  have S (i : ℕ) (t : ℝ) :
      |oscJet s f i t| = |f t| ∨ |oscJet s f i t| = |deriv f t| := by
    induction i using Nat.twoStepInduction with
    | zero => exact Or.inl rfl
    | one => exact Or.inr rfl
    | more i ih _ => simpa only [oscJet,abs_mul,p,one_mul] using ih
  refine ⟨a+b,by positivity,B,fun n => ?_⟩
  by_cases e : 0 = x
  · subst x
    have v : f 0 = 0 := z 0
    exact ⟨0,by simp,by simp [v,mon],S _ _,by simp [v,mon]⟩
  obtain ⟨c,i,t⟩ := expandAt (oscOrders h) n e
  have m := uIoo_subset_uIcc_self i
  have q : f x = oscJet s f (n+1) c * mon (n+1) x := by
    simp only [p196_l30,p196_l21,z,zero_div,zero_mul,Finset.sum_const_zero,sub_zero] at t
    change f x = _ at t
    rw [t,mon]; ring
  refine ⟨c,m,q,S _ _,?_⟩
  rw [q,abs_mul]
  refine mul_le_mul ?_ (monBound le_rfl _) (abs_nonneg _) (by positivity)
  exact (S (n+1) c).elim (fun e => e.trans_le (B c m).1) (fun e => e.trans_le (B c m).2)
abbrev OscillatorTaylorControl := @p261_l07

lemma oscUnique (p : |s| = 1) (h : oscillator s f) (k : oscillator s g) (u : f 0 = g 0)
    (v : deriv f 0 = deriv g 0) : f = g := by
  ext x
  obtain ⟨e,z⟩ := p261_l03 h k u v
  obtain ⟨K,_,_,w⟩ := p261_l07 p e z x
  have l := ((Real.summable_pow_div_factorial |x|).tendsto_atTop_zero.comp
    (tendsto_add_atTop_nat 1)).const_mul K
  rw [mul_zero] at l
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact ge_of_tendsto l (Eventually.of_forall fun n => by
    obtain ⟨_,_,_,_,b⟩ := w n; exact b)

theorem theorem_8_4_4 (h : oscillator (-1) f) :
    (f 0 = 1 → deriv f 0 = 0 → f = cos) ∧ (f 0 = 0 → deriv f 0 = 1 → f = sin) :=
  ⟨fun u v => oscUnique (by norm_num) h circlePair.1 (by simp [u])
    (by simp [v,(hasDerivAt_cos 0).deriv]),
    fun u v => oscUnique (by norm_num) h circlePair.2 (by simp [u])
      (by simp [v,(hasDerivAt_sin 0).deriv])⟩
abbrev CircularInitialDataUnique := @theorem_8_4_4

abbrev definition_8_4_5 := (Real.cos,Real.sin)
abbrev CosineAndSine := @definition_8_4_5

theorem p261_l46 : ∃ u v, oscillator (-1) u ∧ oscillator (-1) v ∧ u ≠ v := by
  exact ⟨cos,sin,circlePair.1,circlePair.2,fun h => by
    have e := congrFun h 0; simp at e⟩
abbrev EquationAloneNotUnique := @p261_l46

theorem p261_l53 (a b : ℝ) :
    let g := fun t => a*cos t+b*sin t
    oscillator (-1) g ∧ g 0 = a ∧ deriv g 0 = b ∧
      ∀ x, HasDerivAt g (-a*sin x+b*cos x) x := by
  have d (x) : HasDerivAt (fun t => a*cos t+b*sin t) (-a*sin x+b*cos x) x := by
    simpa [Pi.add_def] using ((hasDerivAt_cos x).const_mul a).add ((hasDerivAt_sin x).const_mul b)
  refine ⟨oscOf (v := fun x => -a*sin x+b*cos x) d (fun x => ?_),by simp,
    by simpa using (d 0).deriv,d⟩
  convert ((hasDerivAt_sin x).const_mul (-a)).add ((hasDerivAt_cos x).const_mul b) using 1 <;> first | rfl | ring
abbrev CircularLinearCombination := @p261_l53

theorem theorem_8_4_6 (h : oscillator (-1) f) :
    ∃ a b : ℝ, a = f 0 ∧ b = deriv f 0 ∧ ∀ x, f x = a*cos x+b*sin x := by
  obtain ⟨k,u,v,_⟩ := p261_l53 (f 0) (deriv f 0)
  exact ⟨_,_,rfl,rfl,congrFun (oscUnique (by norm_num) h k u.symm v.symm)⟩
abbrev AllCircularSolutions := @theorem_8_4_6

theorem theorem_8_4_7_v (x : ℝ) : cos (-x) = cos x ∧ sin (-x) = -sin x := ⟨cos_neg _,sin_neg _⟩
abbrev CircularParity := @theorem_8_4_7_v
theorem theorem_8_4_7_vi (x y : ℝ) :
    cos (x+y) = cos x*cos y-sin x*sin y ∧ sin (x+y) = sin x*cos y+cos x*sin y :=
  ⟨cos_add _ _,sin_add _ _⟩
abbrev CircularAddition := @theorem_8_4_7_vi

theorem p262_l11 : oscillator (-1) (fun t => cos (-t)) ∧ cos (-0) = 1 ∧
    deriv (fun t => cos (-t)) 0 = 0 := by
  have e : (fun t => cos (-t)) = cos := funext cos_neg
  rw [e]; exact ⟨circlePair.1,by simp,by simp [(hasDerivAt_cos 0).deriv]⟩
abbrev ReflectedCircularInitialData := @p262_l11

theorem p262_l15 (y : ℝ) :
    oscillator (-1) (fun x => cos (x+y)) ∧
    ∀ x, HasDerivAt (fun t => cos (t+y)) (-cos y*sin x-sin y*cos x) x := by
  have d (x : ℝ) : HasDerivAt (fun t => cos (t+y)) (-sin (x+y)) x := by
    simpa using ((hasDerivAt_id' x).add_const y).cos
  refine ⟨oscOf (v := fun t => -sin (t+y)) d (fun t => ?_),fun x => ?_⟩
  · simpa [Pi.neg_def] using ((hasDerivAt_id' t).add_const y).sin.neg
  convert d x using 1; rw [sin_add]; ring
abbrev TranslatedCosineCoefficients := @p262_l15

end
end Bartle.RealAnalysis.Chapter08
