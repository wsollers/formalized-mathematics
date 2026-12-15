import Zorich.MathematicalAnalysis1.Chapter03.Growth
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real Asymptotics
variable {X : Type*} {L : Filter X} {f g h : X → ℝ}

abbrev puncture := 𝓝[≠] (0:ℝ)
lemma punctureId : Tendsto id puncture (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
lemma punctureNe : ∀ᶠ x in puncture, x ≠ 0 := self_mem_nhdsWithin

-- 162:35-38 example SineLinearization | The ratio proof gives both equivalence and the additive remainder.
theorem example_3_2_37 : sin ~[puncture] id ∧ (fun x => sin x-x) =o[puncture] id := by
  have h : sin ~[puncture] id := isEquivalent_of_tendsto_one example_3_2_9_d
  exact ⟨h,h.isLittleO⟩

-- 162:39-54 example LogLinearization | Apply the logarithm to the exponential limit near zero.
theorem example_3_2_38 : (fun x => log (1+x)) ~[puncture] id ∧
    Tendsto (fun x : ℝ => log (1+x)/x) puncture (𝓝 1) := by
  have h := example_3_2_21.log (exp_pos _).ne'
  rw [log_exp] at h
  have t : Tendsto (fun x : ℝ => log (1+x)/x) puncture (𝓝 1) := by
    apply h.congr'
    filter_upwards [punctureId.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))] with x p
    change -1 < x at p
    rw [Real.log_rpow (show 0 < 1+x by linarith)]; ring
  exact ⟨isEquivalent_of_tendsto_one t,t⟩

-- 162:55-163:7 example ExponentialLinearization | Invert the logarithm ratio at exp x minus one.
theorem example_3_2_39 : (fun x => exp x-1) ~[puncture] id ∧
    Tendsto (fun x => (exp x-1)/x) puncture (𝓝 1) := by
  have s : Tendsto (fun x => exp x-1) puncture puncture := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using punctureId.rexp.sub_const 1,
      punctureNe.mono fun x h => sub_ne_zero.mpr (by simpa using h : exp x ≠ 1)⟩
  have r : Tendsto (fun x => (exp x-1)/x) puncture (𝓝 1) := by
    simpa [Function.comp_def,inv_div] using (example_3_2_38.2.comp s).inv₀ one_ne_zero
  exact ⟨isEquivalent_of_tendsto_one r,r⟩

lemma derivativeRatio {F : ℝ → ℝ} {a c : ℝ} (h : HasDerivAt F c a) :
    Tendsto (fun t : ℝ => (F (a+t)-F a)/t) puncture (𝓝 c) := by
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hasDerivAt_iff_tendsto_slope_zero.mp h

-- 163:8-34 example PowerLinearization | Include the zero exponent, where both compared functions vanish.
theorem example_3_2_40 (r : ℝ) : Tendsto (fun x : ℝ => ((1+x)^r-1)/x) puncture (𝓝 r) ∧
    (fun x : ℝ => (1+x)^r-1-r*x) =o[puncture] id ∧
    (fun x : ℝ => (1+x)^r-1) ~[puncture] (fun x => r*x) := by
  have t : Tendsto (fun x : ℝ => ((1+x)^r-1)/x) puncture (𝓝 r) := by
    simpa using derivativeRatio (Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero))
  refine ⟨t,?_,?_⟩
  · apply (isLittleO_iff_tendsto' (punctureNe.mono fun x k u => (k u).elim)).mpr
    have h := t.sub_const r
    rw [sub_self] at h
    exact h.congr' (punctureNe.mono fun x p => by simp only [id]; field_simp <;> ring)
  by_cases k : r = 0
  · subst r; simp; exact IsEquivalent.refl
  apply isEquivalent_of_tendsto_one
  have h := t.div_const r
  rw [div_self k] at h
  exact h.congr fun x => by simp [div_div_eq_mul_div,mul_comm,div_eq_mul_inv,mul_assoc,mul_left_comm]

-- 163:35-45 proposition ReplaceFactor | Replacing one factor by an equivalent preserves a limit in either direction.
theorem proposition_3_2_3 (e : f ~[L] g) (h : X → ℝ) (a : ℝ) :
    Tendsto (f*h) L (𝓝 a) ↔ Tendsto (g*h) L (𝓝 a) :=
  (e.mul (IsEquivalent.refl (u := h))).tendsto_nhds_iff

lemma squareChange : Tendsto (fun x : ℝ => x^2) puncture puncture :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using punctureId.pow 2,
    punctureNe.mono fun _ k => pow_ne_zero 2 k⟩

-- 163:46-78 example LogCosineRatio | Replace sine, its square and the log increment before cancelling.
theorem example_3_2_41 :
    Tendsto (fun x : ℝ => log (cos x)/sin (x^2)) puncture (𝓝 (-1/2)) := by
  have a : Tendsto (fun x => -(sin x)^2) puncture (𝓝 0) := by simpa using (example_3_2_9_c.pow 2).neg
  have v := example_3_2_9_d.eventually (eventually_ne_nhds (show (1:ℝ) ≠ 0 by norm_num))
  have n : ∀ᶠ x in puncture, sin x ≠ 0 := v.mono fun x k h => k (by simp [h])
  have b : Tendsto (fun x => -(sin x)^2) puncture puncture :=
    tendsto_nhdsWithin_iff.mpr ⟨a,n.mono fun _ k => neg_ne_zero.mpr (pow_ne_zero _ k)⟩
  have c := example_3_2_38.2.comp b
  have d := example_3_2_9_d.comp squareChange
  have t := ((c.mul (example_3_2_9_d.pow 2)).div d one_ne_zero).const_mul (-1/2:ℝ)
  rw [one_pow, mul_one, div_one, mul_one] at t
  apply t.congr'
  filter_upwards [n,punctureNe,squareChange.eventually n] with x h p q
  simp only [Pi.div_apply, Function.comp_apply,show 1 + -(sin x)^2 = cos x^2 by linarith [sin_sq_add_cos_sq x],
    Real.log_pow,Nat.cast_ofNat]
  field_simp <;> ring

lemma sqrtScale : ∀ᶠ x : ℝ in atTop, √(x^2+x) = x*√(1+1/x) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  rw [show x^2+x = x^2*(1+1/x) by field_simp <;> ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq p.le]

-- 163:79-164:24 example InvalidSubtraction | Rationalization gives a nonzero limit despite equivalent leading terms.
theorem example_3_2_42 : (fun x : ℝ => √(x^2+x)) ~[atTop] id ∧
    Tendsto (fun x : ℝ => √(x^2+x)-x) atTop (𝓝 (1/2)) ∧
    Tendsto (fun x : ℝ => x-x) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => √(1+1/x)) atTop (𝓝 1) := by
    simpa [one_div] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1).sqrt
  refine ⟨definition_3_2_25.mpr ⟨_,t,sqrtScale.mono fun x h => h.trans (mul_comm _ _)⟩,?_,
    by simp⟩
  have r := (tendsto_const_nhds (x := (1:ℝ))).div (t.add_const 1) (by norm_num)
  norm_num at r
  apply r.congr'
  filter_upwards [sqrtScale,eventually_gt_atTop (0:ℝ)] with x k p
  simp only [Pi.div_apply, ← one_div] at *
  rw [k,div_eq_iff (by positivity : √(1+1/x)+1 ≠ 0)]
  have z := Real.sq_sqrt (show 0 ≤ 1+1/x by positivity)
  have hx : (1:ℝ) = x*(1/x) := by field_simp
  linear_combination -x*z + hx

-- 164:27-28 proposition LittleOhAddition | Independent residuals can be added.
theorem proposition_3_2_4_a (u : f =o[L] h) (v : g =o[L] h) : (f+g) =o[L] h := u.add v

-- 164:29-29 proposition LittleImpliesBig | Vanishing multipliers are bounded.
theorem proposition_3_2_4_b (u : f =o[L] g) : f =O[L] g := u.isBigO

-- 164:30-30 proposition MixedOhAddition | Mixing the two kinds gives the weaker bound.
theorem proposition_3_2_4_c (u : f =o[L] h) (v : g =O[L] h) : (f+g) =O[L] h := u.isBigO.add v

-- 164:31-31 proposition BigOhAddition | Two bounded factors have bounded sum.
theorem proposition_3_2_4_d (u : f =O[L] h) (v : g =O[L] h) : (f+g) =O[L] h := u.add v

-- 164:32-38 proposition OhQuotients | Divide both sides by the same nonzero function.
theorem proposition_3_2_4_e (h : X → ℝ) (_p : ∀ x, h x ≠ 0) :
    (f =o[L] g → (f/h) =o[L] (g/h)) ∧ (f =O[L] g → (f/h) =O[L] (g/h)) := by
  constructor
  · rw [definition_3_2_19,definition_3_2_19]
    rintro ⟨u,t,k⟩; exact ⟨u,t,k.mono fun x r => by simp only [Pi.div_apply,r,Pi.mul_apply,mul_div_assoc]⟩
  rw [definition_3_2_23,definition_3_2_23]
  rintro ⟨u,t,k⟩; exact ⟨u,t,k.mono fun x r => by simp only [Pi.div_apply,r,Pi.mul_apply,mul_div_assoc]⟩

-- 164:39-45 counterexample OhNotEquality | Doubling preserves little-oh; big-oh of one need not vanish.
theorem p164_l39 (u : f =o[L] g) :
    (fun x => 2*f x) =o[L] g ∧ ¬ ((1 : ℕ → ℝ) =o[atTop] (1 : ℕ → ℝ)) := by
  refine ⟨u.const_mul_left _,?_⟩
  intro k
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ))) (p158_l44.mp k))

-- 164:66-165:26 claim SquareRootByExpansion | Alternatively substitute the reciprocal into the half-power slope.
theorem p164_l66 : Tendsto (fun x : ℝ => √(x^2+x)-x) atTop (𝓝 (1/2)) := by
  have s := farInv.mono_left (show (atTop : Filter ℝ) ≤ infinityBase from le_sup_left)
  apply ((example_3_2_40 (1/2)).1.comp s).congr'
  filter_upwards [sqrtScale,eventually_gt_atTop (0:ℝ)] with x k p
  rw [Function.comp_apply,← Real.sqrt_eq_rpow,k]; field_simp <;> ring

abbrev SineLinearization := @example_3_2_37
abbrev LogLinearization := @example_3_2_38
abbrev ExponentialLinearization := @example_3_2_39
abbrev PowerLinearization := @example_3_2_40
abbrev ReplaceFactor := @proposition_3_2_3
abbrev LogCosineRatio := @example_3_2_41
abbrev InvalidSubtraction := @example_3_2_42
abbrev LittleOhAddition := @proposition_3_2_4_a
abbrev LittleImpliesBig := @proposition_3_2_4_b
abbrev MixedOhAddition := @proposition_3_2_4_c
abbrev BigOhAddition := @proposition_3_2_4_d
abbrev OhQuotients := @proposition_3_2_4_e
abbrev OhNotEquality := @p164_l39
abbrev SquareRootByExpansion := @p164_l66

end
end Zorich.MathematicalAnalysis1.Chapter03
