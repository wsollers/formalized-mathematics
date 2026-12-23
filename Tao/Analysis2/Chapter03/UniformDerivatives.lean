import Tao.Analysis2.Chapter03.UniformIntegration
import Tao.Analysis1.Chapter11.Fundamental
import Tao.Analysis1.Chapter10.Rules

/-! §3.7. Recovering the limit from a base value and the limiting derivative (PDF 70–71). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11

variable {a b x₀ L : ℝ} {F D : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem integralOfSlope {f d : ℝ → ℝ} (hd : Antiderivative (Icc a b) d f)
    (hc : ContinuousOn d (Icc a b)) : Increments (Icc a b) d f := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · rw [Icc_self,sub_self]
    exact remark_11_3_8 subsingleton_singleton _
  have hsub := Icc_subset_Icc hx.1 hy.2
  obtain ⟨t,ht⟩ := corollary_11_5_2 (hc.mono hsub)
  rwa [← theorem_11_9_4 hlt ht (hd.segment hlt hsub)]

theorem p070_l21 (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Icc a b) :
    (x₀ ≤ x → RI (Icc x₀ x) (D n) (F n x - F n x₀)) ∧
    (x ≤ x₀ → RI (Icc x x₀) (D n) (-(F n x - F n x₀))) := by
  have h := integralOfSlope (hd n hn) (hc n hn)
  exact ⟨h hx₀ hx,fun hl => by rw [neg_sub]; exact h hx hx₀ hl⟩

abbrev OrientedDerivativeIntegrals := @p070_l21

theorem p070_l39 (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b))
    (ht : UniformOnSet (Icc a b) D g) : ContinuousOn g (Icc a b) := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuousBridge.mp
  exact corollary_3_3_2 example_1_1_4 ht (fun n hn =>
    continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp (hc n hn)))

abbrev LimitingDerivativeContinuous := @p070_l39

def p070_l42 (a x₀ L : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  L - primitive a g x₀ + primitive a g x

abbrev AnchoredPrimitive := p070_l42

theorem anchoredValue (a x₀ L : ℝ) (g : ℝ → ℝ) : AnchoredPrimitive a x₀ L g x₀ = L := by
  rw [AnchoredPrimitive,p070_l42,sub_add_cancel]

theorem anchoredSlope (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (h : ContinuousOn g (Icc a b)) (x₀ L : ℝ) :
    Antiderivative (Icc a b) g (AnchoredPrimitive a x₀ L g) := by
  obtain ⟨t,ht⟩ := corollary_11_5_2 h
  have hi : Increments (Icc a b) g (primitive a g) := fun _ u _ v => p313_l18 ht u v
  intro x hx
  have hcl := (hd 1 zero_lt_one x hx).2.1
  have hg := primitiveSlope boxCC hi hx hcl (h x hx)
  have hc : HasSlope (Icc a b) (fun _ => L - primitive a g x₀) x 0 :=
    theorem_10_1_13_a hx hcl ⟨_,fun _ _ => rfl⟩
  have hi' := theorem_10_1_13_c hc hg
  rw [zero_add] at hi'
  exact hi'

theorem distanceOnInterval {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x-y| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem incrementDifference {f u d v : ℝ → ℝ} {δ x : ℝ}
    (hd : Increments (Icc a b) d f) (hv : Increments (Icc a b) v u)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (hb : ∀ z ∈ Icc a b, |d z - v z| ≤ δ) :
    |(f x - u x) - (f x₀ - u x₀)| ≤ δ * |x-x₀| := by
  have hi : Increments (Icc a b) (d-v) (f-u) := by
    intro p hp q hq h
    have hh := (hd hp hq h).sub (hv hp hq h)
    rw [show f q - f p - (u q - u p) = (f-u) q - (f-u) p by simp only [Pi.sub_apply]; ring] at hh
    exact hh
  simpa only [sub_zero,zero_mul,add_zero,Pi.sub_apply] using
    p314_l17 hi hx₀ hx (c := 0) (ε := δ)
      (fun z hz => by simpa using hb z (ordConnected_Icc.uIcc_subset hx₀ hx hz))

theorem theorem_3_7_1 (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b)) (ht : UniformOnSet (Icc a b) D g)
    (hx₀ : x₀ ∈ Icc a b) (hl : ConvergesIn RealDistance 1 (fun n => F n x₀) L) :
    UniformOnSet (Icc a b) F (AnchoredPrimitive a x₀ L g) ∧
    Antiderivative (Icc a b) g (AnchoredPrimitive a x₀ L g) := by
  have hg := p070_l39 hc ht
  have hφ := anchoredSlope hd hg x₀ L
  refine ⟨fun ε hε => ?_,hφ⟩
  obtain ⟨δ,hδ,hm⟩ := exists_pos_mul_lt (half_pos hε) (b-a)
  obtain ⟨N,_,hN⟩ := ht _ hδ
  obtain ⟨M,_,hM⟩ := hl _ (half_pos hε)
  refine ⟨N+M+1,by omega,fun n hn x => ?_⟩
  have hd' := integralOfSlope (hd n (by omega)) (hc n (by omega))
  have h₁ := incrementDifference hd' (integralOfSlope hφ hg) hx₀ x.property
    (δ := δ) fun z hz => (hN n (by omega) ⟨z,hz⟩).le
  rw [anchoredValue] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (distanceOnInterval x.property hx₀) hδ.le)
  have h₃ : |F n x₀ - L| ≤ ε/2 := hM n (by omega)
  change |F n x - AnchoredPrimitive a x₀ L g x| < ε
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp h₂).1,(abs_le.mp h₃).1],
    by linarith [(abs_le.mp h₂).2,(abs_le.mp h₃).2]⟩

abbrev UniformDerivativeLimit := @theorem_3_7_1
abbrev exercise_3_7_1 := @theorem_3_7_1
abbrev VerifyUniformDerivativeLimit := @exercise_3_7_1

end

end Tao.Analysis2.Chapter03
