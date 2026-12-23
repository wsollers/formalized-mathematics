import Tao.Analysis2.Chapter03.UniformDerivatives

/-! Exercise 3.7.2. The mean value argument uses no continuity of the derivatives (PDF 71). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter Topology Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11

variable {a b x₀ x L δ : ℝ} {F D : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

theorem exercise_3_7_2_hint {f u d v : ℝ → ℝ}
    (hd : Antiderivative (Icc a b) d f) (hv : Antiderivative (Icc a b) v u)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (hb : ∀ z ∈ Icc a b, |d z - v z| ≤ δ) :
    |(f x - u x) - (f x₀ - u x₀)| ≤ δ * |x-x₀| := by
  have h : Antiderivative (Icc a b) (d-v) (f-u) :=
    fun z hz => theorem_10_1_13_f (hd z hz) (hv z hz)
  have ordered (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (h₀ : p < q) :
      |(f-u) q - (f-u) p| ≤ δ * |q-p| := by
    have hs := Icc_subset_Icc hp.1 hq.2
    obtain ⟨z,hz,he⟩ := h.chord h₀ hs
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z (hs (Ioo_subset_Icc_self hz))) (abs_nonneg _)
  rcases lt_trichotomy x₀ x with h₀|rfl|h₀
  · exact ordered _ _ hx₀ hx h₀
  · simp
  · rw [abs_sub_comm,abs_sub_comm x]
    exact ordered _ _ hx hx₀ h₀

abbrev MeanValueDifferenceBound := @exercise_3_7_2_hint

theorem uniformCauchyFromDerivatives
    (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (ht : UniformOnSet (Icc a b) D g)
    (hx₀ : x₀ ∈ Icc a b) (hl : ConvergesIn RealDistance 1 (fun n => F n x₀) L) :
    ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ y ∈ Icc a b, |F j y - F k y| < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hm⟩ := exists_pos_mul_lt (half_pos hε) (b-a)
  obtain ⟨N,_,hN⟩ := ht _ (half_pos hδ)
  have hc : CauchyIn RealDistance (fun n => F n x₀) :=
    lemma_1_4_7 example_1_1_4 (convergenceBridge.mpr (convergenceBridge.mp hl))
  obtain ⟨M,hM⟩ := hc _ (half_pos hε)
  refine ⟨N+M+1,fun j hj k hk y hy => ?_⟩
  have hb (z) (hz : z ∈ Icc a b) : |D j z - D k z| ≤ δ := by
    have h₁ : |D j z - g z| < δ/2 := hN j (by omega) ⟨z,hz⟩
    have h₂ : |D k z - g z| < δ/2 := hN k (by omega) ⟨z,hz⟩
    rw [show D j z - D k z = (D j z - g z) - (D k z - g z) by ring]
    exact (abs_sub ..).trans (by linarith)
  have hh := (exercise_3_7_2_hint (hd j (by omega)) (hd k (by omega)) hx₀ hy hb).trans
    (mul_le_mul_of_nonneg_left (distanceOnInterval hy hx₀) hδ.le)
  have hb' : |F j x₀ - F k x₀| < ε/2 := hM j (by omega) k (by omega)
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp hh).1,(abs_lt.mp hb').1],
    by linarith [(abs_le.mp hh).2,(abs_lt.mp hb').2]⟩

theorem uniformCauchyReal {I : Set ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ y ∈ I, |F j y - F k y| < ε) :
    ∃ f, UniformOnSet I F f := by
  classical
  have hc (x : I) : CauchyIn RealDistance (fun n => F n x) := by
    intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨N,fun j hj k hk => hN j hj k hk x x.property⟩
  choose u hu using fun x => example_1_4_11.1 _ (hc x)
  let f (x : ℝ) := if hx : x ∈ I then u ⟨x,hx⟩ else 0
  refine ⟨f,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := h _ (half_pos hε)
  refine ⟨N+1,by omega,fun j hj x => ?_⟩
  obtain ⟨M,_,hM⟩ := hu x _ (half_pos hε)
  let k := max N M
  have he : f x = u x := dif_pos x.property
  change RealDistance (F j x) (f x) < ε
  rw [he]
  exact (example_1_1_4.triangle _ (F k x) _).trans_lt
    ((add_lt_add_of_lt_of_le (hN j (by omega) k (le_max_left ..) x x.property)
      (hM k (le_max_right ..))).trans_eq (add_halves ε))

theorem limitingIncrementError {f : ℝ → ℝ}
    (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (ht : UniformOnSet (Icc a b) D g) (hf : UniformOnSet (Icc a b) F f)
    {n : ℕ} (hn : 0 < n) (hb : ∀ z ∈ Icc a b, |D n z - g z| ≤ δ)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    |(F n x - f x) - (F n x₀ - f x₀)| ≤ δ * |x-x₀| := by
  have hu (z) (hz : z ∈ Icc a b) : Tendsto (fun k => F k z) atTop (𝓝 (f z)) :=
    convergenceBridge.mp (exercise_3_2_2_a example_1_1_4 hf ⟨z,hz⟩)
  have hl := (((hu x hx).const_sub (F n x)).sub ((hu x₀ hx₀).const_sub (F n x₀))).abs
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨η,hη,hm⟩ := exists_pos_mul_lt hε |x-x₀|
  obtain ⟨N,_,hN⟩ := ht _ hη
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop N] with k hk
  have he (z) (hz : z ∈ Icc a b) : |D n z - D k z| ≤ δ+η := by
    have h' : |D k z - g z| < η := hN k hk ⟨z,hz⟩
    rw [show D n z - D k z = (D n z - g z) - (D k z - g z) by ring]
    exact (abs_sub ..).trans (add_le_add (hb z hz) h'.le)
  exact (exercise_3_7_2_hint (hd n hn) (hd k (by omega)) hx₀ hx he).trans (by linarith)

theorem exercise_3_7_2 (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (ht : UniformOnSet (Icc a b) D g)
    (hx₀ : x₀ ∈ Icc a b) (hl : ConvergesIn RealDistance 1 (fun n => F n x₀) L) :
    ∃ f, UniformOnSet (Icc a b) F f ∧ Antiderivative (Icc a b) g f := by
  obtain ⟨f,hf⟩ := uniformCauchyReal (uniformCauchyFromDerivatives hd ht hx₀ hl)
  refine ⟨f,hf,fun x hx => ?_⟩
  have hcl := (hd 1 zero_lt_one x hx).2.1
  apply (proposition_10_1_7 hx hcl).mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨N,_,hN⟩ := ht _ he
  let n := N+1
  have hn : 0 < n := by unfold n; omega
  have hb (z) (hz : z ∈ Icc a b) : |D n z - g z| ≤ ε/3 :=
    (hN n (by unfold n; omega) ⟨z,hz⟩).le
  obtain ⟨δ,hδ,hb'⟩ := (proposition_10_1_7 hx hcl).mp (hd n hn x hx) _ he
  refine ⟨δ,hδ,fun y hy hnear => ?_⟩
  have h₁ := limitingIncrementError hd ht hf hn hb hx hy
  have h₂ := hb' y hy hnear
  have h₃ := mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg (y-x))
  rw [← abs_mul] at h₃
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₃).1],
    by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_le.mp h₃).2]⟩

abbrev DerivativeLimitByMeanValues := @exercise_3_7_2
abbrev remark_3_7_2 := @exercise_3_7_2
abbrev NoDerivativeContinuityNeeded := @remark_3_7_2

end

end Tao.Analysis2.Chapter03
