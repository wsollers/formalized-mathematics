import Tao.Analysis2.Chapter03.FunctionSeries
import Tao.Analysis1.Chapter11.Monotone

/-! §3.6. Passing uniform limits through Riemann integration (PDF 67–69).
The functions are represented on the line. All hypotheses use only their restrictions to I. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter11

variable {I : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}

abbrev UniformOnSet (I : Set ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :=
  UniformLimitIn RealDistance (fun n (x : I) => F n x) (fun x => f x)

theorem p067_l19 (h : ∀ n, 0 < n → RI I (F n) (s n)) (ht : UniformOnSet I F f) :
    Bound I f := by
  obtain ⟨N,_,hN⟩ := ht 1 zero_lt_one
  obtain ⟨M,hM⟩ := (h (N+1) (by omega)).bound
  refine ⟨M+1,fun x hx => ?_⟩
  have hb : |F (N+1) x - f x| < 1 := hN (N+1) (by omega) ⟨x,hx⟩
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hM x hx)).1,(abs_lt.mp hb).2],
    by linarith [(abs_le.mp (hM x hx)).2,(abs_lt.mp hb).1]⟩

abbrev UniformRiemannLimitBounded := @p067_l19

theorem p067_l25 (h : ∀ n, 0 < n → RI I (F n) (s n)) (ht : UniformOnSet I F f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n > N,
      s n - ε * width I ≤ lower id I f ∧ lower id I f ≤ upper id I f ∧
      upper id I f ≤ s n + ε * width I := by
  have hf := p067_l19 h ht
  obtain ⟨N,hN,hb⟩ := ht ε hε
  refine ⟨N,hN,fun n hn => ?_⟩
  have hi := h n (by omega)
  have hc := theorem_11_4_1_f hi.box (f := fun _ => ε) (c := ε) fun _ _ => rfl
  have he (x : ℝ) (hx : x ∈ I) : |F n x - f x| < ε := hb n hn ⟨x,hx⟩
  refine ⟨(hi.sub hc).le_lower hf ?_,(envelopes hi.box hi.pos hf).2.2,
    (hi.add hc).upper_le hf ?_⟩
  · intro x hx
    change F n x - ε ≤ f x
    linarith [(abs_lt.mp (he x hx)).2]
  · intro x hx
    change f x ≤ F n x + ε
    linarith [(abs_lt.mp (he x hx)).1]

abbrev EncloseDarbouxIntegrals := @p067_l25

theorem p067_l62 (h : ∀ n, 0 < n → RI I (F n) (s n)) (ht : UniformOnSet I F f)
    {ε : ℝ} (hε : 0 < ε) :
    0 ≤ upper id I f - lower id I f ∧ upper id I f - lower id I f ≤ 2 * ε * width I := by
  obtain ⟨N,_,hN⟩ := p067_l25 h ht hε
  obtain ⟨hl,hm,hu⟩ := hN (N+1) (by omega)
  exact ⟨sub_nonneg.mpr hm,by linarith⟩

abbrev DarbouxGapEstimate := @p067_l62

theorem p067_l75 (h : ∀ n, 0 < n → RI I (F n) (s n)) (ht : UniformOnSet I F f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, |s n - lower id I f| ≤ ε * width I := by
  obtain ⟨N,_,hN⟩ := p067_l25 h ht hε
  refine ⟨N+1,by omega,fun n hn => ?_⟩
  obtain ⟨hl,hm,hu⟩ := hN n (by omega)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

abbrev IntegralErrorByWidth := @p067_l75

theorem uniformIntegralLimit (h : ∀ n, 0 < n → RI I (F n) (s n)) (ht : UniformOnSet I F f) :
    ∃ A, RI I f A ∧ ConvergesIn RealDistance 1 s A := by
  have hi := h 1 zero_lt_one
  have hf := p067_l19 h ht
  refine ⟨lower id I f,⟨hi.box,hi.pos,hf,rfl,?_⟩,?_⟩
  · apply le_antisymm _ (envelopes hi.box hi.pos hf).2.2
    apply closeOrder
    intro ε hε
    obtain ⟨δ,hδ,hm⟩ := exists_pos_mul_lt hε (2 * width I)
    linarith [(p067_l62 h ht hδ).2]
  · intro ε hε
    obtain ⟨δ,hδ,hm⟩ := exists_pos_mul_lt hε (width I)
    obtain ⟨N,hN,hb⟩ := p067_l75 h ht hδ
    refine ⟨N,by omega,fun n hn => ?_⟩
    change |s n - lower id I f| ≤ ε
    linarith [hb n hn]

theorem theorem_3_6_1 {a b : ℝ} (h : ∀ n, 0 < n → RI (Icc a b) (F n) (s n))
    (ht : UniformOnSet (Icc a b) F f) :
    ∃ A, RI (Icc a b) f A ∧ ConvergesIn RealDistance 1 s A :=
  uniformIntegralLimit h ht

abbrev UniformLimitIntegral := @theorem_3_6_1
abbrev p068_l11 := @theorem_3_6_1
abbrev InterchangeUniformLimitAndIntegral := @p068_l11

theorem integralOfPartialSum (h : ∀ n, 0 < n → RI I (F n) (s n)) (N : ℕ) :
    RI I (FunctionSum F N) (Prefix (fun i => s (i+1)) N) := by
  induction N with
  | zero =>
    have hi := h 1 zero_lt_one
    rw [prefix_zero]
    exact Has.zero hi.pos hi.box (by simp [FunctionSum,p065_l12])
  | succ N ih =>
    rw [functionSumSucc,prefix_succ]
    exact ih.add (h (N+1) (by omega))

theorem corollary_3_6_2 {a b : ℝ} (h : ∀ n, 0 < n → RI (Icc a b) (F n) (s n))
    (ht : UniformSeries (fun n (x : ↥(Icc a b)) => F n x) (fun x => f x)) :
    ∃ A, RI (Icc a b) f A ∧ SumsTo (fun i => s (i+1)) A := by
  obtain ⟨A,ha,hA⟩ := theorem_3_6_1 (F := FunctionSum F)
    (s := Prefix (fun i => s (i+1))) (f := f) (fun n _ => integralOfPartialSum h n) ht
  exact ⟨A,ha,convergenceBridge.mp hA⟩

abbrev IntegrateUniformSeries := @corollary_3_6_2
abbrev exercise_3_6_1 := @corollary_3_6_2
abbrev VerifyTermwiseIntegration := @exercise_3_6_1

end

end Tao.Analysis2.Chapter03
