import Hunter.AnIntroductionToRealAnalysis.Chapter03.Discontinuities
import Mathlib.Topology.Instances.Irrational

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter03

open Set Filter Topology Chapter01 Chapter02
open scoped Classical Real

def dirichlet (x : ℝ) : ℝ := if Irrational x then 0 else 1

lemma rightSamples {P : ℝ → Prop} (h : ∀ a b : ℝ, a < b → ∃ x, P x ∧ a < x ∧ x < b)
    (c : ℝ) : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] c) ∧ ∀ i, P (u i) := by
  apply exists_seq_forall_of_frequently
  intro hn
  obtain ⟨b, hb, hbad⟩ := (nhdsGT_basis c).eventually_iff.mp hn
  obtain ⟨x, hp, hx⟩ := h c b hb
  exact hbad hx hp

theorem p028_l50 (c : ℝ) :
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] c) ∧ ∀ n, ¬ Irrational (u n)) ∧
    (∃ v : ℕ → ℝ, Tendsto v atTop (𝓝[>] c) ∧ ∀ n, Irrational (v n)) := by
  refine ⟨rightSamples (P := fun x => ¬ Irrational x) (fun a b hab => ?_) c,
    rightSamples (P := Irrational) (fun _ _ hab => exists_irrational_btwn hab) c⟩
  obtain ⟨q, hq⟩ := exists_rat_btwn hab
  exact ⟨q, fun h => h ⟨q, rfl⟩, hq⟩

abbrev DenseOppositeSamples := p028_l50

theorem p028_l53 (q : ℚ) :
    let u := fun n : ℕ => (q : ℝ) + √2 / ((n + 1 : ℕ) : ℝ)
    (∀ n, Irrational (u n)) ∧ Tendsto u atTop (𝓝 (q : ℝ)) := by
  refine ⟨fun n => (irrational_sqrt_two.div_natCast (Nat.succ_ne_zero n)).ratCast_add q, ?_⟩
  simpa [reciprocal, counting, div_eq_mul_inv, Function.comp_def] using
    (tendsto_const_nhds (x := (q : ℝ))).add (reciprocal_tendsto.const_mul (√2))

abbrev IrrationalOffsetsOfRationals := p028_l53

theorem example_3_13 (c : ℝ) :
    ¬ ContinuousAt dirichlet c ∧ EssentialWithin univ dirichlet c := by
  obtain ⟨⟨u, hu, hq⟩, ⟨v, hv, hi⟩⟩ := p028_l50 c
  have hn : ¬ ∃ L, Tendsto dirichlet (𝓝[>] c) (𝓝 L) := by
    rintro ⟨L, hL⟩
    have h1 : L = 1 := tendsto_nhds_unique (hL.comp hu)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => by simp [dirichlet, hq i]))
    have h0 : L = 0 := tendsto_nhds_unique (hL.comp hv)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => by simp [dirichlet, hi i]))
    exact zero_ne_one (h0.symm.trans h1)
  refine ⟨fun h => hn ⟨_, h.continuousWithinAt⟩, ?_, .inr (by simpa using hn)⟩
  rintro ⟨L, hL⟩
  rw [approach, ← compl_eq_univ_sdiff, ← nhdsLT_sup_nhdsGT, tendsto_sup] at hL
  exact hn ⟨L, hL.2⟩

abbrev DirichletNowhereContinuous := example_3_13

def thomae (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    if h : ∃ q : ℚ, (q : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

lemma thomae_rat (q : ℚ) (hq : (q : ℝ) ≠ 0) : thomae q = 1 / (q.den : ℝ) := by
  have h : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  have he : h.choose = q := Rat.cast_injective h.choose_spec
  rw [thomae, if_neg hq, dif_pos h, he]

lemma thomae_irrational {x : ℝ} (hx : Irrational x) : thomae x = 0 := by
  have hn : ¬ ∃ r : ℚ, (r : ℝ) = x := hx
  simp [thomae, hn]

lemma avoidGrid (c : ℝ) (d : ℕ) :
    ∀ᶠ x in 𝓝[≠] c, ∀ m : ℤ, (m : ℝ) / d ≠ x := by
  let S := {m : ℤ | (m : ℝ) / d ≠ c}
  let g := fun m : ℤ => (d : ℝ)⁻¹ * (m : ℝ)
  have hg : IsClosedMap g :=
    (isClosedMap_smul₀ (d⁻¹ : ℝ)).comp Int.isClosedEmbedding_coe_real.isClosedMap
  have hc : c ∉ g '' S := by
    rintro ⟨m, hm, he⟩
    exact hm (by simpa [g, div_eq_inv_mul] using he)
  have hout : (g '' S)ᶜ ∈ 𝓝 c := (hg S (isClosed_discrete _)).isOpen_compl.mem_nhds hc
  filter_upwards [mem_nhdsWithin_of_mem_nhds hout, self_mem_nhdsWithin] with x hx hn
  intro m he
  exact hx ⟨m, fun h => hn (he.symm.trans h), by simpa [g, div_eq_inv_mul] using he⟩

theorem p028_l69 (c : ℝ) : Tendsto thomae (𝓝[≠] c) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have ha : ∀ᶠ x in 𝓝[≠] c, ∀ d ≤ N, ∀ m : ℤ, (m : ℝ) / d ≠ x :=
    (finite_le_nat N).eventually_all.2 fun d _ => avoidGrid c d
  filter_upwards [ha] with x hx
  by_cases hi : Irrational x
  · simpa [thomae_irrational hi] using he
  have hq : ∃ q : ℚ, (q : ℝ) = x := not_not.mp hi
  obtain ⟨q, rfl⟩ := hq
  by_cases hz : (q : ℝ) = 0
  · simpa [hz, thomae] using he
  have hlarge : N < q.den :=
    lt_of_not_ge fun h => hx q.den h q.num (Rat.cast_def q).symm
  have hpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [thomae_rat q hz, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < 1 / (q.den : ℝ))]
  exact (one_div_lt hpos he).mpr (hN.trans (Nat.cast_lt.mpr hlarge))

abbrev ReducedDenominatorLimit := p028_l69

theorem example_3_14 :
    thomae 0 = 0 ∧ (∀ x, Irrational x → thomae x = 0) ∧
    (∀ q : ℚ, (q : ℝ) ≠ 0 → thomae q = 1 / (q.den : ℝ)) ∧
    ∀ x, ContinuousAt thomae x ↔ x = 0 ∨ Irrational x := by
  have h0 : thomae 0 = 0 := by simp [thomae]
  refine ⟨h0, fun _ => thomae_irrational, thomae_rat, fun x => ?_⟩
  rw [puncturedAt]
  constructor
  · intro h
    have he := tendsto_nhds_unique h (p028_l69 x)
    by_cases hz : x = 0
    · exact .inl hz
    right
    rintro ⟨q, rfl⟩
    rw [thomae_rat q hz] at he
    have hq : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    exact (by positivity : 0 < 1 / (q.den : ℝ)).ne he.symm
  · rintro (rfl | hi)
    · rw [h0]; exact p028_l69 0
    · rw [thomae_irrational hi]; exact p028_l69 x

abbrev ThomaeContinuityLocus := example_3_14

end Hunter.AnIntroductionToRealAnalysis.Chapter03
