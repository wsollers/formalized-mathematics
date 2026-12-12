import Abbott.UnderstandingAnalysis.Chapter04.Limits

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Chapter03
open scoped Classical
noncomputable def mix (f g : ℝ → ℝ) (x : ℝ) := if x ∈ RationalPoints then f x else g x
noncomputable def dirichlet := mix (fun _ => 1) (fun _ => 0)

theorem mixLimits {f g : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c) (hg : ContinuousAt g c) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝[≠] c) ∧ Tendsto v atTop (𝓝[≠] c) ∧
      Tendsto (mix f g ∘ u) atTop (𝓝 (f c)) ∧ Tendsto (mix f g ∘ v) atTop (𝓝 (g c)) := by
  obtain ⟨u,hu,a⟩ := Chapter03.theorem_3_2_10 c
  obtain ⟨v,hv,b⟩ := Chapter03.theorem_P103L034 c
  refine ⟨u,v,tendsto_nhdsWithin_iff.mpr ⟨a,Eventually.of_forall fun n => (hu n).2⟩,
    tendsto_nhdsWithin_iff.mpr ⟨b,Eventually.of_forall fun n => (hv n).2⟩,
    (hf.tendsto.comp a).congr fun n => ?_,(hg.tendsto.comp b).congr fun n => ?_⟩
  · exact (if_pos (hu n).1).symm
  · exact (if_neg (show v n ∉ RationalPoints from (hv n).1)).symm

theorem mixContinuous {f g : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c) (hg : ContinuousAt g c) :
    ContinuousAt (mix f g) c ↔ f c = g c := by
  constructor
  · intro h
    obtain ⟨u,v,a,b,d,e⟩ := mixLimits hf hg
    exact (tendsto_nhds_unique d (h.tendsto.comp (a.mono_right nhdsWithin_le_nhds))).trans
      (tendsto_nhds_unique (h.tendsto.comp (b.mono_right nhdsWithin_le_nhds)) e)
  · intro he
    have h : mix f g c = f c := by unfold mix; split <;> simp [he]
    rw [ContinuousAt,h,Metric.tendsto_nhds]
    intro ε hε
    have b := Metric.tendsto_nhds.mp hg.tendsto ε hε
    rw [← he] at b
    filter_upwards [Metric.tendsto_nhds.mp hf.tendsto ε hε,b] with x hx hy
    unfold mix; split <;> assumption

theorem theorem_P123L021 (c : ℝ) : ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝[≠] c) ∧ Tendsto v atTop (𝓝[≠] c) ∧
    Tendsto (dirichlet ∘ u) atTop (𝓝 1) ∧ Tendsto (dirichlet ∘ v) atTop (𝓝 0) :=
  mixLimits continuousAt_const continuousAt_const
abbrev DirichletSequences := @theorem_P123L021

theorem theorem_P124L009 (c : ℝ) : ¬ ∃ L, Tendsto dirichlet (𝓝[≠] c) (𝓝 L) := by
  obtain ⟨u,v,a,b,d,e⟩ := theorem_P123L021 c
  exact corollary_4_2_5 a b d e one_ne_zero
abbrev DirichletHasNoLimit := @theorem_P124L009

theorem theorem_P124L025 (c : ℝ) : ¬ ContinuousAt dirichlet c := fun h =>
  theorem_P124L009 c ⟨_,h.tendsto.mono_left nhdsWithin_le_nhds⟩
abbrev DirichletNowhereContinuous := @theorem_P124L025

theorem theorem_P124L040 (c : ℝ) : ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝[≠] c) ∧ Tendsto v atTop (𝓝[≠] c) ∧
    Tendsto (mix id (fun _ => 0) ∘ u) atTop (𝓝 c) ∧
    Tendsto (mix id (fun _ => 0) ∘ v) atTop (𝓝 0) :=
  mixLimits continuousAt_id continuousAt_const
abbrev ModifiedSequences := @theorem_P124L040

theorem theorem_P125L022 (c : ℝ) : ContinuousAt (mix id (fun _ => 0)) c ↔ c = 0 :=
  mixContinuous continuousAt_id continuousAt_const
abbrev ModifiedAtZero := @theorem_P125L022

noncomputable def thomae (x : ℝ) : ℝ :=
  if h : x ∈ RationalPoints then 1 / (h.choose.den : ℝ) else 0

theorem theorem_P125L048 (q : ℚ) : thomae q = 1/(q.den : ℝ) := by
  have h : (q : ℝ) ∈ RationalPoints := ⟨q,rfl⟩
  rw [thomae,dif_pos h, show h.choose = q from Rat.cast_injective h.choose_spec]
abbrev ReducedDenominator := @theorem_P125L048

theorem largeDenominators (c : ℝ) (N : ℕ) :
    ∀ᶠ x in 𝓝[≠] c, ∀ q : ℚ, (q : ℝ) = x → N < q.den := by
  have aux : ∀ᶠ x in 𝓝[≠] c, ∀ n ∈ Iic N, ∀ z : ℤ, (z : ℝ) = x*n → (z : ℝ) = c*n := by
    refine (eventually_all_finite (finite_Iic N)).mpr fun n _ => ?_
    let S := {z : ℤ | (z : ℝ) ≠ c*n}
    have h := Int.isClosedEmbedding_coe_real.isClosedMap S (isClosed_discrete _)
    have hn : c*n ∉ ((↑) : ℤ → ℝ) '' S := by rintro ⟨z,hz,e⟩; exact hz e
    have t : Tendsto (fun x : ℝ => x*n) (𝓝[≠] c) (𝓝 (c*n)) :=
      (continuousAt_id.mul continuousAt_const).continuousWithinAt
    filter_upwards [t.eventually (h.isOpen_compl.mem_nhds hn)] with x hx z hz
    by_contra ne
    exact hx ⟨z,ne,hz⟩
  filter_upwards [aux,self_mem_nhdsWithin] with x hx ne q eq
  by_contra! h
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hz : (q.num : ℝ) = x*q.den := by rw [← eq]; exact (div_eq_iff hn).mp (Rat.cast_def q).symm
  exact ne (mul_right_cancel₀ hn (hz.symm.trans (hx _ h _ hz)))

theorem exercise_4_2_3_c (c : ℝ) : Tendsto thomae (𝓝[≠] c) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [largeDenominators c N] with x hx
  rw [Real.dist_eq,sub_zero,thomae]
  split
  · rename_i h
    have hn : 1/ε < (h.choose.den : ℝ) := hN.trans (by exact_mod_cast hx _ h.choose_spec)
    have hp : (0:ℝ) < h.choose.den := by exact_mod_cast h.choose.den_pos
    rw [abs_of_pos (by positivity),div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ he).mp hn
  · simpa
abbrev ThomaeLimitEverywhere := @exercise_4_2_3_c

theorem theorem_P126L036 (c : ℝ) : ContinuousAt thomae c ↔ Irrational c := by
  rw [continuousAt_iff_punctured_nhds]
  constructor
  · intro h
    have e := tendsto_nhds_unique h (exercise_4_2_3_c c)
    rintro ⟨q,rfl⟩
    rw [theorem_P125L048] at e
    exact (one_div_ne_zero (by exact_mod_cast q.den_ne_zero)) e
  · intro h
    rw [show thomae c = 0 from dif_neg (show c ∉ RationalPoints from h)]
    exact exercise_4_2_3_c c
abbrev ThomaeContinuity := @theorem_P126L036

theorem theorem_P125L054 (q : ℚ) : 0 < thomae q ∧ ¬ ContinuousAt thomae q := by
  rw [theorem_P125L048,theorem_P126L036]
  exact ⟨one_div_pos.mpr (by exact_mod_cast q.den_pos),fun h => h ⟨q,rfl⟩⟩
abbrev ThomaeRationalDiscontinuity := @theorem_P125L054

theorem theorem_P126L019 : ([1,14/10,141/100,1414/1000,14142/10000,141421/100000] : List ℚ).map Rat.den =
    [1,5,100,500,5000,100000] := by decide +kernel
abbrev DecimalDenominators := @theorem_P126L019

noncomputable def approach (a : ℝ) (n : ℕ) := 1 + a*(1/((n:ℝ)+1))
theorem approachLimit {a : ℝ} (ha : a ≠ 0) : Tendsto (approach a) atTop (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
  · unfold approach
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := a)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  · change approach a n ≠ 1
    simp [approach,ha,show (n:ℝ)+1 ≠ 0 by positivity]

theorem exercise_4_2_3_a : Tendsto (approach 1) atTop (𝓝[≠] 1) ∧ Tendsto (approach (-1)) atTop (𝓝[≠] 1) ∧
    Tendsto (approach 2) atTop (𝓝[≠] 1) ∧ Function.Injective approach := by
  refine ⟨approachLimit one_ne_zero,approachLimit (by norm_num),approachLimit (by norm_num),?_⟩
  intro a b h
  simpa [approach] using congrFun h 0
abbrev ThreeApproaches := @exercise_4_2_3_a

theorem exercise_4_2_3_b : ∀ a ∈ ({1,-1,2} : Set ℝ), Tendsto (thomae ∘ approach a) atTop (𝓝 0) := by
  intro a ha
  exact (exercise_4_2_3_c 1).comp (approachLimit (by simp at ha; rcases ha with rfl|rfl|rfl <;> norm_num))
abbrev ThreeZeroLimits := @exercise_4_2_3_b

end Abbott.UnderstandingAnalysis.Chapter04
