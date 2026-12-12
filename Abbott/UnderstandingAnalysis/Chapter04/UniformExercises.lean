import Abbott.UnderstandingAnalysis.Chapter04.Uniform
import Abbott.UnderstandingAnalysis.Chapter04.Dirichlet

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Real
open scoped NNReal
variable {f g : ℝ → ℝ} {A : Set ℝ}

theorem exercise_4_4_6_a : ContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) ∧
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo 0 1) ∧ CauchySeq u ∧ ¬ CauchySeq (fun n => 1/u n) := by
  let u := phase 2 1
  refine ⟨continuousOn_const.div continuousOn_id fun _ hx => hx.1.ne',u,fun n => ?_,
    ((phaseLimit 2 one_pos).mono_right nhdsWithin_le_nhds).cauchySeq,?_⟩
  · exact ⟨by unfold u phase; positivity,inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  · intro h
    obtain ⟨b,hb⟩ := h.isBounded_range.bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt b
    have ht := hb (mem_range_self (f := fun n => 1/u n) n)
    simp [u,phase] at ht
    linarith
abbrev CauchyCounterexample := @exercise_4_4_6_a

theorem exercise_4_4_6_b (h : UniformContinuousOn f (Ioo 0 1)) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Ioo 0 1)
    (hc : CauchySeq u) : CauchySeq (f ∘ u) := exercise_4_4_13_a h hu hc
abbrev CauchyUniformInterval := @exercise_4_4_6_b

theorem exercise_4_4_6_c (h : ContinuousOn f (Ici 0)) {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Ici 0)
    (hc : CauchySeq u) : CauchySeq (f ∘ u) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have he : ∀ᶠ n in atTop, u n ∈ Ici (0:ℝ) := Eventually.of_forall hu
  exact ((h x (isClosed_Ici.mem_of_tendsto hx he)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx,he⟩)).cauchySeq
abbrev CauchyClosedRay := @exercise_4_4_6_c

theorem exercise_4_4_2_a : ¬ UniformContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) := by
  obtain ⟨u,hu,hc,hn⟩ := exercise_4_4_6_a.2
  exact fun h => hn (exercise_4_4_6_b h hu hc)
abbrev ReciprocalNotUniform := @exercise_4_4_2_a

theorem exercise_4_4_7 : UniformContinuousOn Real.sqrt (Ici 0) := by
  refine definition_4_4_4.mpr fun ε he => ⟨ε^2,by positivity,fun x hx y hy h => ?_⟩
  have a := Real.sq_sqrt hx
  have b := Real.sq_sqrt hy
  rw [abs_lt] at *
  have aux : ∀ u v : ℝ, 0 ≤ v → u^2-v^2 < ε^2 → u-v < ε := by
    intro u v hv h
    by_contra! k
    nlinarith [mul_nonneg hv (show 0 ≤ u-v by linarith)]
  constructor
  · linarith [aux (√y) (√x) (Real.sqrt_nonneg _) (by linarith)]
  · exact aux _ _ (Real.sqrt_nonneg _) (by linarith)
abbrev UniformRoot := @exercise_4_4_7

theorem exercise_4_4_3 : UniformContinuousOn (fun x : ℝ => 1/x^2) (Ici 1) ∧
    ¬ UniformContinuousOn (fun x : ℝ => 1/x^2) (Ioc 0 1) := by
  constructor
  · have h : UniformContinuousOn (fun x : ℝ => 1/x) (Ici 1) := by
      refine definition_4_4_4.mpr fun ε he => ⟨ε,he,fun x hx y hy hxy => ?_⟩
      change 1 ≤ x at hx
      change 1 ≤ y at hy
      have a : 0 < x := by linarith
      have b : 0 < y := by linarith
      rw [div_sub_div _ _ a.ne' b.ne',one_mul,mul_one,abs_div,abs_sub_comm,abs_of_pos (mul_pos a b)]
      exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)).trans_lt hxy
    have m : MapsTo (fun x : ℝ => 1/x) (Ici 1) (Icc 0 1) := by
      intro x hx
      have a : 1 ≤ x := hx
      exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le one_pos a |>.trans (by norm_num)⟩
    simpa [Function.comp_def,div_pow] using (theorem_P144L018 (isBounded_Icc 0 1)).comp h m
  · intro h
    apply exercise_4_4_2_a
    have m : MapsTo (fun x : ℝ => 1/x^2) (Ioo 0 1) (Ici 0) := fun x _ => show 0 ≤ 1/x^2 from one_div_nonneg.mpr (sq_nonneg x)
    refine (exercise_4_4_7.comp (h.mono Ioo_subset_Ioc_self) m).congr fun x hx => ?_
    simp [Real.sqrt_inv,Real.sqrt_sq hx.1.le]
abbrev InverseSquareDomains := @exercise_4_4_3

theorem exercise_4_4_4_c : (∀ K : Set ℝ, IsCompact (dirichlet '' K)) ∧ ¬ Continuous dirichlet := by
  refine ⟨fun K => (((finite_singleton (1:ℝ)).insert 0).subset ?_).isCompact,
    fun h => theorem_P124L025 0 h.continuousAt⟩
  rintro _ ⟨x,_,rfl⟩
  unfold dirichlet mix; split <;> simp
abbrev CompactImagesInsufficient := @exercise_4_4_4_c

theorem exercise_4_4_5 {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (l : UniformContinuousOn f (Ioc a b)) (r : UniformContinuousOn f (Ico b c)) :
    UniformContinuousOn f (Ioo a c) := by
  refine definition_4_4_4.mpr fun ε he => ?_
  obtain ⟨d,hd,u⟩ := definition_4_4_4.mp l (ε/2) (by positivity)
  obtain ⟨e,hε,v⟩ := definition_4_4_4.mp r (ε/2) (by positivity)
  have aux : ∀ x ∈ Ioo a c, ∀ y ∈ Ioo a c, x ≤ y → |x-y| < min d e → |f x-f y| < ε := by
    intro x hx y hy hxy h
    obtain ⟨p,q⟩ := lt_min_iff.mp h
    by_cases hb : y ≤ b
    · linarith [u x ⟨hx.1,hxy.trans hb⟩ y ⟨hy.1,hb⟩ p]
    by_cases hb' : b ≤ x
    · linarith [v x ⟨hb',hx.2⟩ y ⟨hb'.trans hxy,hy.2⟩ q]
    rw [abs_lt] at p q
    linarith [abs_sub_le (f x) (f b) (f y),
      u x ⟨hx.1,le_of_not_ge hb'⟩ b ⟨hab,le_rfl⟩ (by rw [abs_lt]; constructor <;> linarith),
      v b ⟨le_rfl,hbc⟩ y ⟨le_of_not_ge hb,hy.2⟩ (by rw [abs_lt]; constructor <;> linarith)]
  refine ⟨_,lt_min hd hε,fun x hx y hy h => ?_⟩
  rcases le_total x y with hxy|hxy
  · exact aux x hx y hy hxy h
  · rw [abs_sub_comm] at h ⊢; exact aux y hy x hx hxy h
abbrev PastingIntervals := @exercise_4_4_5

theorem exercise_4_4_9_a {K : ℝ≥0} (h : LipschitzOnWith K f A) : UniformContinuousOn f A := h.uniformContinuousOn
abbrev LipschitzUniform := @exercise_4_4_9_a

theorem exercise_4_4_9_b : ¬ ∃ K, LipschitzOnWith K Real.sqrt (Ici 0) := by
  rintro ⟨K,h⟩
  let x : ℝ := 1/(K+1 : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have ht := h.dist_le_mul (x^2) (sq_nonneg x) 0 (show (0:ℝ) ≤ 0 from le_rfl)
  rw [Real.sqrt_sq hx.le,Real.sqrt_zero,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
    abs_of_pos hx,abs_of_nonneg (sq_nonneg x)] at ht
  have e : ((K:ℝ)+1)*x = 1 := by unfold x; field_simp
  nlinarith [congrArg (fun z => z*x) e]
abbrev RootNotLipschitz := @exercise_4_4_9_b

theorem exercise_4_4_10_a (h : UniformContinuousOn f A) (k : UniformContinuousOn g A) :
    UniformContinuousOn (f+g) A := by
  rw [uniformContinuousOn_iff_restrict] at *
  exact h.add k
abbrev UniformSum := @exercise_4_4_10_a

theorem exercise_4_4_10_b : UniformContinuous (id : ℝ → ℝ) ∧ ¬ UniformContinuous (fun x : ℝ => x*x) :=
  ⟨uniformContinuous_id,by simpa [pow_two] using theorem_P144L005⟩
abbrev UniformProductFailure := @exercise_4_4_10_b

theorem exercise_4_4_10_c : UniformContinuousOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 1) ∧ UniformContinuousOn id (Ioo (0:ℝ) 1) ∧
    ¬ UniformContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) :=
  ⟨uniformContinuous_const.uniformContinuousOn,uniformContinuous_id.uniformContinuousOn,exercise_4_4_2_a⟩
abbrev UniformQuotientFailure := @exercise_4_4_10_c

theorem exercise_4_4_10_d (h : UniformContinuousOn f A) (k : UniformContinuousOn g A) (m : MapsTo g A A) :
    UniformContinuousOn (f ∘ g) A := h.comp k m
abbrev UniformComposition := @exercise_4_4_10_d

theorem exercise_4_4_11 : Continuous f ↔ ∀ s, IsOpen s → IsOpen (f ⁻¹' s) := continuous_def
abbrev OpenPreimages := @exercise_4_4_11

theorem exercise_4_4_12_a : ¬ ((fun _ : ℝ => (0:ℝ)) ⁻¹' {0}).Finite := by simpa using (Set.infinite_univ (α := ℝ))
abbrev InfiniteFiber := @exercise_4_4_12_a

theorem exercise_4_4_12_b : ¬ IsCompact ((fun _ : ℝ => (0:ℝ)) ⁻¹' {0}) := by
  intro h; obtain ⟨b,hb⟩ := h.bddAbove
  exact (lt_add_one b).not_ge (hb (show b+1 ∈ _ from rfl))
abbrev NoncompactFiber := @exercise_4_4_12_b

theorem exercise_4_4_12_c : ¬ Bornology.IsBounded ((fun _ : ℝ => (0:ℝ)) ⁻¹' {0}) := by
  intro h; obtain ⟨b,hb⟩ := h.bddAbove
  exact (lt_add_one b).not_ge (hb (show b+1 ∈ _ from rfl))
abbrev UnboundedFiber := @exercise_4_4_12_c

theorem exercise_4_4_12_d (h : Continuous f) (s : Set ℝ) (hs : IsClosed s) : IsClosed (f ⁻¹' s) := hs.preimage h
abbrev ClosedPreimages := @exercise_4_4_12_d

end Abbott.UnderstandingAnalysis.Chapter04
