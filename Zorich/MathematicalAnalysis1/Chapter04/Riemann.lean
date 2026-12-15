import Zorich.MathematicalAnalysis1.Chapter04.Discontinuities

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Chapter03

-- 177:21-29 definition RiemannRule | Extend reciprocal reduced denominator by zero outside the rationals.
def example_4_1_12_rule : ℝ → ℝ :=
  Function.extend ((↑) : ℚ → ℝ) (fun q => 1/(q.den:ℝ)) (fun _ => 0)

local notation "R" => example_4_1_12_rule

-- 177:21-29 claim ReducedValues | The two branches of the extension, including the reduced fraction zero over one.
theorem p177_l21 : (∀ q : ℚ, R q = 1/(q.den:ℝ)) ∧
    (∀ x : ℝ, Irrational x → R x = 0) :=
  ⟨fun q => Rat.cast_injective.extend_apply _ _ q,fun x h => Function.extend_apply' _ _ _ h⟩

-- 177:30-33 claim BoundedDenominators | In a bounded set even unreduced representations with bounded positive denominator give finitely many values.
theorem p177_l30 {U : Set ℝ} (h : Bornology.IsBounded U) (N : ℕ) :
    {x ∈ U | ∃ m : ℤ, ∃ n : ℕ, 0 < n ∧ n < N ∧ x = (m:ℝ)/n}.Finite := by
  obtain ⟨l,u⟩ := h.bddBelow
  obtain ⟨r,v⟩ := h.bddAbove
  let S (n : ℕ) := (fun m : ℤ => (m:ℝ)/n) '' Icc ⌈l*n⌉ ⌊r*n⌋
  have k : (⋃ n ∈ Iio N, S n).Finite :=
    (finite_Iio N).biUnion fun n _ => (finite_Icc _ _).image _
  apply k.subset
  rintro x ⟨i,m,n,p,q,rfl⟩
  have t : (0:ℝ) < n := by exact_mod_cast p
  exact mem_biUnion q ⟨m,⟨Int.ceil_le.mpr ((le_div_iff₀ t).mp (u i)),
    Int.le_floor.mpr ((div_le_iff₀ t).mp (v i))⟩,rfl⟩

-- 177:34-36 claim ExcludingSmallDenominators | Shrink a deleted neighborhood past all reduced denominators up to N.
theorem p177_l34 (a : ℝ) (N : ℕ) (p : 0 < N) :
    ∀ᶠ x : ℝ in 𝓝[≠] a, (∀ q : ℚ, x = q → N < q.den) ∧ |R x| < 1/(N:ℝ) := by
  have k := p177_l30 (Metric.isBounded_ball (x := a) (r := 1)) (N+1)
  have z : (0:ℝ) < N := by exact_mod_cast p
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a zero_lt_one),
    nhdsNE_le_cofinite a k.compl_mem_cofinite] with x h t
  have d (q : ℚ) (e : x = q) : N < q.den := by
    by_contra! j
    exact t ⟨h,q.num,q.den,q.den_pos,Nat.lt_succ_of_le j,e.trans (Rat.cast_def q)⟩
  refine ⟨d,?_⟩
  by_cases i : Irrational x
  · rw [p177_l21.2 _ i,abs_zero]; exact one_div_pos.mpr z
  obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational i
  have b : (N:ℝ) < q.den := by exact_mod_cast d q rfl
  rw [p177_l21.1,abs_of_pos (one_div_pos.mpr (z.trans b))]
  exact one_div_lt_one_div_of_lt z b

-- 177:37-40 claim RiemannDeletedLimit | The deleted limit is zero at every center, rational or not.
theorem p177_l37 (a : ℝ) : Tendsto R (𝓝[≠] a) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨n,t⟩ := exists_nat_gt (1/ε)
  have z := (one_div_pos.mpr p).trans t
  have k : 1/(n:ℝ) < ε := (div_lt_iff₀ z).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ p).mp t)
  filter_upwards [p177_l34 a n (by exact_mod_cast z)] with x h
  simpa [Real.dist_eq] using h.2.trans k

-- 177:40-41 example RiemannAtIrrationals | The assigned value agrees with the limit at every irrational.
theorem example_4_1_12 (x : ℝ) (h : Irrational x) : ContinuousAt R x := by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,p177_l21.2 x h]
  exact p177_l37 x

-- 177:41-43 correction RationalFirstKind | Every rational without exception is a first-kind discontinuity.
theorem p177_l41_corrected (q : ℚ) : definition_4_1_6 R univ q := by
  have h := p177_l37 q
  refine ⟨⟨mem_univ _,fun t => ?_⟩,⟨0,h.mono_left (nhdsWithin_mono _ ?_)⟩,
    ⟨0,h.mono_left (nhdsWithin_mono _ ?_)⟩⟩
  · have e := tendsto_nhds_unique (continuousWithinAt_compl_self.mpr
      (continuousWithinAt_univ _ _ |>.mp t)).tendsto h
    rw [p177_l21.1] at e
    exact (one_div_pos.mpr (show (0:ℝ) < q.den by exact_mod_cast q.den_pos)).ne' e
  · exact fun _ i => ne_of_lt i.2
  exact fun _ i => ne_of_gt i.2

-- 177:41-43 counterexample ZeroDenominatorOne | Zero has value one rather than its deleted limit zero.
theorem p177_l41_obstruction : R 0 = 1 ∧ ¬ ContinuousAt R 0 := by
  have e := p177_l41_corrected 0
  simpa using And.intro (p177_l21.1 0) (show ¬ ContinuousAt R (0:ℚ) from
    fun h => e.1.2 h.continuousWithinAt)

-- 176:8-16 counterexample TwoBadPoints | Repair at zero cannot also repair the rational discontinuity at one.
theorem p176_l08_obstruction : Tendsto R (approach univ 0) (𝓝 0) ∧
    0 ≠ R 0 ∧ ¬ definition_4_1_5 R univ 0 := by
  refine ⟨by simpa [approach, Set.sdiff_eq] using p177_l37 0,by rw [p177_l41_obstruction.1]; norm_num,?_⟩
  intro h
  have t := (p176_l08_corrected (mem_univ _)).mp h
  have k := t.1 1 ⟨mem_univ _,one_ne_zero⟩
  have u : ContinuousWithinAt R univ 1 := by
    rw [ContinuousWithinAt,← Ne.nhdsWithin_sdiff_singleton (one_ne_zero : (1:ℝ) ≠ 0) univ]
    exact k
  exact (p177_l41_corrected 1).1.2 (by simpa using u)

abbrev RiemannRule := @example_4_1_12_rule
abbrev ReducedValues := @p177_l21
abbrev BoundedDenominators := @p177_l30
abbrev ExcludingSmallDenominators := @p177_l34
abbrev RiemannDeletedLimit := @p177_l37
abbrev RiemannAtIrrationals := @example_4_1_12
abbrev RationalFirstKind := @p177_l41_corrected
abbrev ZeroDenominatorOne := @p177_l41_obstruction
abbrev TwoBadPoints := @p176_l08_obstruction

end
end Zorich.MathematicalAnalysis1.Chapter04
