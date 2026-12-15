import Zorich.MathematicalAnalysis1.Chapter04.Examples
import Mathlib.NumberTheory.Real.Irrational

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Chapter03 Real
variable {E : Set ℝ} {a : ℝ} {f : ℝ → ℝ}

-- 176:4-4 figure SineReciprocalGraph | Odd graph, bounded by one, with the indicated intercepts and extrema.
theorem figure_4_1 :
    (∀ x, wave (-x) = -wave x ∧ |wave x| ≤ 1) ∧
    wave (1/π) = 0 ∧ wave (2/π) = 1 ∧
    ∀ c : ℝ, -π ≤ c → Tendsto (probe c) atTop (𝓝[≠] 0) ∧
      ∀ n, wave (probe c n) = sin c := by
  refine ⟨fun x => ⟨by simp [wave],abs_sin_le_one _⟩,by simp [wave,one_div],?_,
    fun c h => ⟨probeLimit c,waveValue h⟩⟩
  rw [wave,one_div,inv_div,sin_pi_div_two]

-- 176:5-7 definition GlobalRepair | The literal definition asks for one continuous function on all of E.
def definition_4_1_5 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  definition_4_1_4 f E a ∧ ∃ g, ContinuousOn g E ∧ EqOn f g (E \ {a})

-- 176:38-40 claim DiscontinuityAccumulates | A discontinuity cannot be isolated.
theorem p176_l38 (h : definition_4_1_4 f E a) : accum E a :=
  Classical.byContradiction fun k => h.2 (p171_l58 h.1 k).2

-- 176:8-16 claim LocalRepair | The deleted-limit test is exact for repairing continuity at the single point.
theorem p176_l08_local (ha : a ∈ E) : (definition_4_1_4 f E a ∧
    ∃ A, ContinuousWithinAt (Function.update f a A) E a) ↔
    accum E a ∧ ∃ A, Tendsto f (approach E a) (𝓝 A) ∧ A ≠ f a := by
  simp only [continuousWithinAt_update_same]
  constructor
  · rintro ⟨h,A,t⟩
    have k := p176_l38 h
    exact ⟨k,A,t,fun e => h.2 ((p171_l63 ha k).mpr (e ▸ t))⟩
  rintro ⟨k,A,t,n⟩
  haveI : (approach E a).NeBot := k
  exact ⟨⟨ha,fun h => n (tendsto_nhds_unique t ((p171_l63 ha k).mp h))⟩,A,t⟩

-- 176:8-16 correction GlobalRepairCriterion | The unchanged restriction must also be continuous.
theorem p176_l08_corrected (ha : a ∈ E) : definition_4_1_5 f E a ↔
    ContinuousOn f (E \ {a}) ∧ accum E a ∧
      ∃ A, Tendsto f (approach E a) (𝓝 A) ∧ A ≠ f a := by
  rw [← p176_l08_local ha]
  constructor
  · rintro ⟨h,g,hg,e⟩
    refine ⟨(hg.mono sdiff_subset).congr e,h,g a,continuousWithinAt_update_same.mpr ?_⟩
    exact ((hg a ha).mono sdiff_subset).tendsto.congr'
      (Filter.mem_of_superset self_mem_nhdsWithin fun _ hx => (e hx).symm)
  rintro ⟨k,h,A,t⟩
  exact ⟨h,_,continuousOn_update_iff.mpr ⟨k,fun _ => continuousWithinAt_update_same.mp t⟩,
    fun x hx => (Function.update_of_ne hx.2 _ _).symm⟩

-- 176:17-29 example UnrepairableWave | The total reciprocal sine gives zero at zero but has no deleted limit.
theorem example_4_1_10 : wave 0 = 0 ∧ (∀ x : ℝ, x ≠ 0 → wave x = sin (1/x)) ∧
    ¬ ContinuousAt wave 0 ∧ ¬ ∃ A, Tendsto wave (𝓝[≠] 0) (𝓝 A) :=
  ⟨by simp [wave],fun _ _ => rfl,fun h => example_3_2_5 ⟨_,h.continuousWithinAt⟩,example_3_2_5⟩

abbrev left (E : Set ℝ) (a : ℝ) := 𝓝[E ∩ Iio a] a
abbrev right (E : Set ℝ) (a : ℝ) := 𝓝[E ∩ Ioi a] a
abbrev hasSide (f : ℝ → ℝ) (F : Filter ℝ) := ∃ b, Tendsto f F (𝓝 b)

-- 176:31-40 definition FirstKind | Both available sides have finite limits, with failure of continuity.
def definition_4_1_6 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  definition_4_1_4 f E a ∧ hasSide f (left E a) ∧ hasSide f (right E a)

-- 176:33-40 claim AvailableSides | Failure of continuity means disagreement on an accumulating side.
theorem p176_l33 (ha : a ∈ E) : definition_4_1_6 f E a ↔
    ∃ u v, Tendsto f (left E a) (𝓝 u) ∧ Tendsto f (right E a) (𝓝 v) ∧
      (((left E a).NeBot ∧ u ≠ f a) ∨ ((right E a).NeBot ∧ v ≠ f a)) := by
  have split : ContinuousWithinAt f E a ↔
      Tendsto f (left E a) (𝓝 (f a)) ∧ Tendsto f (right E a) (𝓝 (f a)) := by
    rw [← continuousWithinAt_sdiff_self,
      show E \ {a} = E ∩ Iio a ∪ E ∩ Ioi a by
        ext x; simp only [Set.mem_sdiff,mem_singleton_iff,mem_union,mem_inter_iff,mem_Iio,mem_Ioi]
        grind [ne_iff_lt_or_gt], continuousWithinAt_union]
    rfl
  constructor
  · rintro ⟨h,⟨u,p⟩,⟨v,q⟩⟩
    refine ⟨u,v,p,q,?_⟩
    by_contra n
    apply h.2
    apply split.mpr
    constructor
    · by_cases k : (left E a).NeBot
      · have e : u = f a := Classical.byContradiction fun j => n (.inl ⟨k,j⟩)
        rwa [← e]
      rw [not_neBot.mp k]; simp
    by_cases k : (right E a).NeBot
    · have e : v = f a := Classical.byContradiction fun j => n (.inr ⟨k,j⟩)
      rwa [← e]
    rw [not_neBot.mp k]; simp
  rintro ⟨u,v,p,q,n⟩
  refine ⟨⟨ha,fun h => ?_⟩,⟨u,p⟩,⟨v,q⟩⟩
  rcases n with ⟨i,j⟩|⟨i,j⟩
  · exact j (tendsto_nhds_unique p (split.mp h).1)
  exact j (tendsto_nhds_unique q (split.mp h).2)

-- 176:38-40 remark AbsentSide | A missing side imposes no limit constraint.
theorem p176_l39 {F : Filter ℝ} (h : ¬ F.NeBot) (f : ℝ → ℝ) (b : ℝ) :
    Tendsto f F (𝓝 b) := by rw [not_neBot.mp h]; simp

-- 177:4-6 definition SecondKind | At least one available side has no finite limit.
def definition_4_1_7 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  definition_4_1_4 f E a ∧ (¬ hasSide f (left E a) ∨ ¬ hasSide f (right E a))

-- 177:7-8 claim KindDichotomy | On the discontinuity set the two kinds are complementary.
theorem p177_l07 (h : definition_4_1_4 f E a) :
    definition_4_1_7 f E a ↔ ¬ definition_4_1_6 f E a := by
  unfold definition_4_1_7 definition_4_1_6
  tauto

open scoped Classical

-- 177:10-17 definition DirichletRule | Characteristic function of the rational image.
def example_4_1_11_rule (x : ℝ) : ℝ := if Irrational x then 0 else 1

-- 177:18-20 claim TwoDenseValues | Every nonempty open interval realizes both values.
theorem p177_l18 {l r : ℝ} (h : l < r) :
    (0:ℝ) ∈ example_4_1_11_rule '' Ioo l r ∧ (1:ℝ) ∈ example_4_1_11_rule '' Ioo l r := by
  obtain ⟨x,k,s⟩ := exists_irrational_btwn h
  obtain ⟨q,u,v⟩ := exists_rat_btwn h
  have n : ¬ Irrational (q:ℝ) := fun j => j ⟨q,rfl⟩
  exact ⟨⟨x,s,if_pos k⟩,⟨q,⟨u,v⟩,if_neg n⟩⟩

-- 177:10-20 example DirichletDiscontinuities | Even the right limit fails at every real point.
theorem example_4_1_11 (a : ℝ) : definition_4_1_7 example_4_1_11_rule univ a := by
  have n : ¬ hasSide example_4_1_11_rule (right univ a) := by
    rintro ⟨b,t⟩
    simp only [right,univ_inter] at t
    obtain ⟨r,h,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (Metric.tendsto_nhds.mp t (1/2) (by norm_num))
    obtain ⟨⟨x,u,i⟩,⟨y,v,j⟩⟩ := p177_l18 h
    have p : dist (example_4_1_11_rule x) b < 1/2 := k u
    have q : dist (example_4_1_11_rule y) b < 1/2 := k v
    rw [i,Real.dist_eq,abs_lt] at p
    rw [j,Real.dist_eq,abs_lt] at q
    linarith
  exact ⟨⟨mem_univ _,fun h => n ⟨_,h.mono inter_subset_left⟩⟩,.inr n⟩

abbrev SineReciprocalGraph := @figure_4_1
abbrev GlobalRepair := @definition_4_1_5
abbrev DiscontinuityAccumulates := @p176_l38
abbrev LocalRepair := @p176_l08_local
abbrev GlobalRepairCriterion := @p176_l08_corrected
abbrev UnrepairableWave := @example_4_1_10
abbrev FirstKind := @definition_4_1_6
abbrev AvailableSides := @p176_l33
abbrev AbsentSide := @p176_l39
abbrev SecondKind := @definition_4_1_7
abbrev KindDichotomy := @p177_l07
abbrev DirichletRule := @example_4_1_11_rule
abbrev TwoDenseValues := @p177_l18
abbrev DirichletDiscontinuities := @example_4_1_11

end
end Zorich.MathematicalAnalysis1.Chapter04
