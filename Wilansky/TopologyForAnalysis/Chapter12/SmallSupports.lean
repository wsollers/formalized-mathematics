import Wilansky.TopologyForAnalysis.Chapter12.VectorChains
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology MeasureTheory Chapter11
open scoped Pointwise Uniformity

namespace SmallSupports

def boundedMaps : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ M : ℝ, ∀ x, |f x| ≤ M}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro f g ⟨M,first⟩ ⟨N,second⟩
    exact ⟨M+N,fun x => (abs_add_le _ _).trans (add_le_add (first x) (second x))⟩
  smul_mem' := by
    rintro c f ⟨M,bound⟩
    refine ⟨|c| * M,fun x => ?_⟩
    change |c * f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound x) (abs_nonneg _)

-- Only outer-volume bounds are used; no measurability or separation is required.
def large (r : ℝ) (f : boundedMaps) := {x : ℝ | r < |f.val x|}
def small (r : ℝ) := {f : boundedMaps | volume (large r f) ≤ ENNReal.ofReal r}
def windows := {U : Set boundedMaps | ∃ r > 0, U = small r}

private theorem monotone : Monotone small := by
  intro r s ordered f near
  have subset : large s f ⊆ large r f := fun _ above => ordered.trans_lt above
  change volume (large r f) ≤ ENNReal.ofReal r at near
  exact (measure_mono subset).trans (near.trans (ENNReal.ofReal_le_ofReal ordered))

private theorem centered {r : ℝ} (positive : 0 < r) : (0 : boundedMaps) ∈ small r := by
  have empty : large r 0 = ∅ := eq_empty_of_forall_notMem fun x hit =>
    (not_lt_of_ge positive.le) (by simpa using (show r < |(0:ℝ)| from hit))
  change volume (large r 0) ≤ _
  simp [empty]

private theorem base : Chapter03.IsFilterBase windows := by
  refine ⟨⟨_,1,zero_lt_one,rfl⟩,?_,?_⟩
  · rintro _ ⟨r,positive,rfl⟩
    exact ⟨0,centered positive⟩
  rintro _ ⟨r,positive,rfl⟩ _ ⟨s,other,rfl⟩
  exact ⟨_,⟨min r s,lt_min positive other,rfl⟩,subset_inter
    (monotone (min_le_left ..)) (monotone (min_le_right ..))⟩

private theorem shrink : ∀ U ∈ windows, ∃ V ∈ windows, V + V ⊆ U := by
  rintro _ ⟨r,positive,rfl⟩
  refine ⟨_,⟨r/2,half_pos positive,rfl⟩,?_⟩
  rintro _ ⟨f,first,g,second,rfl⟩
  change volume (large (r/2) f) ≤ ENNReal.ofReal (r/2) at first
  change volume (large (r/2) g) ≤ ENNReal.ofReal (r/2) at second
  change volume (large r (f+g)) ≤ ENNReal.ofReal r
  have subset : large r (f+g) ⊆ large (r/2) f ∪ large (r/2) g := by
    intro x above
    change r < |f.val x + g.val x| at above
    change r/2 < |f.val x| ∨ r/2 < |g.val x|
    by_contra! both
    linarith [abs_add_le (f.val x) (g.val x)]
  refine (measure_mono subset).trans ((measure_union_le _ _).trans
    ((add_le_add first second).trans ?_))
  rw [← ENNReal.ofReal_add (half_pos positive).le (half_pos positive).le,add_halves]

private theorem balanced : ∀ U ∈ windows, Balanced ℝ U := by
  rintro _ ⟨r,positive,rfl⟩ c bound _ ⟨f,near,rfl⟩
  change volume (large r f) ≤ ENNReal.ofReal r at near
  change volume (large r (c • f)) ≤ ENNReal.ofReal r
  refine le_trans (measure_mono ?_) near
  intro x hit
  change r < |c * f.val x| at hit
  rw [abs_mul] at hit
  exact hit.trans_le (mul_le_of_le_one_left (abs_nonneg _) (by simpa [Real.norm_eq_abs] using bound))

private theorem small_of_bound {f : boundedMaps} {r : ℝ}
    (bound : ∀ x, |f.val x| ≤ r) : f ∈ small r := by
  have empty : large r f = ∅ := eq_empty_of_forall_notMem fun x => (bound x).not_gt
  change volume (large r f) ≤ _
  simp [empty]

private theorem small_scalars {r : ℝ} (positive : 0 < r) (f : boundedMaps) :
    ∀ᶠ c : ℝ in 𝓝 0, c • f ∈ small r := by
  obtain ⟨M,bound⟩ := f.property
  have nonneg : 0 ≤ M := (abs_nonneg _).trans (bound 0)
  have pos : 0 < M + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos positive pos)] with c near
  have short : |c| < r / (M + 1) := by simpa [Metric.mem_ball,Real.dist_eq] using near
  refine small_of_bound fun x => ?_
  change |c * f.val x| ≤ r
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((bound x).trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg c)).trans ((lt_div_iff₀ pos).mp short).le

private theorem absorbing : ∀ U ∈ windows, Absorbent ℝ U := by
  rintro _ ⟨r,positive,rfl⟩
  exact (absorbent_iff_eventually_nhdsNE_zero (𝕜 := ℝ) (E := ↥boundedMaps) (s := small r)).mpr
    fun f => (small_scalars positive f).filter_mono nhdsWithin_le_nhds

def step (a t : ℝ) : boundedMaps :=
  ⟨fun x => if x ∈ Ico 0 t then a else 0,|a|,fun x => by
    change |if x ∈ Ico 0 t then a else (0 : ℝ)| ≤ |a|
    split <;> simp⟩

def family : Set boundedMaps := range fun a => step a 1

theorem witness : ∃ t : TopologicalSpace boundedMaps, letI := t
    ∃ _ : IsTopologicalAddGroup boundedMaps, ContinuousSMul ℝ boundedMaps ∧
    @ChainBounded boundedMaps (LeftStructure (Multiplicative boundedMaps)) family ∧
    ¬ VectorBounded family := by
  obtain ⟨t,⟨⟨additive,scaling⟩,basis⟩,_⟩ := theorem_12_4_3 base shrink balanced absorbing
  letI := t
  refine ⟨t,additive,scaling,?_,?_⟩
  · intro U near
    obtain ⟨V,around,inside⟩ :=
      (theorem_12_1_1 (G := Multiplicative boundedMaps)).1.mem_iff.mp near
    obtain ⟨_,⟨r,positive,rfl⟩,fits⟩ := basis.mem_iff.mp
      (show (V : Set boundedMaps) ∈ 𝓝 (0 : boundedMaps) from around)
    obtain ⟨n,short⟩ := exists_nat_one_div_lt positive
    let width := 1/((n:ℝ)+1)
    have pos : 0 < width := by unfold width; positivity
    refine ⟨{0},finite_singleton _,n,?_⟩
    rintro _ ⟨a,rfl⟩
    have path (k : ℕ) : step a (k*width) ∈ (Expansion U)^[k] {0} := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero,zero_mul,Function.iterate_zero_apply,mem_singleton_iff]
        exact Subtype.ext (funext fun x => by simp [step])
      | succ k previous =>
        rw [Function.iterate_succ_apply']
        apply expanded.mpr
        refine ⟨_,previous,inside (fits ?_)⟩
        let s := (k : ℝ)*width
        change volume (large r (-step a s + step a ((k.succ:ℝ)*width))) ≤ ENNReal.ofReal r
        rw [Nat.cast_succ,add_mul,one_mul]
        change volume (large r (-step a s + step a (s+width))) ≤ ENNReal.ofReal r
        have subset : large r (-step a s + step a (s+width)) ⊆ Ico s (s+width) := by
          intro x hit
          change r < |-(if x ∈ Ico 0 s then a else 0) +
            (if x ∈ Ico 0 (s+width) then a else 0)| at hit
          simp only [mem_Ico] at hit ⊢
          split_ifs at hit <;> simp only [neg_add_cancel,neg_zero,zero_add,add_zero,abs_zero] at hit <;>
            grind
        refine (measure_mono subset).trans ?_
        rw [Real.volume_Ico,add_sub_cancel_left]
        exact ENNReal.ofReal_le_ofReal short.le
    have full : ((↑(n+1) : ℝ)*width) = 1 := by
      rw [Nat.cast_add,Nat.cast_one]
      unfold width
      field_simp
    simpa only [full] using path (n+1)
  intro bounded
  obtain ⟨c,cover⟩ := bounded (small (1/2)) (basis.mem_of_mem
    (i := small (1/2)) ⟨1/2,by norm_num,rfl⟩)
  obtain ⟨f,near,equal⟩ := cover (mem_range_self (f := fun a => step a 1) (|c|+1))
  change volume (large (1/2) f) ≤ ENNReal.ofReal (1/2) at near
  have subset : Ico (0:ℝ) 1 ⊆ large (1/2) f := by
    intro x member
    have value : c * f.val x = |c|+1 := by
      simpa [step,member.1,member.2] using congrArg (fun g : boundedMaps => g.val x) equal
    by_contra missed
    have bound : |f.val x| ≤ 1/2 := le_of_not_gt missed
    have impossible := congrArg abs value
    rw [abs_mul,abs_of_pos (show 0 < |c|+1 by positivity)] at impossible
    nlinarith [mul_le_mul_of_nonneg_left bound (abs_nonneg c),abs_nonneg c]
  have impossible := (measure_mono subset).trans near
  rw [Real.volume_Ico,ENNReal.ofReal_le_ofReal_iff (by norm_num)] at impossible
  norm_num at impossible

end SmallSupports

theorem problem_12_4_202_note :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (t : TopologicalSpace E)
      (_ : @IsTopologicalAddGroup E t _) (_ : @ContinuousSMul ℝ E _ _ t) (S : Set E),
        @ChainBounded E (LeftStructure (Multiplicative E)) S ∧ ¬ VectorBounded S ∧
          ¬ LocallyConvexSpace ℝ E := by
  obtain ⟨t,additive,scaling,chains,unbounded⟩ := SmallSupports.witness
  letI := t
  refine ⟨SmallSupports.boundedMaps,inferInstance,inferInstance,t,additive,scaling,
    SmallSupports.family,chains,unbounded,fun convex => ?_⟩
  exact unbounded (problem_12_4_202_reverse chains)
abbrev SmallSupportChainsNeedNotBeVectorBounded := problem_12_4_202_note -- 297:17-18

end Wilansky.TopologyForAnalysis.Chapter12
