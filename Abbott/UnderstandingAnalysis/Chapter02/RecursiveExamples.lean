import Abbott.UnderstandingAnalysis.Chapter02.RecursiveLimits

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def ReflectionSequence (n : ℕ+) : ℝ := (3+AlternatingSigns n)/2

theorem ReflectionInitialAndStep : ReflectionSequence 1=1 ∧
    ∀ n, ReflectionSequence (n+1)=3-ReflectionSequence n := by
  constructor
  · norm_num [ReflectionSequence,AlternatingSigns]
  · intro n
    simp only [ReflectionSequence,AlternatingSigns,PNat.add_coe,PNat.val_ofNat,pow_add,pow_one]
    ring

theorem exercise_2_4_2_a : Divergent ReflectionSequence := by
  rintro ⟨L,hL⟩
  have he : L=2 := LimitOfFrequentConstant _ L 2 hL (fun N =>
    ⟨2*N,by change (N:ℕ)≤2*(N:ℕ); omega,by norm_num [ReflectionSequence,AlternatingSignsEven]⟩)
  have ho : L=1 := LimitOfFrequentConstant _ L 1 hL (fun N =>
    ⟨2*N+1,by change (N:ℕ)≤2*(N:ℕ)+1; omega,by norm_num [ReflectionSequence,AlternatingSignsOdd]⟩)
  linarith
abbrev ReflectionRecursionHasNoLimitToSubstitute := exercise_2_4_2_a

noncomputable def ReciprocalThreeSequence := PositiveIterate (fun x => 3-1/x) 1

theorem exercise_2_4_2_b : Tendsto ReciprocalThreeSequence atTop (𝓝 ((3+Real.sqrt 5)/2)) := by
  have hm : Set.MapsTo (fun x : ℝ => 3-1/x) (Set.Icc 1 3) (Set.Icc 1 3) := by
    intro x hx
    have hp : 0<x := lt_of_lt_of_le (by norm_num) hx.1
    have hi : 1/x ≤ 1 := (div_le_iff₀ hp).2 (by linarith [hx.1])
    have hi0 : 0<1/x := by positivity
    constructor <;> linarith
  have hmono : MonotoneOn (fun x : ℝ => 3-1/x) (Set.Icc 1 3) := by
    intro x hx y _ hxy
    have hh := one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hx.1) hxy
    linarith
  obtain ⟨L,hL,hconv⟩ := IterateConverges (fun x => 3-1/x) 1 1 3 (by norm_num) hm hmono
  have hp : L≠0 := by linarith [hL.1]
  have he := IterateLimitFixedPoint (fun x => 3-1/x) 1 L hconv
    (continuousAt_const.sub (continuousAt_const.div continuousAt_id hp))
  have hid : 1/L=3-L := by linarith
  have hpoly := (div_eq_iff hp).1 hid
  have hs := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have hs0 := Real.sqrt_nonneg (5:ℝ)
  have hs1 : 1<Real.sqrt 5 := by nlinarith
  have hroot : L=(3+Real.sqrt 5)/2 := by nlinarith [hL.1,sq_nonneg (2*L-3-Real.sqrt 5)]
  rwa [hroot] at hconv
abbrev ReciprocalThreeRecursionConvergesToLargerRoot := exercise_2_4_2_b

noncomputable def NestedAdditiveRadicals := PositiveIterate (fun x => Real.sqrt (2+x)) (Real.sqrt 2)
noncomputable def NestedMultiplicativeRadicals := PositiveIterate (fun x => Real.sqrt (2*x)) (Real.sqrt 2)

theorem exercise_2_4_3_a : Tendsto NestedAdditiveRadicals atTop (𝓝 2) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hs0 := Real.sqrt_nonneg (2:ℝ)
  have hx : Real.sqrt 2 ∈ Set.Icc 0 2 := ⟨hs0,by nlinarith⟩
  have hm : Set.MapsTo (fun x : ℝ => Real.sqrt (2+x)) (Set.Icc 0 2) (Set.Icc 0 2) := by
    intro x hx
    refine ⟨Real.sqrt_nonneg _,?_⟩
    have hsq := Real.sq_sqrt (show 0≤2+x by linarith [hx.1])
    nlinarith [Real.sqrt_nonneg (2+x),hx.2]
  obtain ⟨L,hL,hconv⟩ := IterateConverges (fun x => Real.sqrt (2+x)) (Real.sqrt 2) 0 2 hx hm
    (fun _ _ _ _ hxy => Real.sqrt_le_sqrt (by linarith))
  have he := IterateLimitFixedPoint (fun x => Real.sqrt (2+x)) (Real.sqrt 2) L hconv
    (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id))
  have hsq := Real.sq_sqrt (show 0≤2+L by linarith [hL.1])
  rw [← he] at hsq
  have hroot : L=2 := by nlinarith [hL.1,hL.2]
  rwa [hroot] at hconv
abbrev NestedAdditiveSquareRootsConvergeToTwo := exercise_2_4_3_a

theorem exercise_2_4_3_b : Tendsto NestedMultiplicativeRadicals atTop (𝓝 2) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hs0 := Real.sqrt_nonneg (2:ℝ)
  have hx : Real.sqrt 2 ∈ Set.Icc 1 2 := by constructor <;> nlinarith
  have hm : Set.MapsTo (fun x : ℝ => Real.sqrt (2*x)) (Set.Icc 1 2) (Set.Icc 1 2) := by
    intro x hx
    have hsq := Real.sq_sqrt (show 0≤2*x by linarith [hx.1])
    have hp := Real.sqrt_nonneg (2*x)
    constructor <;> nlinarith [hx.1,hx.2]
  obtain ⟨L,hL,hconv⟩ := IterateConverges (fun x => Real.sqrt (2*x)) (Real.sqrt 2) 1 2 hx hm
    (fun _ _ _ _ hxy => Real.sqrt_le_sqrt (by linarith))
  have he := IterateLimitFixedPoint (fun x => Real.sqrt (2*x)) (Real.sqrt 2) L hconv
    (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_id))
  have hsq := Real.sq_sqrt (show 0≤2*L by linarith [hL.1])
  rw [← he] at hsq
  have hroot : L=2 := by nlinarith [hL.1,hL.2]
  rwa [hroot] at hconv
abbrev NestedMultiplicativeSquareRootsConvergeToTwo := exercise_2_4_3_b

end Abbott.UnderstandingAnalysis.Chapter02
