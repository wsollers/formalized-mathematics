import Abbott.UnderstandingAnalysis.Chapter02.RecursiveLimits

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def NewtonSquareRoot (c x : ℝ) := PositiveIterate (fun y => (y+c/y)/2) x

theorem NewtonStepBounds (c x : ℝ) (hc : 0<c) (hx : Real.sqrt c ≤ x) :
    Real.sqrt c ≤ (x+c/x)/2 ∧ (x+c/x)/2 ≤ x := by
  have hs := Real.sq_sqrt hc.le
  have hsp := Real.sqrt_pos.mpr hc
  have hp : 0<x := hsp.trans_le hx
  have hm : x*(c/x)=c := mul_div_cancel₀ c hp.ne'
  have hq : c/x ≤ x := (div_le_iff₀ hp).2 (by nlinarith)
  constructor
  · nlinarith [sq_nonneg (x-Real.sqrt c)]
  · linarith

theorem NewtonIterationBounds (c x : ℝ) (hc : 0<c) (hx : Real.sqrt c ≤ x) :
    ∀ n, (fun y => (y+c/y)/2)^[n] x ∈ Set.Icc (Real.sqrt c) x := by
  apply IterateInInterval _ x _ x ⟨hx,le_rfl⟩
  intro y hy
  have h := NewtonStepBounds c y hc hy.1
  exact ⟨h.1,h.2.trans hy.2⟩

theorem NewtonIterationAntitone (c x : ℝ) (hc : 0<c) (hx : Real.sqrt c ≤ x) :
    Antitone (fun n : ℕ => (fun y => (y+c/y)/2)^[n] x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply']
  exact (NewtonStepBounds c _ hc (NewtonIterationBounds c x hc hx n).1).2

theorem NewtonIterationConverges (c x : ℝ) (hc : 0<c) (hx : Real.sqrt c ≤ x) :
    Tendsto (NewtonSquareRoot c x) atTop (𝓝 (Real.sqrt c)) := by
  let f : ℝ → ℝ := fun y => (y+c/y)/2
  have hseq : Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 (⨅ n, f^[n] x)) :=
    tendsto_atTop_ciInf (NewtonIterationAntitone c x hc hx)
      ⟨Real.sqrt c,fun _ ⟨n,hn⟩ => hn ▸ (NewtonIterationBounds c x hc hx n).1⟩
  let L := ⨅ n, f^[n] x
  have hL : Real.sqrt c ≤ L := ge_of_tendsto hseq (Eventually.of_forall (fun n => (NewtonIterationBounds c x hc hx n).1))
  have hp : 0<L := (Real.sqrt_pos.mpr hc).trans_le hL
  have hpos : Tendsto (PositiveIterate f x) atTop (𝓝 L) := (PositiveIterateLimit f x L).2 hseq
  have hf : ContinuousAt f L := (continuousAt_id.add (continuousAt_const.div continuousAt_id hp.ne')).div_const 2
  have he := IterateLimitFixedPoint f x L hpos hf
  change L=(L+c/L)/2 at he
  have hm : L*(c/L)=c := mul_div_cancel₀ c hp.ne'
  have hs := Real.sq_sqrt hc.le
  have hroot : L=Real.sqrt c := by nlinarith [Real.sqrt_nonneg c,sq_nonneg (L-Real.sqrt c)]
  rwa [hroot] at hpos

theorem exercise_2_4_5_a :
    (∀ n : ℕ+, 2 ≤ (NewtonSquareRoot 2 2 n)^2) ∧
    (∀ n : ℕ+, 0 ≤ NewtonSquareRoot 2 2 n-NewtonSquareRoot 2 2 (n+1)) ∧
    Tendsto (NewtonSquareRoot 2 2) atTop (𝓝 (Real.sqrt 2)) := by
  have hx : Real.sqrt 2 ≤ (2:ℝ) := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  have hbound := NewtonIterationBounds 2 2 (by norm_num) hx
  refine ⟨fun n => ?_,fun n => ?_,NewtonIterationConverges 2 2 (by norm_num) hx⟩
  · have h := hbound n.natPred
    change 2 ≤ ((fun y : ℝ => (y+2/y)/2)^[n.natPred] 2)^2
    nlinarith [h.1,Real.sqrt_nonneg (2:ℝ),Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  · change 0 ≤ PositiveIterate _ _ n-PositiveIterate _ _ (n+1)
    rw [PositiveIterateRecurrence]
    exact sub_nonneg.mpr (NewtonStepBounds 2 _ (by norm_num) (hbound n.natPred).1).2
abbrev NewtonIterationForSquareRootTwo := exercise_2_4_5_a

theorem NewtonPositiveParameter (c : ℝ) (hc : 0<c) :
    Tendsto (NewtonSquareRoot c (c+1)) atTop (𝓝 (Real.sqrt c)) := by
  apply NewtonIterationConverges c (c+1) hc
  nlinarith [Real.sq_sqrt hc.le,Real.sqrt_nonneg c,sq_nonneg (c-1)]
theorem exercise_2_4_5_b (c : ℝ) (hc : 0≤c) :
    Tendsto (NewtonSquareRoot c (c+1)) atTop (𝓝 (Real.sqrt c)) := by
  rcases eq_or_lt_of_le hc with he | hp
  · subst c
    have hi : ∀ n : ℕ, (fun y : ℝ => (y+0/y)/2)^[n] 1 = (1/2:ℝ)^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]; simp only [zero_div,add_zero]; ring
    have hf : NewtonSquareRoot 0 (0+1) = (fun n : ℕ+ => (1/2:ℝ)^n.natPred) := by
      funext n
      simpa only [NewtonSquareRoot,PositiveIterate,zero_add] using hi n.natPred
    rw [hf,Real.sqrt_zero]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp OrderIso.pnatIsoNat.tendsto_atTop
  · exact NewtonPositiveParameter c hp
abbrev NewtonIterationForAnyNonnegativeSquareRoot := exercise_2_4_5_b

end Abbott.UnderstandingAnalysis.Chapter02
