import Abbott.UnderstandingAnalysis.Chapter04.Images

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Real
variable {f : ℝ → ℝ}
theorem gridDecrease (he : f 0 = f 1) (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ Icc (0:ℝ) (1-1/n), f (x+1/n) ≤ f x := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  by_contra! h
  have inc : ∀ k : ℕ, k < n → f (k/n) < f (((k:ℝ)+1)/n) := by
    intro k hk
    rw [add_div]
    apply h
    refine ⟨by positivity,le_sub_iff_add_le.mpr ?_⟩
    rw [← add_div,div_le_iff₀ hp,one_mul]
    exact_mod_cast hk
  have step : ∀ k : ℕ, k ≤ n → f 0 ≤ f (k/n) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (ih (by omega)).trans (inc k hk).le
  have h' := (step (n-1) (by omega)).trans_lt (inc (n-1) (by omega))
  rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,div_self hp.ne',he] at h'
  exact lt_irrefl _ h'

theorem exercise_4_5_6_b (hf : ContinuousOn f (Icc 0 1)) (he : f 0 = f 1) (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, |x-y| = 1/n ∧ f x = f y := by
  obtain ⟨x,hx,h⟩ := gridDecrease he n hn
  obtain ⟨y,hy,k⟩ := gridDecrease (f := fun t => -f t) (by rw [he]) n hn
  have hp : 0 < 1/(n:ℝ) := by positivity
  have m : MapsTo (fun t : ℝ => t+1/n) (Icc 0 (1-1/n)) (Icc 0 1) :=
    fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have s : Icc (0:ℝ) (1-1/n) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  obtain ⟨z,hz,e⟩ := isPreconnected_Icc.intermediate_value₂ hx hy
    (hf.comp (continuousOn_id.add continuousOn_const) m) (hf.mono s) h (neg_le_neg_iff.mp k)
  exact ⟨z+1/n,m hz,z,s hz,by rw [add_sub_cancel_left,abs_of_pos hp],e⟩
abbrev ReciprocalChords := @exercise_4_5_6_b

theorem exercise_4_5_6_a (hf : ContinuousOn f (Icc 0 1)) (he : f 0 = f 1) :
    ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, |x-y| = 1/2 ∧ f x = f y := by
  simpa using exercise_4_5_6_b hf he 2 (by decide)
abbrev HalfChord := @exercise_4_5_6_a

theorem exercise_4_5_6_c : ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = g 1 ∧ ∀ x y, |x-y| = 2/5 → g x ≠ g y := by
  let g := fun x : ℝ => x+cos (5*π*x)/2
  have h (x : ℝ) : g (x+2/5) ≠ g x := by
    unfold g
    rw [show 5*π*(x+2/5) = 5*π*x+2*π by ring,cos_add_two_pi]; linarith
  refine ⟨g,continuous_id.add ((continuous_cos.comp (continuous_const.mul continuous_id)).div_const _),
    ?_,fun x y e => ?_⟩
  · have eq := cos_nat_mul_pi 5
    norm_num at eq
    norm_num [g,eq]
  · rcases le_total y x with hxy|hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at e
      rw [show x = y+2/5 by linarith]; exact h y
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at e
      rw [show y = x+2/5 by linarith]; exact (h x).symm
abbrev MissingChord := @exercise_4_5_6_c

end Abbott.UnderstandingAnalysis.Chapter04
