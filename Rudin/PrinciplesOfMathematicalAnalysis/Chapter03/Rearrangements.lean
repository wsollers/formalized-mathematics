import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.AbelProduct
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

def definition_3_52 {E : Type*} (a : ℕ → E) (e : Equiv.Perm ℕ) : ℕ → E := a ∘ e
abbrev RearrangementByPermutation := @definition_3_52

def example_3_53_index (n : ℕ) : ℕ :=
  if n%3=0 then 4*(n/3) else if n%3=1 then 4*(n/3)+2 else 2*(n/3)+1
abbrev TwoPositiveOneNegativeIndex := @example_3_53_index

def helper_rearrangement_inverse (n : ℕ) : ℕ :=
  if n%2=0 then if n%4=0 then 3*(n/4) else 3*(n/4)+1 else 3*(n/2)+2
abbrev TwoPositiveOneNegativeInverseIndex := @helper_rearrangement_inverse

def example_3_53_permutation : Equiv.Perm ℕ where
  toFun := example_3_53_index
  invFun := helper_rearrangement_inverse
  left_inv := by
    intro n
    dsimp [example_3_53_index,helper_rearrangement_inverse]
    split_ifs <;> omega
  right_inv := by
    intro n
    dsimp [example_3_53_index,helper_rearrangement_inverse]
    split_ifs <;> omega
abbrev TwoPositiveOneNegativePermutation := @example_3_53_permutation

noncomputable def helper_harmonic_signed (n : ℕ) : ℝ := (-1)^n/(n+1)
noncomputable abbrev SignedHarmonicTerm := @helper_harmonic_signed

theorem example_3_53_block_positive (n : ℕ) :
    0 < (1:ℝ)/(4*n+1)+1/(4*n+3)-1/(2*n+2) := by
  have h1 : (1:ℝ)/(4*n+4)<1/(4*n+1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  have h2 : (1:ℝ)/(4*n+4)<1/(4*n+3) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  have he : (1:ℝ)/(4*n+4)+1/(4*n+4)=1/(2*n+2) := by
    field_simp
    ring
  linarith
abbrev RearrangedHarmonicTripleIsPositive := @example_3_53_block_positive

theorem example_3_53_original_bound (s : ℝ) (hs : definition_3_21 helper_harmonic_signed s) :
    s < 5/6 := by
  have hm : Antitone (fun n : ℕ => (1:ℝ)/(n+1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1:ℝ)^i*(1/(i+1))) atTop (𝓝 s) := by
    simpa only [helper_harmonic_signed,div_eq_mul_inv,one_mul] using (helper_series_limit_iff _ _).mp hs
  have hb := hm.tendsto_le_alternating_series ht 2
  norm_num [Finset.sum_range_succ] at hb
  linarith
abbrev OriginalAlternatingHarmonicSumBelowFiveSixths := @example_3_53_original_bound


theorem example_3_53_triple (n : ℕ) :
    (∑ i ∈ Finset.range 3, definition_3_52 helper_harmonic_signed example_3_53_permutation (3*n+i)) =
      (1:ℝ)/(4*n+1)+1/(4*n+3)-1/(2*n+2) := by
  have h0 : example_3_53_index (3*n)=4*n := by unfold example_3_53_index; split_ifs <;> omega
  have h1 : example_3_53_index (3*n+1)=4*n+2 := by unfold example_3_53_index; split_ifs <;> omega
  have h2 : example_3_53_index (3*n+2)=2*n+1 := by unfold example_3_53_index; split_ifs <;> omega
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero]
  change helper_harmonic_signed (example_3_53_index (3*n)) +
    helper_harmonic_signed (example_3_53_index (3*n+1)) +
    helper_harmonic_signed (example_3_53_index (3*n+2)) = _
  rw [h0,h1,h2]
  norm_num [helper_harmonic_signed,pow_add,pow_mul,Nat.cast_add,Nat.cast_mul]
  ring
abbrev RearrangedHarmonicTripleFormula := @example_3_53_triple

theorem example_3_53_third_partials_strict : StrictMono (fun n =>
    ∑ i ∈ Finset.range (3*n), definition_3_52 helper_harmonic_signed example_3_53_permutation i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [show 3*(n+1)=3*n+3 by omega,Finset.sum_range_add]
  have h := example_3_53_block_positive n
  rw [← example_3_53_triple] at h
  simpa only [lt_add_iff_pos_right] using h
abbrev EveryThirdRearrangedPartialSumStrictlyIncreases := @example_3_53_third_partials_strict


theorem helper_harmonic_block_identity (n : ℕ) :
    (∑ i ∈ Finset.range 4, helper_harmonic_signed (4*n+i)) +
    (1/2:ℝ)*(∑ i ∈ Finset.range 2, helper_harmonic_signed (2*n+i)) =
    (1:ℝ)/(4*n+1)+1/(4*n+3)-1/(2*n+2) := by
  norm_num [Finset.sum_range_succ,helper_harmonic_signed,pow_add,pow_mul,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring
abbrev HarmonicFourAndTwoBlockIdentity := @helper_harmonic_block_identity

theorem example_3_53_partial_identity (n : ℕ) :
    (∑ i ∈ Finset.range (3*n), definition_3_52 helper_harmonic_signed example_3_53_permutation i) =
    (∑ i ∈ Finset.range (4*n), helper_harmonic_signed i) +
    (1/2:ℝ)*(∑ i ∈ Finset.range (2*n), helper_harmonic_signed i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3*(n+1)=3*n+3 by omega,show 4*(n+1)=4*n+4 by omega,
      show 2*(n+1)=2*n+2 by omega]
    rw [Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add,
      ih,example_3_53_triple]
    have h := helper_harmonic_block_identity n
    linarith
abbrev RearrangedThirdPartialsAsOriginalPartialSums := @example_3_53_partial_identity


theorem helper_series_three_blocks (a : ℕ → ℝ) (s : ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range (3*n), a i) atTop (𝓝 s)) :
    definition_3_21 a s := by
  apply (helper_series_limit_iff _ _).mpr
  rw [Metric.tendsto_atTop] at ha hs ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := ha (ε/4) (by positivity)
  obtain ⟨M,hM⟩ := hs (ε/4) (by positivity)
  refine ⟨3*(N+M+1),fun n hn => ?_⟩
  have hbase : N ≤ 3*(n/3) := by omega
  have hm : M ≤ n/3 := by omega
  have hmain := hM (n/3) hm
  have h0 := hN (3*(n/3)) hbase
  have h1 := hN (3*(n/3)+1) (by omega)
  simp only [dist_eq_norm,sub_zero] at hmain h0 h1 ⊢
  have hrem : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hrem with hr | hr | hr
  · have he : n=3*(n/3) := by omega
    rw [he]
    exact hmain.trans (by linarith : ε/4<ε)
  · have he : n=3*(n/3)+1 := by omega
    rw [he,Finset.sum_range_succ]
    have ht := norm_add_le ((∑ i ∈ Finset.range (3*(n/3)),a i)-s) (a (3*(n/3)))
    have heq : (∑ i ∈ Finset.range (3*(n/3)),a i)+a (3*(n/3))-s =
      ((∑ i ∈ Finset.range (3*(n/3)),a i)-s)+a (3*(n/3)) := by ring
    rw [heq]
    linarith
  · have he : n=3*(n/3)+1+1 := by omega
    rw [he,Finset.sum_range_succ,Finset.sum_range_succ]
    have ht := norm_add_le ((∑ i ∈ Finset.range (3*(n/3)),a i)-s) (a (3*(n/3)))
    have ht' := norm_add_le (((∑ i ∈ Finset.range (3*(n/3)),a i)-s)+a (3*(n/3))) (a (3*(n/3)+1))
    have heq : (∑ i ∈ Finset.range (3*(n/3)),a i)+a (3*(n/3))+a (3*(n/3)+1)-s =
      (((∑ i ∈ Finset.range (3*(n/3)),a i)-s)+a (3*(n/3)))+a (3*(n/3)+1) := by ring
    rw [heq]
    linarith
abbrev ThreeTermGroupingWithVanishingTerms := @helper_series_three_blocks

theorem example_3_53_convergence (s : ℝ) (hs : definition_3_21 helper_harmonic_signed s) :
    definition_3_21 (definition_3_52 helper_harmonic_signed example_3_53_permutation) (s+(1/2:ℝ)*s) := by
  have ht := (helper_series_limit_iff _ _).mp hs
  have hindex : Tendsto example_3_53_index atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (3*b+3)] with n hn
    unfold example_3_53_index
    split_ifs <;> omega
  apply helper_series_three_blocks
  · exact ((helper_limit_iff _ _).mp (theorem_3_23_terms _ ⟨s,hs⟩)).comp hindex
  · have h4 : Tendsto (fun n : ℕ => 4*n) atTop atTop := by
      exact tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
      exact tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    simpa only [example_3_53_partial_identity,Function.comp_def] using
      (ht.comp h4).add ((ht.comp h2).const_mul (1/2))
abbrev RearrangedHarmonicConvergesToThreeHalvesOriginal := @example_3_53_convergence


theorem example_3_53_sum_separation (s : ℝ) (hs : definition_3_21 helper_harmonic_signed s) :
    s < 5/6 ∧ 5/6 < s+(1/2:ℝ)*s := by
  refine ⟨example_3_53_original_bound s hs,?_⟩
  have ht := (helper_series_limit_iff _ _).mp (example_3_53_convergence s hs)
  have hm := example_3_53_third_partials_strict.monotone
  have h3 : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hbound := hm.ge_of_tendsto (ht.comp h3) 2
  have hstrict := example_3_53_third_partials_strict (show 1<2 by omega)
  have hfirst : (∑ i ∈ Finset.range (3*1), definition_3_52 helper_harmonic_signed example_3_53_permutation i) = (5/6:ℝ) := by
    have h := example_3_53_triple 0
    norm_num at h ⊢
    exact h
  dsimp only at hstrict
  rw [hfirst] at hstrict
  exact hstrict.trans_le hbound
abbrev HarmonicRearrangementChangesTheSum := @example_3_53_sum_separation

theorem example_3_53 : ∃ s t : ℝ,
    definition_3_21 helper_harmonic_signed s ∧
    definition_3_21 (definition_3_52 helper_harmonic_signed example_3_53_permutation) t ∧
    s < 5/6 ∧ 5/6 < t := by
  obtain ⟨s,hs⟩ := remarks_3_46_alternating_harmonic.1
  exact ⟨s,s+(1/2:ℝ)*s,hs,example_3_53_convergence s hs,example_3_53_sum_separation s hs⟩
abbrev ConditionalHarmonicRearrangementHasDifferentSum := @example_3_53

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
