import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannBlockLimits
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

theorem theorem_3_54 (a : ℕ → ℝ) (ha : remarks_3_46_conditional a) (α β : EReal) (hαβ : α ≤ β) :
    ∃ e : Equiv.Perm ℕ,
      definition_3_16_lower (fun n => ∑ i ∈ Finset.range n,a (e i))=α ∧
      definition_3_16_upper (fun n => ∑ i ∈ Finset.range n,a (e i))=β := by
  obtain ⟨A,hA⟩ := helper_extended_real_targets α
  obtain ⟨B,hB⟩ := helper_extended_real_targets β
  let p := fun n => a (theorem_3_54_positive_index a n)
  let q := fun n => -a (theorem_3_54_negative_index a n)
  have hp : Tendsto (helper_prefix p) atTop atTop := (theorem_3_54_enumerated_unbounded a ha).1
  have hq : Tendsto (helper_prefix q) atTop atTop := (theorem_3_54_enumerated_unbounded a ha).2
  let states := helper_riemann_states p q A B hp hq
  let P := fun n => (states n).1
  let Q := fun n => (states n).2
  have hP : StrictMono P := (helper_riemann_states_strict p q A B hp hq).1
  have hQ : StrictMono Q := (helper_riemann_states_strict p q A B hp hq).2
  have hP0 : P 0=0 := rfl
  have hQ0 : Q 0=0 := rfl
  let σ := helper_block_schedule P Q
  have hinf := helper_block_schedule_infinite P Q hP hQ
  let e := helper_sign_permutation a ha σ hinf.1 hinf.2
  let S := helper_prefix (fun n => a (e n))
  have he (n : ℕ) : e n=helper_sign_shuffle a σ n := rfl
  have hsum (n : ℕ) : S n=helper_prefix p (Nat.count σ n)-helper_prefix q (Nat.count (fun j => ¬σ j) n) := by
    dsimp [S,helper_prefix]
    simp only [he,helper_sign_shuffle_sum]
    dsimp [p,q]
    rw [Finset.sum_neg_distrib,sub_neg_eq_add]
  let T := fun n => P n+Q n
  let M := fun n => P (n+1)+Q n
  have hT : StrictMono T := fun i j h => Nat.add_lt_add (hP h) (hQ h)
  have hM : StrictMono M := fun i j h => Nat.add_lt_add (hP (Nat.add_lt_add_right h 1)) (hQ h)
  have hT0 : T 0=0 := rfl
  have hsumT (n : ℕ) : S (T n)=helper_prefix p (P n)-helper_prefix q (Q n) := by
    rw [hsum]
    have hc := helper_block_counts_start P Q hP hQ hP0 hQ0 n
    change helper_prefix p (Nat.count (helper_block_schedule P Q) (P n+Q n))-
      helper_prefix q (Nat.count (fun j => ¬helper_block_schedule P Q j) (P n+Q n)) = _
    rw [hc.1,hc.2]
  have hsumM (n : ℕ) : S (M n)=helper_prefix p (P (n+1))-helper_prefix q (Q n) := by
    rw [hsum]
    have hc := helper_block_counts_middle P Q hP hQ hP0 hQ0 n
    change helper_prefix p (Nat.count (helper_block_schedule P Q) (P (n+1)+Q n))-
      helper_prefix q (Nat.count (fun j => ¬helper_block_schedule P Q j) (P (n+1)+Q n)) = _
    rw [hc.1,hc.2]
  have ha0 := (helper_limit_iff _ _).mp (theorem_3_23_terms a ha.1)
  have hp0 : Tendsto p atTop (𝓝 0) := ha0.comp (theorem_3_54_index_properties a ha).1.tendsto_atTop
  have hq0 : Tendsto q atTop (𝓝 0) := by
    simpa only [q,neg_zero,Function.comp_def] using
      (ha0.comp (theorem_3_54_index_properties a ha).2.1.tendsto_atTop).neg
  have hstep (n : ℕ) : helper_riemann_transition p q (A n) (B n) (P n,Q n) (P (n+1),Q (n+1)) :=
    helper_riemann_states_step p q A B hp hq n
  have hlimits := helper_riemann_endpoint_limits p q A B P Q α β hαβ hP hQ hp0 hq0 hA hB hstep
  have hlow : Tendsto (fun n => (S (T n):EReal)) atTop (𝓝 α) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [hsumT] using hlimits.2
  have hhigh : Tendsto (fun n => (S (M n):EReal)) atTop (𝓝 β) := by
    simpa only [hsumM] using hlimits.1
  refine ⟨e,helper_block_extrema S T M hT hM hT0 α β hlow hhigh ?_⟩
  intro k n hlo hhi
  exact helper_shuffle_block_bounds a ha P Q hP hQ k n hlo hhi.le
abbrev RiemannRearrangementWithPrescribedExtendedLowerAndUpperLimits := @theorem_3_54
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
