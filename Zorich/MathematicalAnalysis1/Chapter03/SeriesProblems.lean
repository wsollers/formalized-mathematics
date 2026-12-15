import Zorich.MathematicalAnalysis1.Chapter03.LimitProblems
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real Asymptotics
variable {a b : ℕ → ℝ}

-- 168:5-9 exercise DecreasingTerms | A half-block contains enough terms at least as large as its last term.
theorem exercise_3_2_6_a (p : ∀ n, a (n+1) ≤ a n ∧ 0 < a (n+1)) (h : conv a) :
    a =o[atTop] (fun n => 1/rank n) := by
  have m := antitone_nat_of_succ_le (f := a) fun n => (p n).1
  obtain ⟨s,t⟩ := h
  have d : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N; filter_upwards [eventually_ge_atTop (2*N)] with n i; omega
  have k := ((t.comp (tendsto_add_atTop_nat 1)).sub (t.comp d)).const_mul (2:ℝ)
  rw [sub_self,mul_zero] at k
  refine definition_3_2_19.mpr ⟨fun n => rank n*a n,?_,
    .of_forall fun n => by have := rank_pos n; simp only [Pi.mul_apply]; field_simp⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
  · intro n; exact mul_nonneg (rank_pos n).le ((p n).2.le.trans (p n).1)
  intro n
  simp only [Function.comp_apply,← blockDiff a (Nat.div_le_self n 2)]
  have r := Finset.sum_le_sum (s := Finset.Icc (n/2) n) (f := fun _ => a n)
    (g := a) (fun i hi => m (Finset.mem_Icc.mp hi).2)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc] at r
  have l : rank n ≤ 2*((n+1-n/2:ℕ):ℝ) := by
    unfold rank; exact_mod_cast (show n+1 ≤ 2*(n+1-n/2) by omega)
  unfold p116_l06
  nlinarith [mul_le_mul_of_nonneg_right l ((p n).2.le.trans (p n).1)]

-- 168:10-14 exercise AlternatingMajorant | Use an ordered, not absolutely convergent, alternating harmonic series.
theorem exercise_3_2_6_b (h : b =o[atTop] (fun n => 1/rank n)) :
    ∃ a : ℕ → ℝ, conv a ∧ b =o[atTop] a := by
  have m : Antitone (fun n => 1/rank n) := by
    intro i j k
    apply one_div_le_one_div_of_le (rank_pos _)
    unfold rank; gcongr
  refine ⟨fun n => (-1:ℝ)^n*(1/rank n),m.tendsto_alternating_series_of_tendsto_zero
    example_3_1_1.1,?_⟩
  rw [isLittleO_iff] at h ⊢
  simpa [norm_mul] using h

def tailMass (a : ℕ → ℝ) (n : ℕ) := ∑' k, a (k+n)
def tailRootDrop (a : ℕ → ℝ) (n : ℕ) := √(tailMass a n)-√(tailMass a (n+1))
def prefixRootRise (a : ℕ → ℝ) (n : ℕ) := √(part a (n+1))-√(part a n)

lemma tailSplit (s : Summable a) (n : ℕ) : part a n+tailMass a n = ∑' i, a i :=
  s.sum_add_tsum_nat_add n

lemma tailMassZero (h : Summable a) : Tendsto (tailMass a) atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x := ∑' i, a i)).sub h.hasSum.tendsto_sum_nat
  rw [sub_self] at t
  exact t.congr fun n => (sub_eq_iff_eq_add'.mpr (tailSplit h n).symm)

-- 168:15-26 counterexample CrossedTailSums | If alpha is independent, shifting the original summands makes every radical difference zero.
theorem exercise_3_2_6_c_obstruction : ∃ u v : ℕ → ℝ, (∀ i, 0 < u i ∧ 0 < v i) ∧
    conv u ∧ conv v ∧ ¬ u =o[atTop] (fun n => √(tailMass v n)-√(tailMass u (n+1))) := by
  let u (i : ℕ) := (1/2:ℝ)^i
  have p (i) : 0 < u i := by unfold u; positivity
  have s : Summable u := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨u,fun n => u (n+1),fun i => ⟨p _,p _⟩,⟨_,s.hasSum.tendsto_sum_nat⟩,
    ⟨_,((summable_nat_add_iff 1).mpr s).hasSum.tendsto_sum_nat⟩,?_⟩
  intro h
  obtain ⟨n,w⟩ := (h.bound one_pos).exists
  simp [tailMass,add_assoc,(p n).ne'] at w

-- 168:15-26 correction SquareRootTail | Read the first tail summand as a; telescope and rationalize the difference.
theorem exercise_3_2_6_c_corrected (p : ∀ n, 0 < a n) (h : conv a) :
    conv (tailRootDrop a) ∧ (∀ n, 0 < tailRootDrop a n) ∧ a =o[atTop] tailRootDrop a := by
  have s := (positiveBridge fun n => (p n).le).mp h
  have w := (tailMassZero s).sqrt
  rw [Real.sqrt_zero] at w
  have u (n) : 0 ≤ tailMass a n := tsum_nonneg fun _ => (p _).le
  have d (n) : tailMass a n = a n+tailMass a (n+1) := by
    have r := tailSplit s (n+1)
    rw [show part a (n+1) = part a n+a n from Finset.sum_range_succ _ _] at r
    linarith [tailSplit s n]
  refine ⟨⟨√(tailMass a 0),?_⟩,fun n => sub_pos.mpr
    (Real.sqrt_lt_sqrt (u _) (by linarith [d n,p n])),?_⟩
  · have r := w.const_sub (√(tailMass a 0))
    rw [sub_zero] at r
    apply r.congr
    intro n
    change _ = ∑ i ∈ Finset.range n, (√(tailMass a i)-√(tailMass a (i+1)))
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
  refine definition_3_2_19.mpr ⟨fun n => √(tailMass a n)+√(tailMass a (n+1)),
    by simpa using w.add (w.comp (tendsto_add_atTop_nat 1)),.of_forall fun n => ?_⟩
  rw [Pi.mul_apply,tailRootDrop,← sq_sub_sq,Real.sq_sqrt (u n),Real.sq_sqrt (u (n+1))]
  linarith [d n]

-- 168:27-38 exercise SquareRootPrefix | Start with the second term; the new divergent terms have vanishing relative size.
theorem exercise_3_2_6_d (p : ∀ n, 0 < a n) (h : ¬conv a) :
    ¬conv (fun n => prefixRootRise a (n+1)) ∧ (∀ n, 0 < prefixRootRise a n) ∧
      prefixRootRise a =o[atTop] a := by
  have u (n) : 0 ≤ part a n := Finset.sum_nonneg fun _ _ => (p _).le
  have d (n) : part a (n+1) = part a n+a n := Finset.sum_range_succ _ _
  have t : Tendsto (part a) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (p n).le).mp
      (mt (positiveBridge fun n => (p n).le).mpr h)
  have r := Real.tendsto_sqrt_atTop.comp t
  have q (n) : √(part a n) < √(part a (n+1)) :=
    Real.sqrt_lt_sqrt (u n) (by linarith [d n,p n])
  refine ⟨?_,fun n => sub_pos.mpr (q n),?_⟩
  · have k : Tendsto (part (fun n => prefixRootRise a (n+1))) atTop atTop := by
      apply (tendsto_atTop_add_const_right atTop (-√(part a 1))
        (r.comp (tendsto_add_atTop_nat 1))).congr
      intro n
      change √(part a (n+1)) + _ = ∑ i ∈ Finset.range n,
        (√(part a ((i+1)+1))-√(part a (i+1)))
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
        (Finset.sum_range_sub (fun j => √(part a (j+1))) n).symm
    rintro ⟨y,b⟩
    exact not_tendsto_atTop_of_tendsto_nhds b k
  have v : Tendsto (fun n => √(part a (n+1))+√(part a n)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (sqrt_nonneg _)) r
  refine definition_3_2_19.mpr ⟨_,v.inv_tendsto_atTop,.of_forall fun n => ?_⟩
  have l : 0 < √(part a (n+1))+√(part a n) := by linarith [q n,sqrt_nonneg (part a n)]
  rw [Pi.mul_apply,Pi.inv_apply,prefixRootRise,← div_eq_inv_mul,eq_div_iff l.ne',mul_comm,← sq_sub_sq,
    Real.sq_sqrt (u _),Real.sq_sqrt (u _),d]; ring

-- 168:39-41 corollary NoUniversalSeries | Every proposed positive benchmark has a strictly separated competitor of the same class.
theorem p168_l39 (p : ∀ n, 0 < a n) :
    (conv a → ∃ b, conv b ∧ a =o[atTop] b ∧ ¬ b =O[atTop] a) ∧
    (¬conv a → ∃ b, ¬conv b ∧ b =o[atTop] a ∧ ¬ a =O[atTop] b) := by
  have k {u v : ℕ → ℝ} (p : ∀ n, 0 < u n) (t : u =o[atTop] v) : ¬ v =O[atTop] u := by
    intro w
    have r := (t.trans_isBigO w).tendsto_div_nhds_zero
    have s : Tendsto (fun n => u n/u n) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun n => (div_self (p n).ne').symm
    exact one_ne_zero (tendsto_nhds_unique s r)
  constructor
  · intro h
    obtain ⟨r,_,t⟩ := exercise_3_2_6_c_corrected p h
    exact ⟨_,r,t,k p t⟩
  intro h
  obtain ⟨r,q,t⟩ := exercise_3_2_6_d p h
  refine ⟨prefixRootRise a,?_,t,k q t⟩
  intro c
  exact r ((positiveBridge fun n => (q (n+1)).le).mpr
    ((summable_nat_add_iff 1).mpr ((positiveBridge fun n => (q n).le).mp c)))

abbrev DecreasingTerms := @exercise_3_2_6_a
abbrev AlternatingMajorant := @exercise_3_2_6_b
abbrev CrossedTailSums := @exercise_3_2_6_c_obstruction
abbrev SquareRootTail := @exercise_3_2_6_c_corrected
abbrev SquareRootPrefix := @exercise_3_2_6_d
abbrev NoUniversalSeries := @p168_l39

end
end Zorich.MathematicalAnalysis1.Chapter03
