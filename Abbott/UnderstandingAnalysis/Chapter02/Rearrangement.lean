import Abbott.UnderstandingAnalysis.Chapter02.OpeningSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def TwoPositiveOneNegativeIndex (n : ℕ) : ℕ :=
  if n%3=2 then 2*(n/3)+1 else 4*(n/3)+2*(n%3)

def UndoTwoPositiveOneNegativeIndex (n : ℕ) : ℕ :=
  if n%2=1 then 3*(n/2)+2 else 3*(n/4)+(n%4)/2

def TwoPositiveOneNegativePermutation : ℕ ≃ ℕ where
  toFun := TwoPositiveOneNegativeIndex
  invFun := UndoTwoPositiveOneNegativeIndex
  left_inv n := by
    unfold UndoTwoPositiveOneNegativeIndex TwoPositiveOneNegativeIndex
    split_ifs <;> omega
  right_inv n := by
    unfold TwoPositiveOneNegativeIndex UndoTwoPositiveOneNegativeIndex
    split_ifs <;> omega

noncomputable def definition_P052L075 (n : ℕ) : ℝ :=
  if n%3=2 then -1/((2*(n/3):ℕ)+2:ℝ) else 1/((4*(n/3)+2*(n%3):ℕ)+1:ℝ)
noncomputable abbrev RearrangedHarmonicTerm := definition_P052L075

noncomputable def RearrangedPartialSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, RearrangedHarmonicTerm k

theorem theorem_P052L073 (n : ℕ) :
    RearrangedHarmonicTerm n =
      (-1 : ℝ)^(TwoPositiveOneNegativePermutation n) /
        ((TwoPositiveOneNegativePermutation n : ℕ)+1:ℝ) := by
  change _ = (-1 : ℝ)^(TwoPositiveOneNegativeIndex n) /
    ((TwoPositiveOneNegativeIndex n : ℕ)+1:ℝ)
  simp only [RearrangedHarmonicTerm,definition_P052L075,TwoPositiveOneNegativeIndex]
  split_ifs <;> norm_num [pow_add,pow_mul,Nat.cast_add,Nat.cast_mul] <;> ring
abbrev TwoPositiveOneNegativeSeriesIsActualPermutation := theorem_P052L073

theorem RearrangedThreeTerms (n : ℕ) :
    RearrangedHarmonicTerm (3*n) = 1/((4*n:ℕ)+1:ℝ) ∧
    RearrangedHarmonicTerm (3*n+1) = 1/((4*n:ℕ)+3:ℝ) ∧
    RearrangedHarmonicTerm (3*n+2) = -1/((2*n:ℕ)+2:ℝ) := by
  norm_num [RearrangedHarmonicTerm,definition_P052L075,Nat.add_div,Nat.add_mod]
  ring

theorem RearrangedThreeStep (n : ℕ) :
    RearrangedPartialSum (3*(n+1)) = RearrangedPartialSum (3*n) +
      1/((4*n:ℕ)+1:ℝ) + 1/((4*n:ℕ)+3:ℝ) - 1/((2*n:ℕ)+2:ℝ) := by
  rw [show 3*(n+1)=((3*n+1)+1)+1 by omega]
  simp only [RearrangedPartialSum,Finset.sum_range_succ]
  rw [(RearrangedThreeTerms n).1,(RearrangedThreeTerms n).2.1]
  have h := (RearrangedThreeTerms n).2.2
  rw [show 3*n+1+1=3*n+2 by omega,h]
  ring

theorem AlternatingFourStep (n : ℕ) :
    AlternatingPartialSum (4*(n+1)) = AlternatingPartialSum (4*n) +
      1/((4*n:ℕ)+1:ℝ) - 1/((4*n:ℕ)+2:ℝ) +
      1/((4*n:ℕ)+3:ℝ) - 1/((4*n:ℕ)+4:ℝ) := by
  rw [show 4*(n+1)=4*n+1+1+1+1 by omega]
  simp [AlternatingPartialSum,definition_P051L024,Finset.sum_range_succ,pow_add,pow_mul]
  ring

theorem RearrangedBlockIdentity (n : ℕ) :
    RearrangedPartialSum (3*n) = AlternatingPartialSum (4*n) + AlternatingPartialSum (2*n)/2 := by
  induction n with
  | zero => simp [RearrangedPartialSum,AlternatingPartialSum,definition_P051L024]
  | succ n ih =>
    rw [RearrangedThreeStep,AlternatingFourStep,AlternatingEvenStep,ih]
    push_cast
    have he : (1:ℝ)/(2*n+2)/2 = 1/(4*n+4) := by rw [div_div]; congr 1; ring
    have he1 : (1:ℝ)/(2*n+1)/2 = 1/(4*n+2) := by rw [div_div]; congr 1; ring
    rw [sub_div,add_div,he,he1]
    linarith [he]

theorem ReciprocalAffineZero (a b : ℕ) (ha : 0<a) :
    Tendsto (fun n : ℕ => (1:ℝ)/((a*n+b:ℕ):ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun n => by
    change n ≤ a*n+b
    nlinarith) tendsto_id)

theorem TendstoFromResidueClasses (f : ℕ → ℝ) (m : ℕ+) (L : ℝ)
    (h : ∀ r : Fin (m:ℕ), Tendsto (fun n => f ((m:ℕ)*n+r.val)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hh : ∀ r : Fin (m:ℕ), ∃ N, ∀ n ≥ N, dist (f ((m:ℕ)*n+r.val)) L < ε :=
    fun r => Metric.tendsto_atTop.mp (h r) ε hε
  choose N hN using hh
  let M := Finset.univ.sup N
  refine ⟨(m:ℕ)*M, ?_⟩
  intro n hn
  let r : Fin (m:ℕ) := ⟨n%(m:ℕ),Nat.mod_lt _ m.pos⟩
  have hM : N r ≤ M := Finset.le_sup (f := N) (Finset.mem_univ r)
  have hdiv : M ≤ n/(m:ℕ) := (Nat.le_div_iff_mul_le m.pos).2 (by simpa [Nat.mul_comm] using hn)
  have he := hN r (n/(m:ℕ)) (hM.trans hdiv)
  have hid : (m:ℕ)*(n/(m:ℕ))+n%(m:ℕ)=n := by
    simpa [Nat.add_comm] using Nat.mod_add_div n (m:ℕ)
  simpa only [r,hid] using he

theorem theorem_P052L080 (S : ℝ) (hS : Tendsto AlternatingPartialSum atTop (𝓝 S)) :
    Tendsto RearrangedPartialSum atTop (𝓝 ((3/2)*S)) := by
  have h3 : Tendsto (fun n => RearrangedPartialSum (3*n)) atTop (𝓝 ((3/2)*S)) := by
    simp_rw [RearrangedBlockIdentity]
    have h4 := hS.comp (tendsto_atTop_mono (fun n : ℕ => by omega : ∀ n, n ≤ 4*n) tendsto_id)
    have h2 := hS.comp (tendsto_atTop_mono (fun n : ℕ => by omega : ∀ n, n ≤ 2*n) tendsto_id)
    have hh := h4.add (h2.div_const 2)
    have heq : S+S/2=(3/2)*S := by ring
    simpa only [Function.comp_def,heq] using hh
  apply TendstoFromResidueClasses RearrangedPartialSum 3 ((3/2)*S)
  intro r
  fin_cases r
  · simpa using h3
  · have ht := h3.add (ReciprocalAffineZero 4 1 (by decide))
    simpa [RearrangedPartialSum,Finset.sum_range_succ,(RearrangedThreeTerms _).1] using ht
  · have ht := (h3.add (ReciprocalAffineZero 4 1 (by decide))).add
      (ReciprocalAffineZero 4 3 (by decide))
    simpa [RearrangedPartialSum,show ∀ n : ℕ, 3*n+2=(3*n+1)+1 by omega,
      Finset.sum_range_succ,(RearrangedThreeTerms _).1,(RearrangedThreeTerms _).2.1] using ht
abbrev RearrangementChangesHarmonicLimitByFactorThreeHalves := theorem_P052L080

theorem theorem_P052L079 (S : ℝ) (hS : Tendsto AlternatingPartialSum atTop (𝓝 S)) :
    (3/2:ℝ)*S ≠ S := by
  have hb := (theorem_P051L053 S hS).1
  intro he
  linarith
abbrev HarmonicRearrangementReallyChangesTheLimit := theorem_P052L079

theorem theorem_P052L116 :
    HasSum (fun n : ℕ => (-1/2:ℝ)^(TwoPositiveOneNegativePermutation n)) (2/3) :=
  TwoPositiveOneNegativePermutation.hasSum_iff.mpr theorem_P052L084
abbrev GeometricRearrangementPreservesItsSum := theorem_P052L116

set_option maxRecDepth 4096 in
theorem theorem_P053L005 :
    |(∑ n ∈ Finset.range 30, (-1/2:ℝ)^(TwoPositiveOneNegativePermutation n)) -
      666667/1000000| < 1/2000000 := by
  norm_num [TwoPositiveOneNegativePermutation,TwoPositiveOneNegativeIndex,Finset.sum_range_succ]
abbrev ThirtyRearrangedGeometricTermsRoundToDisplayedValue := theorem_P053L005

end Abbott.UnderstandingAnalysis.Chapter02
