import Tao.Analysis2.Chapter05.FiniteFourierInversion

/-! PDF 117–118. Expand a squared character sum as a product with
its conjugate. Passing from N to N+1 adds the next row and column
of the product, one term at each frequency from -N to N. The same
recurrence counts the triangular multiplicities in the weighted sum. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open scoped ComplexConjugate

def characterSum (N : ℕ) (x : ℝ) := ∑ k ∈ Finset.range N, character k x

def triangularSum (N : ℕ) (x : ℝ) :=
  ∑ n ∈ frequencyBand N, ((N:ℂ) - n.natAbs) * character n x

theorem triangularStep (N : ℕ) (x : ℝ) :
    triangularSum (N+1) x =
      triangularSum N x + ∑ n ∈ frequencyBand N, character n x := by
  unfold triangularSum
  rw [← Finset.sum_add_distrib]
  have he (n : ℤ) (hn : n ∈ frequencyBand (N+1)) (hm : n ∉ frequencyBand N) :
      (↑(N+1 : ℕ) - (n.natAbs:ℂ)) * character n x = 0 := by
    rw [inFrequencyBand] at hn hm
    rw [show n.natAbs = N+1 by omega,sub_self,zero_mul]
  rw [← Finset.sum_subset (bandMonotone (Nat.le_succ N)) he]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  ring

theorem negativeCross (N : ℕ) (x : ℝ) :
    characterSum N x * conj (character N x) =
      ∑ n ∈ Finset.Ico (-(N:ℤ)) 0, character n x := by
  rw [characterSum,Finset.sum_mul]
  apply Finset.sum_bij (fun (k : ℕ) _ => (k:ℤ)-N)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  · intro k _ j _ he
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n+N).toNat,Finset.mem_range.mpr (by omega),?_⟩
    omega
  · intro k _
    exact characterProductConjugate ..

theorem positiveCross (N : ℕ) (x : ℝ) :
    character N x * conj (characterSum N x) =
      ∑ n ∈ Finset.Ioc (0:ℤ) N, character n x := by
  rw [characterSum,map_sum,Finset.mul_sum]
  apply Finset.sum_bij (fun (k : ℕ) _ => (N:ℤ)-k)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ioc]
    omega
  · intro k _ j _ he
    omega
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    refine ⟨((N:ℤ)-n).toNat,Finset.mem_range.mpr (by omega),?_⟩
    omega
  · intro k _
    exact characterProductConjugate ..

theorem bandCross (N : ℕ) (x : ℝ) :
    ∑ n ∈ frequencyBand N, character n x =
      characterSum N x * conj (character N x) +
      character N x * conj (characterSum N x) + 1 := by
  let A := Finset.Ico (-(N:ℤ)) 0
  let B := Finset.Ioc (0:ℤ) N
  have hu : frequencyBand N = insert 0 (A ∪ B) := by
    ext n
    simp only [inFrequencyBand,A,B,Finset.mem_insert,Finset.mem_union,Finset.mem_Ico,Finset.mem_Ioc]
    omega
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_Ico.mp ha).2.not_ge (Finset.mem_Ioc.mp hb).1.le
  have hz : 0 ∉ A ∪ B := by simp [A,B]
  rw [hu,Finset.sum_insert hz,Finset.sum_union hd,negativeCross,positiveCross,characterZero,
    Pi.one_apply,add_comm]

theorem countCharacterPairs (N : ℕ) (x : ℝ) :
    triangularSum N x = characterSum N x * conj (characterSum N x) := by
  induction N with
  | zero => simp [triangularSum,frequencyBand,characterSum]
  | succ N ih =>
    have hc : characterSum (N+1) x = characterSum N x + character N x := by
      rw [characterSum,Finset.sum_range_succ]
      rfl
    have h₁ : character N x * conj (character N x) = 1 := by
      rw [characterProductConjugate,sub_self,characterZero,Pi.one_apply]
    rw [triangularStep,ih,bandCross,hc,map_add,← h₁]
    ring

end

end Tao.Analysis2.Chapter05
