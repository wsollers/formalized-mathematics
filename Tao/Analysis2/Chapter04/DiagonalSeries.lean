import Tao.Analysis2.Chapter04.ProductArray

/-! Theorem 4.4.1, second interchange (PDF 91–92). In the column
indexed by m put n' = n + m. Fill the new initial segment with zero.
After the second use of Fubini, each inner sum is finite. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03

variable {u v : ℕ → ℝ} {U V : ℝ}

def remark_4_4_2 (u v : ℕ → ℝ) (n : ℕ) :=
  ∑ m ∈ Finset.range (n+1), u m * v (n-m)

abbrev sequenceConvolution := remark_4_4_2

def diagonalArray (u v : ℕ → ℝ) (p : ℕ × ℕ) :=
  if p.1 ≤ p.2 then u p.1 * v (p.2-p.1) else 0

theorem diagonalTail (u v : ℕ → ℝ) (m n : ℕ) :
    diagonalArray u v (m,n+m) = productArray u v (n,m) := by
  simp [diagonalArray,productArray]

theorem diagonalRowSummable (hv : Summable v) (u : ℕ → ℝ) (m : ℕ) :
    Summable (fun n => diagonalArray u v (m,n)) := by
  rw [← summable_nat_add_iff m]
  simp only [diagonalTail,productArray]
  exact hv.mul_left _

theorem p091_l48 (hv : Summable v) (u : ℕ → ℝ) (m : ℕ) :
    (∑' n, diagonalArray u v (m,n)) = ∑' n, productArray u v (n,m) := by
  rw [← (diagonalRowSummable hv u m).sum_add_tsum_nat_add m]
  have he : (∑ n ∈ Finset.range m, diagonalArray u v (m,n)) = 0 :=
    Finset.sum_eq_zero (fun n hn => if_neg (not_le.mpr (Finset.mem_range.mp hn)))
  simp only [he,zero_add,diagonalTail]

abbrev ZeroExtendedDiagonalShift := @p091_l48

theorem diagonalArraySummable (hu : Summable u) (hv : Summable v) :
    Summable (diagonalArray u v) := by
  rw [← summable_abs_iff]
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    ⟨fun m => (diagonalRowSummable hv u m).abs,?_⟩
  apply (p090_l52 hu hv).prod_symm.abs.prod.congr
  intro m
  simp only [Prod.swap_prod_mk]
  rw [← (diagonalRowSummable hv u m).abs.sum_add_tsum_nat_add m]
  have he : (∑ n ∈ Finset.range m, |diagonalArray u v (m,n)|) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [diagonalArray,not_le.mpr (Finset.mem_range.mp hn)]
  simp only [he,zero_add,diagonalTail]

theorem p092_l22 (u v : ℕ → ℝ) (n : ℕ) :
    (∑' m, diagonalArray u v (m,n)) = sequenceConvolution u v n := by
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun m hm => by
    rw [Finset.mem_range] at hm
    exact if_neg (show ¬m ≤ n by omega))]
  exact Finset.sum_congr rfl fun m hm => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hm))

abbrev DiagonalHasFiniteSupport := p092_l22

theorem p091_l66 (hu : AbsolutelyConvergentNumericalSeries u)
    (hv : AbsolutelyConvergentNumericalSeries v)
    (hs : NumericalSeriesSumsTo u U) (ht : NumericalSeriesSumsTo v V) :
    AbsolutelyConvergentNumericalSeries (sequenceConvolution u v) ∧
    NumericalSeriesSumsTo (sequenceConvolution u v) (U*V) := by
  have first := summableOfAbsoluteSeries hu
  have second := summableOfAbsoluteSeries hv
  -- Shifting a column by m and inserting m zeros leaves its sum unchanged.
  have rows : NumericalSeriesSumsTo (fun m => ∑' n, diagonalArray u v (m,n)) (U*V) := by
    simp only [p091_l48 second]
    exact p091_l38 first second hs ht
  -- In the new order only 0 ≤ m ≤ n contributes to the term of degree n.
  have columns := orderedSumByColumns (diagonalArraySummable first second) rows
  simpa only [p092_l22] using columns

abbrev ProductByDiagonals := @p091_l66

end

end Tao.Analysis2.Chapter04
