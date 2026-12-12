import Abbott.UnderstandingAnalysis.Chapter02.SeriesMinimum
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Abbott.UnderstandingAnalysis.Chapter02

def SparseCutoff : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^(k+1)*SparseCutoff k

theorem SparseCutoffPositive (k : ℕ) : 0<SparseCutoff k := by
  induction k with
  | zero => norm_num [SparseCutoff]
  | succ k ih => simp only [SparseCutoff]; positivity

theorem SparseCutoffStrictMono : StrictMono SparseCutoff := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hp : 1<2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hh := Nat.mul_lt_mul_of_pos_right hp (SparseCutoffPositive k)
  simpa only [one_mul,SparseCutoff] using hh

theorem SparseCutoffGeometricLower (k : ℕ) : 2^k≤SparseCutoff k := by
  induction k with
  | zero => simp [SparseCutoff]
  | succ k ih =>
    have hp : 2≤2^(k+1) := by simpa using Nat.pow_le_pow_right (by norm_num : 1≤2) (show 1≤k+1 by omega)
    simpa only [SparseCutoff,pow_succ,mul_comm] using Nat.mul_le_mul hp ih

noncomputable def SparseStep (k n : ℕ) : ℝ := if n<SparseCutoff k then 1/(SparseCutoff k:ℝ) else 0

theorem SparseStepNonnegative (k n : ℕ) : 0≤SparseStep k n := by unfold SparseStep; split_ifs <;> positivity

theorem SparseStepAntitone (k : ℕ) : Antitone (SparseStep k) := by
  intro m n hmn
  unfold SparseStep
  split_ifs <;> first | rfl | positivity | omega

theorem FiniteConstantHasSum (M : ℕ) (c : ℝ) :
    HasSum (fun n : ℕ => if n<M then c else 0) ((M:ℝ)*c) := by
  have he : (∑ n ∈ Finset.range M,if n<M then c else 0)=(M:ℝ)*c := by
    rw [Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn))]
    simp
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  simp only [Finset.mem_range] at hn
  simp [hn]

theorem SparseStepHasSum (k : ℕ) : HasSum (SparseStep k) 1 := by
  have hh := FiniteConstantHasSum (SparseCutoff k) (1/(SparseCutoff k:ℝ))
  have hp : (SparseCutoff k:ℝ)≠0 := by exact_mod_cast (SparseCutoffPositive k).ne'
  convert hh using 1
  · rfl
  · exact (mul_one_div_cancel hp).symm

theorem SparseWeightsSummable : Summable (fun k : ℕ => 1/(SparseCutoff k:ℝ)) := by
  have hg : Summable (fun k : ℕ => 1/(2:ℝ)^k) := by
    simpa only [one_div,inv_pow] using summable_geometric_of_abs_lt_one (by norm_num : |(2:ℝ)⁻¹|<1)
  apply hg.of_nonneg_of_le (fun k => by positivity)
  intro k
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast SparseCutoffGeometricLower k)

theorem SparseStepsSummable (n : ℕ) : Summable (fun k => SparseStep k n) := by
  apply SparseWeightsSummable.of_nonneg_of_le (fun k => SparseStepNonnegative k n)
  intro k
  unfold SparseStep
  split_ifs <;> first | rfl | positivity

noncomputable def SparseParitySeries (q n : ℕ) : ℝ := ∑' k : ℕ,SparseStep (2*k+q) n

theorem SparseParitySummable (q n : ℕ) : Summable (fun k => SparseStep (2*k+q) n) :=
  (SparseStepsSummable n).comp_injective (by intro i j h; dsimp at h; omega)

theorem SparseParityAntitone (q : ℕ) : Antitone (SparseParitySeries q) := by
  intro m n hmn
  exact Summable.tsum_le_tsum (fun k => SparseStepAntitone (2*k+q) hmn)
    (SparseParitySummable q n) (SparseParitySummable q m)

theorem SparseParityPositive (q n : ℕ) : 0<SparseParitySeries q n := by
  have hk : n<SparseCutoff (2*(n+1)+q) := by
    have hh := SparseCutoffStrictMono.id_le (2*(n+1)+q)
    change 2*(n+1)+q≤SparseCutoff (2*(n+1)+q) at hh
    omega
  have ht : 0<SparseStep (2*(n+1)+q) n := by
    rw [SparseStep,if_pos hk]
    exact one_div_pos.mpr (by exact_mod_cast SparseCutoffPositive _)
  exact ht.trans_le ((SparseParitySummable q n).le_tsum (n+1) (fun k _ => SparseStepNonnegative _ _))

theorem SparseParityNotSummable (q : ℕ) : ¬ Summable (SparseParitySeries q) := by
  intro h
  have hj : Summable (fun p : ℕ×ℕ => SparseStep (2*p.2+q) p.1) :=
    (summable_prod_of_nonneg (fun p => SparseStepNonnegative _ _)).2 ⟨SparseParitySummable q,h⟩
  have hh := hj.prod_symm.prod
  have he : (fun k : ℕ => ∑' n,SparseStep (2*k+q) n)=fun _ : ℕ => (1:ℝ) :=
    funext (fun k => (SparseStepHasSum (2*k+q)).tsum_eq)
  change Summable (fun k : ℕ => ∑' n,SparseStep (2*k+q) n) at hh
  rw [he] at hh
  haveI : Finite ℕ := Finite.of_summable_const (by norm_num : (0:ℝ)<1) hh
  exact not_finite ℕ

noncomputable def SparseOverlap (j n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j,if n<SparseCutoff i then 1/(SparseCutoff j:ℝ) else 0

theorem SparseOverlapNonnegative (j n : ℕ) : 0≤SparseOverlap j n := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> positivity

theorem SparseOverlapHasSum (j : ℕ) : HasSum (SparseOverlap j)
    (∑ i ∈ Finset.range j,(SparseCutoff i:ℝ)/(SparseCutoff j:ℝ)) := by
  have hh := hasSum_sum (s := Finset.range j) (fun i _ => FiniteConstantHasSum (SparseCutoff i) (1/(SparseCutoff j:ℝ)))
  convert hh using 1
  · rfl
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem SparseCutoffRatioBound (i j : ℕ) (hij : i<j) :
    (SparseCutoff i:ℝ)/(SparseCutoff j:ℝ)≤1/(2:ℝ)^j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have hi : i≤j := by omega
  have hle : (SparseCutoff i:ℝ)≤(SparseCutoff j:ℝ) := by exact_mod_cast SparseCutoffStrictMono.monotone hi
  have hp : (0:ℝ)<(SparseCutoff j:ℝ) := by exact_mod_cast SparseCutoffPositive j
  simp only [SparseCutoff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.succ_eq_add_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [show (0:ℝ)<2^(j+1) by positivity]

theorem SparseOverlapTotalsSummable : Summable
    (fun j : ℕ => ∑ i ∈ Finset.range j,(SparseCutoff i:ℝ)/(SparseCutoff j:ℝ)) := by
  have hg : Summable (fun j : ℕ => (j:ℝ)/(2:ℝ)^j) := by
    simpa only [pow_one,one_div_pow,div_eq_mul_inv,inv_pow] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2:ℝ)⁻¹‖<1)
  apply hg.of_nonneg_of_le (fun j => Finset.sum_nonneg (fun i _ => by positivity))
  intro j
  have hh := Finset.sum_le_sum (fun i hi => SparseCutoffRatioBound i j (Finset.mem_range.mp hi))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div] using hh

theorem SparseOverlapJointSummable : Summable (fun p : ℕ×ℕ => SparseOverlap p.1 p.2) := by
  apply (summable_prod_of_nonneg (fun p => SparseOverlapNonnegative _ _)).2
  refine ⟨fun j => (SparseOverlapHasSum j).summable,?_⟩
  simpa only [(SparseOverlapHasSum _).tsum_eq] using SparseOverlapTotalsSummable

theorem SparseMinimumBound (n : ℕ) :
    min (SparseParitySeries 0 n) (SparseParitySeries 1 n)≤∑' j,SparseOverlap j n := by
  have hex : ∃ k,n<SparseCutoff k := by
    refine ⟨n+1,?_⟩
    have hh := SparseCutoffStrictMono.id_le (n+1)
    change n+1≤SparseCutoff (n+1) at hh
    omega
  let k := Nat.find hex
  have hk : n<SparseCutoff k := Nat.find_spec hex
  have hrow : Summable (fun j => SparseOverlap j n) := SparseOverlapJointSummable.prod_symm.prod_factor n
  have hparity (q : ℕ) (hq : q<2) (hne : k%2≠q) : SparseParitySeries q n≤∑' j,SparseOverlap j n := by
    have hi : Function.Injective (fun j : ℕ => 2*j+q) := by intro i j h; dsimp at h; omega
    have hterm (j : ℕ) : SparseStep (2*j+q) n≤SparseOverlap (2*j+q) n := by
      by_cases hj : n<SparseCutoff (2*j+q)
      · have hkj : k<2*j+q := by
          have hle : k≤2*j+q := Nat.find_min' hex hj
          omega
        have hh := Finset.single_le_sum (f := fun i : ℕ => if n<SparseCutoff i then 1/(SparseCutoff (2*j+q):ℝ) else 0)
          (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hkj)
        simpa only [SparseStep,if_pos hj,if_pos hk,SparseOverlap] using hh
      · rw [SparseStep,if_neg hj]
        exact SparseOverlapNonnegative _ _
    exact (Summable.tsum_le_tsum hterm (SparseParitySummable q n) (hrow.comp_injective hi)).trans
      (tsum_comp_le_tsum_of_inj hrow (fun j => SparseOverlapNonnegative j n) hi)
  by_cases h0 : k%2=0
  · exact (min_le_right _ _).trans (hparity 1 (by omega) (by omega))
  · exact (min_le_left _ _).trans (hparity 0 (by omega) h0)

theorem SparseMinimumSummable : Summable (fun n => min (SparseParitySeries 0 n) (SparseParitySeries 1 n)) := by
  have hh : Summable (fun n => ∑' j,SparseOverlap j n) := SparseOverlapJointSummable.prod_symm.prod
  exact hh.of_nonneg_of_le (fun n => le_min (SparseParityPositive 0 n).le (SparseParityPositive 1 n).le) SparseMinimumBound

theorem exercise_2_7_11_ii : ∃ a b : ℕ+ → ℝ,
    (∀ n,0<a n ∧ 0<b n) ∧ Antitone a ∧ Antitone b ∧
    ¬ ConvergentSeries a ∧ ¬ ConvergentSeries b ∧ ConvergentSeries (fun n => min (a n) (b n)) := by
  let a := fun n : ℕ+ => SparseParitySeries 0 n.natPred
  let b := fun n : ℕ+ => SparseParitySeries 1 n.natPred
  have hdiv (q : ℕ) : ¬ ConvergentSeries (fun n : ℕ+ => SparseParitySeries q n.natPred) := by
    intro h
    have hs := (NonnegativeSeriesSummable _ (fun n => (SparseParityPositive q n.natPred).le)).1 h
    exact SparseParityNotSummable q ((Equiv.summable_iff (f := SparseParitySeries q) Equiv.pnatEquivNat).1 hs)
  refine ⟨a,b,fun n => ⟨SparseParityPositive _ _,SparseParityPositive _ _⟩,
    (SparseParityAntitone 0).comp_monotone OrderIso.pnatIsoNat.monotone,
    (SparseParityAntitone 1).comp_monotone OrderIso.pnatIsoNat.monotone,hdiv 0,hdiv 1,?_⟩
  exact SummableConvergentSeries _ ((Equiv.summable_iff
    (f := fun n => min (SparseParitySeries 0 n) (SparseParitySeries 1 n)) Equiv.pnatEquivNat).2 SparseMinimumSummable)
abbrev PositiveDecreasingDivergentSeriesWithSummableMinimum := exercise_2_7_11_ii

end Abbott.UnderstandingAnalysis.Chapter02
