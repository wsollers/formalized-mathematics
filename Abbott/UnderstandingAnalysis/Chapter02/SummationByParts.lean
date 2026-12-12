import Abbott.UnderstandingAnalysis.Chapter02.SeriesAlgebra
import Abbott.UnderstandingAnalysis.Chapter02.Exercises23A

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def NatPartialSum (a : ℕ+ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n,a k.succPNat

theorem SummationByPartsPrefix (x y : ℕ+ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n,x k.succPNat*y k.succPNat)=
      NatPartialSum x n*y n.succPNat+
      ∑ k ∈ Finset.range n,NatPartialSum x (k+1)*(y k.succPNat-y (k+1).succPNat) := by
  induction n with
  | zero => simp [NatPartialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
    have hs : NatPartialSum x (n+1)=NatPartialSum x n+x n.succPNat := Finset.sum_range_succ _ _
    rw [hs]
    ring

theorem exercise_2_7_12 (x y : ℕ+ → ℝ) (m n : ℕ+) (hmn : m ≤ n) :
    (∑ k ∈ Finset.Ico m.natPred (n:ℕ),x k.succPNat*y k.succPNat)=
      NatPartialSum x n*y (n+1)-NatPartialSum x m.natPred*y m+
      ∑ k ∈ Finset.Ico m.natPred (n:ℕ),NatPartialSum x (k+1)*(y k.succPNat-y (k+1).succPNat) := by
  have hle : m.natPred≤(n:ℕ) := by have hh : (m:ℕ)≤n := hmn; change (m:ℕ)-1≤(n:ℕ); omega
  rw [Finset.sum_Ico_eq_sub _ hle,Finset.sum_Ico_eq_sub _ hle,
    SummationByPartsPrefix,SummationByPartsPrefix]
  have hn : (n:ℕ).succPNat=n+1 := Subtype.ext (by change (n:ℕ)+1=(n:ℕ)+1; rfl)
  rw [hn,PNat.succPNat_natPred]
  ring
abbrev SummationByPartsOnAnInterval := exercise_2_7_12

theorem exercise_2_7_13_a (x y : ℕ+ → ℝ) (n : ℕ+) :
    PositivePartialSum (fun k => x k*y k) n=PositivePartialSum x n*y (n+1)+
      PositivePartialSum (fun k => PositivePartialSum x k*(y k-y (k+1))) n := by
  have hs := SummationByPartsPrefix x y (n:ℕ)
  have hn : (n:ℕ).succPNat=n+1 := Subtype.ext (by change (n:ℕ)+1=(n:ℕ)+1; rfl)
  have hk (k : ℕ) : (k+1).succPNat=k.succPNat+1 := Subtype.ext (by change (k+1)+1=k+1+1; rfl)
  simpa only [PositivePartialSum,NatPartialSum,hn,hk,Nat.succPNat_coe] using hs
abbrev SummationByPartsForSeriesPartialSums := exercise_2_7_13_a

theorem AntitoneNonnegativeConverges (y : ℕ+ → ℝ) (hy : Antitone y) (hn : ∀ n,0 ≤ y n) :
    ∃ L, Tendsto y atTop (𝓝 L) := by
  apply theorem_2_4_2 y (Or.inr hy)
  apply (definition_2_3_1 y).2
  refine ⟨y 1+1,by linarith [hn 1],fun n => ?_⟩
  rw [abs_of_nonneg (hn n)]
  have hh := hy (show (1:ℕ+)≤n from n.pos)
  linarith

theorem AntitoneDifferencesSummable (y : ℕ+ → ℝ) (hy : Antitone y) (hn : ∀ n,0 ≤ y n) :
    ConvergentSeries (fun n => y n-y (n+1)) := by
  obtain ⟨L,hL⟩ := AntitoneNonnegativeConverges y hy hn
  have hs : ∀ n : ℕ, (∑ k ∈ Finset.range n,(y k.succPNat-y (k.succPNat+1)))=y 1-y n.succPNat := by
    intro n
    induction n with
    | zero => change (0 : ℝ)=y 1-y 1; ring
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      have he : n.succPNat+1=(n+1).succPNat := Subtype.ext (by change n+1+1=(n+1)+1; rfl)
      rw [he]
      ring
  have ht := (tendsto_const_nhds (x := y 1)).sub (hL.comp (PositiveIndexTendsto (fun n => n+1)
    (fun n => by change (n:ℕ)≤(n:ℕ)+1; omega)))
  refine ⟨y 1-L,?_⟩
  have he : PositivePartialSum (fun n => y n-y (n+1))=fun n => y 1-y (n+1) := by
    funext n
    have hn' : (n:ℕ).succPNat=n+1 := Subtype.ext (by change (n:ℕ)+1=(n:ℕ)+1; rfl)
    simpa only [PositivePartialSum,hn'] using hs (n:ℕ)
  change Tendsto (PositivePartialSum _) atTop (𝓝 (y 1-L))
  rw [he]
  exact ht

theorem SummationCorrectionAbsolute (s y : ℕ+ → ℝ) (hs : BoundedSequence s)
    (hy : Antitone y) (hn : ∀ n,0 ≤ y n) :
    AbsolutelyConvergentSeries (fun k => s k*(y k-y (k+1))) := by
  have hd : AbsolutelyConvergentSeries (fun k => y k-y (k+1)) :=
    theorem_P087L006 _ (AntitoneDifferencesSummable y hy hn) 1 (fun n _ =>
      sub_nonneg.mpr (hy (by change (n:ℕ)≤(n:ℕ)+1; omega)))
  have hh := AbsoluteSeriesTimesBounded _ s hd hs
  simpa only [mul_comm] using hh

theorem exercise_2_7_13_b (x y : ℕ+ → ℝ) (hx : ConvergentSeries x)
    (hy : Antitone y) (hn : ∀ n,0 ≤ y n) :
    AbsolutelyConvergentSeries (fun k => PositivePartialSum x k*(y k-y (k+1))) ∧
    ConvergentSeries (fun k => x k*y k) := by
  obtain ⟨A,hA⟩ := hx
  have hcorr := SummationCorrectionAbsolute (PositivePartialSum x) y (theorem_2_3_2 _ A hA) hy hn
  refine ⟨hcorr,?_⟩
  obtain ⟨B,hB⟩ := AntitoneNonnegativeConverges y hy hn
  obtain ⟨C,hC⟩ := theorem_2_7_6 _ hcorr
  have hshift := hB.comp (PositiveIndexTendsto (fun n => n+1)
    (fun n => by change (n:ℕ)≤(n:ℕ)+1; omega))
  refine ⟨A*B+C,?_⟩
  have he : PositivePartialSum (fun k => x k*y k)=fun n => PositivePartialSum x n*y (n+1)+
      PositivePartialSum (fun k => PositivePartialSum x k*(y k-y (k+1))) n :=
    funext (exercise_2_7_13_a x y)
  change Tendsto (PositivePartialSum _) atTop (𝓝 (A*B+C))
  rw [he]
  exact (hA.mul hshift).add hC
abbrev AbelsTestWithAbsoluteSummationCorrection := exercise_2_7_13_b

theorem exercise_2_7_14_a (x y : ℕ+ → ℝ) (hx : BoundedSequence (PositivePartialSum x))
    (hy : Antitone y) (hn : ∀ n,0 ≤ y n) (h0 : Tendsto y atTop (𝓝 0)) :
    ConvergentSeries (fun k => x k*y k) := by
  have hcorr := SummationCorrectionAbsolute (PositivePartialSum x) y hx hy hn
  obtain ⟨C,hC⟩ := theorem_2_7_6 _ hcorr
  have hshift := h0.comp (PositiveIndexTendsto (fun n => n+1)
    (fun n => by change (n:ℕ)≤(n:ℕ)+1; omega))
  have hprod := exercise_2_3_9_a _ _ hx hshift
  refine ⟨C,?_⟩
  have he : PositivePartialSum (fun k => x k*y k)=fun n => PositivePartialSum x n*y (n+1)+
      PositivePartialSum (fun k => PositivePartialSum x k*(y k-y (k+1))) n :=
    funext (exercise_2_7_13_a x y)
  change Tendsto (PositivePartialSum _) atTop (𝓝 C)
  rw [he]
  convert hprod.add hC using 1 <;> first | rfl | simp only [zero_add]
abbrev DirichletsTestViaSummationByParts := exercise_2_7_14_a

theorem exercise_2_7_14_b (a : ℕ+ → ℝ) (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    ConvergentSeries (AlternatingTerm a) := by
  apply exercise_2_7_14_a (fun n => (-1:ℝ)^((n:ℕ)+1)) a _ ha (theorem_P086L047 a ha h0) h0
  apply (definition_2_3_1 _).2
  refine ⟨1,by norm_num,fun n => ?_⟩
  have he : PositivePartialSum (fun n : ℕ+ => (-1:ℝ)^((n:ℕ)+1)) n=
      ∑ k ∈ Finset.range (n:ℕ),(-1:ℝ)^k := by
    simp [PositivePartialSum,Nat.succPNat_coe,pow_add]
  rw [he]
  simpa only [Real.norm_eq_abs] using norm_sum_neg_one_pow_le (n:ℕ)
abbrev AlternatingSeriesTestAsDirichletSpecialCase := exercise_2_7_14_b

end Abbott.UnderstandingAnalysis.Chapter02
