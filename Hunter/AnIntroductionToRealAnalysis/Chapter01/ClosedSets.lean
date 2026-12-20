import Hunter.AnIntroductionToRealAnalysis.Chapter01.Sequences
import Hunter.AnIntroductionToRealAnalysis.Chapter01.Neighborhoods
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter01

open Set Filter Topology

theorem definition_1_23 (s : Set ℝ) : IsClosed s ↔ IsOpen sᶜ := isOpen_compl_iff.symm
abbrev ComplementOpenness := definition_1_23

abbrev definition_1_24 (s : Set ℝ) := IsSeqClosed s
abbrev SequentialClosureProperty := definition_1_24

theorem p009_l26 (s : Set ℝ) : IsClosed s ↔ SequentialClosureProperty s :=
  isSeqClosed_iff_isClosed.symm

abbrev ClosedBySequences := p009_l26

theorem p009_l34 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (hle : ∀ n, u n ≤ v n) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu hv hle

abbrev OrderAtTheLimit := @p009_l34

theorem example_1_25 :
    (Icc (0 : ℝ) 1)ᶜ = Iio 0 ∪ Ioi 1 ∧ IsOpen (Iio (0 : ℝ) ∪ Ioi 1) ∧
    IsClosed (Icc (0 : ℝ) 1) ∧ IsSeqClosed (Icc (0 : ℝ) 1) := by
  refine ⟨?_, isOpen_Iio.union isOpen_Ioi, isClosed_Icc, ?_⟩
  · ext x
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  · intro u a hm ht
    exact ⟨p009_l34 tendsto_const_nhds ht (fun n => (hm n).1),
      p009_l34 ht tendsto_const_nhds (fun n => (hm n).2)⟩

abbrev ClosedUnitInterval := example_1_25

theorem p009_l38 (a b : ℝ) : IsClosed (Icc a b) ∧ IsClosed (Ici a) ∧ IsClosed (Iic b) :=
  ⟨isClosed_Icc, isClosed_Ici, isClosed_Iic⟩

abbrev ClosedIntervalsAndRays := p009_l38

theorem p009_l40 {ι κ : Type*} [Finite κ] (F : ι → Set ℝ) (G : κ → Set ℝ)
    (hf : ∀ i, IsClosed (F i)) (hg : ∀ j, IsClosed (G j)) :
    IsClosed (⋂ i, F i) ∧ IsClosed (⋃ j, G j) :=
  ⟨isClosed_iInter hf, isClosed_iUnion_of_finite hg⟩

abbrev ClosedFamilyOperations := @p009_l40

def inset (i : ℕ) := Icc (reciprocal i) (1 - reciprocal i)

theorem example_1_26 :
    (∀ i, IsClosed (inset i)) ∧ (⋃ i, inset i) = Ioo (0 : ℝ) 1 ∧
      IsOpen (⋃ i, inset i) ∧ ¬ IsClosed (⋃ i, inset i) := by
  have e : (⋃ i, inset i) = Ioo (0 : ℝ) 1 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hl, hr⟩
      exact ⟨(reciprocal_pos i).trans_le hl, hr.trans_lt (sub_lt_self _ (reciprocal_pos i))⟩
    · rintro ⟨hl, hr⟩
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min hl (sub_pos.mpr hr))
      have h : reciprocal i < min x (1 - x) := hi
      exact ⟨i, (lt_min_iff.mp h).1.le, by linarith [(lt_min_iff.mp h).2]⟩
  exact ⟨fun _ => isClosed_Icc, e, by rw [e]; exact isOpen_Ioo,
    by rw [e, isClosed_Ioo_iff]; norm_num⟩

abbrev ExhaustionByClosedIntervals := example_1_26

theorem p010_l03 (s : Set ℝ) : IsClopen s ↔ s = ∅ ∨ s = univ := isClopen_iff
abbrev RealClopenSets := p010_l03

theorem example_1_27 :
    Ioc (0 : ℝ) 1 ∉ 𝓝 (1 : ℝ) ∧ ¬ IsOpen (Ioc (0 : ℝ) 1) ∧
    (∀ i, reciprocal i ∈ Ioc (0 : ℝ) 1) ∧ Tendsto reciprocal atTop (𝓝 0) ∧
    (0 : ℝ) ∉ Ioc 0 1 ∧ ¬ IsClosed (Ioc (0 : ℝ) 1) := by
  have h : Ioc (0 : ℝ) 1 ∉ 𝓝 (1 : ℝ) := by
    rw [← mem_interior_iff_mem_nhds, interior_Ioc]
    simp
  have hm : ∀ i, reciprocal i ∈ Ioc (0 : ℝ) 1 :=
    fun i => ⟨reciprocal_pos i, reciprocal_le_one i⟩
  have hz : (0 : ℝ) ∉ Ioc 0 1 := by simp
  exact ⟨h, fun ho => h (ho.mem_nhds ⟨zero_lt_one, le_rfl⟩), hm, reciprocal_tendsto, hz,
    fun hc => hz (hc.isSeqClosed hm reciprocal_tendsto)⟩

abbrev HalfOpenNeither := example_1_27

end Hunter.AnIntroductionToRealAnalysis.Chapter01
