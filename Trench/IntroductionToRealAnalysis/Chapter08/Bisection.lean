import Trench.IntroductionToRealAnalysis.Chapter08.Completeness

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Filter Topology
open scoped Classical

def bracket (s : Set ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 =>
    let z := bracket s a b n
    let m := (z.1+z.2)/2
    if ∃ t ∈ s, m ≤ t then (m,z.2) else (z.1,m)

theorem p539_l03 {s : Set ℝ} {a b : ℝ} (ha : a ∈ s) (hb : b ∈ upperBounds s) :
    let z := bracket s a b
    Monotone (fun n => (z n).1) ∧ Antitone (fun n => (z n).2) ∧
    ∀ n, (∃ t ∈ s, (z n).1 ≤ t) ∧ (z n).2 ∈ upperBounds s ∧
      (z n).2-(z n).1 = (1/2:ℝ)^n*(b-a) := by
  let z := bracket s a b
  have k (n : ℕ) : (∃ t ∈ s, (z n).1 ≤ t) ∧ (z n).2 ∈ upperBounds s ∧
      (z n).2-(z n).1 = (1/2:ℝ)^n*(b-a) := by
    induction n with
    | zero => exact ⟨⟨a,ha,le_rfl⟩,hb,by simp [z,bracket]⟩
    | succ n ih =>
      obtain ⟨l,u,w⟩ := ih
      unfold z at *
      rw [bracket,pow_succ]
      dsimp only
      split
      · next h => exact ⟨h,u,by dsimp; linarith⟩
      · next h =>
        refine ⟨l,?_,by dsimp; linarith⟩
        exact fun t ht => le_of_not_ge fun e => h ⟨t,ht,e⟩
  have step (n : ℕ) : (z n).1 ≤ (z (n+1)).1 ∧ (z (n+1)).2 ≤ (z n).2 := by
    obtain ⟨⟨t,ht,lt⟩,u,_⟩ := k n
    have l := lt.trans (u ht)
    unfold z at *
    rw [bracket s a b (n+1)]
    dsimp only
    split <;> constructor <;> dsimp <;> linarith
  exact ⟨monotone_nat_of_le_succ fun n => (step n).1,
    antitone_nat_of_succ_le fun n => (step n).2,k⟩
abbrev NestedBisectionBounds := @p539_l03

theorem p538_l05 (complete : ∀ u : ℕ → ℝ, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x))
    {s : Set ℝ} (ne : s.Nonempty) (bd : BddAbove s) : ∃ x, IsLUB s x := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb⟩ := bd
  let z := bracket s a b
  let l n := (z n).1
  let u n := (z n).2
  obtain ⟨hl,hu,k⟩ := p539_l03 ha hb
  have lu (n : ℕ) : l n ≤ u n := by
    obtain ⟨t,h,e⟩ := (k n).1
    exact e.trans ((k n).2.1 h)
  have gap : Tendsto (fun n => u n-l n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1:ℝ)/2<1)).mul_const (b-a)
    rw [zero_mul] at h
    exact h.congr fun n => (k n).2.2.symm
  have c : CauchySeq l := by
    apply Metric.cauchySeq_iff.mpr
    intro ε e
    obtain ⟨n,hn⟩ := (gap.eventually (gt_mem_nhds e)).exists
    change u n - l n < ε at hn
    refine ⟨n,fun i hi j hj => ?_⟩
    rw [Real.dist_eq,abs_lt]
    have q (r : ℕ) (hr : n ≤ r) : l n ≤ l r ∧ l r ≤ u n :=
      ⟨hl hr,(lu r).trans (hu hr)⟩
    constructor <;> linarith [(q i hi).1,(q i hi).2,(q j hj).1,(q j hj).2]
  obtain ⟨x,hx⟩ := complete l c
  have ux : Tendsto u atTop (𝓝 x) := by simpa using gap.add hx
  refine ⟨x,fun t ht => ge_of_tendsto ux (Eventually.of_forall fun n => (k n).2.1 ht),
    fun y hy => le_of_tendsto hx (Eventually.of_forall fun n => ?_)⟩
  obtain ⟨t,ht,e⟩ := (k n).1
  exact e.trans (hy ht)
abbrev SupremumFromCauchyCompleteness := p538_l05

theorem p539_l06_counterexample :
    ∃ l u : ℕ → ℝ, Monotone l ∧ Antitone u ∧
      (∀ n, l n ∈ ({0} : Set ℝ) ∧ u n ∈ upperBounds ({0} : Set ℝ) ∧
        u n-l n ≤ 2^n*(u 0-l 0)) ∧
      ¬ ∃ x, Tendsto l atTop (𝓝 x) ∧ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun _ => 0,fun _ => 1,monotone_const,antitone_const,fun n => ?_,?_⟩
  · simp [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  rintro ⟨x,h,k⟩
  exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds h).trans
    (tendsto_nhds_unique k tendsto_const_nhds))
abbrev GrowingWidthBoundInsufficient := p539_l06_counterexample

end Trench.IntroductionToRealAnalysis.Chapter08
