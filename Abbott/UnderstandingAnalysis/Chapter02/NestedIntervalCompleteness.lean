import Abbott.UnderstandingAnalysis.Chapter02.Subsequences

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def NestedIntervalPrinciple : Prop := ∀ a b : ℕ+ → ℝ,
  Monotone a → Antitone b → (∀ n, a n ≤ b n) → ∃ L, ∀ n, a n ≤ L ∧ L ≤ b n

noncomputable def UpperBoundBisectionStep (S : Set ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if (p.1+p.2)/2 ∈ upperBounds S then (p.1,(p.1+p.2)/2) else ((p.1+p.2)/2,p.2)

noncomputable def UpperBoundBisection (S : Set ℝ) (a b : ℝ) (n : ℕ) : ℝ × ℝ :=
  (UpperBoundBisectionStep S)^[n] (a,b)

theorem BisectionStepProperties (S : Set ℝ) (p : ℝ × ℝ)
    (ha : p.1 ∉ upperBounds S) (hb : p.2 ∈ upperBounds S) (hab : p.1 ≤ p.2) :
    (UpperBoundBisectionStep S p).1 ∉ upperBounds S ∧
    (UpperBoundBisectionStep S p).2 ∈ upperBounds S ∧
    p.1 ≤ (UpperBoundBisectionStep S p).1 ∧
    (UpperBoundBisectionStep S p).1 ≤ (UpperBoundBisectionStep S p).2 ∧
    (UpperBoundBisectionStep S p).2 ≤ p.2 ∧
    (UpperBoundBisectionStep S p).2-(UpperBoundBisectionStep S p).1=(p.2-p.1)/2 := by
  unfold UpperBoundBisectionStep
  split <;> rename_i h
  · exact ⟨ha,h,le_rfl,by linarith,by linarith,by ring⟩
  · exact ⟨h,hb,by linarith,by linarith,le_rfl,by ring⟩

theorem BisectionBounds (S : Set ℝ) (a b : ℝ) (ha : a ∉ upperBounds S)
    (hb : b ∈ upperBounds S) (hab : a ≤ b) (n : ℕ) :
    (UpperBoundBisection S a b n).1 ∉ upperBounds S ∧
    (UpperBoundBisection S a b n).2 ∈ upperBounds S ∧
    (UpperBoundBisection S a b n).1 ≤ (UpperBoundBisection S a b n).2 := by
  induction n with
  | zero => exact ⟨ha,hb,hab⟩
  | succ n ih =>
    have h := BisectionStepProperties S _ ih.1 ih.2.1 ih.2.2
    simpa only [UpperBoundBisection,Function.iterate_succ_apply'] using ⟨h.1,h.2.1,h.2.2.2.1⟩

theorem BisectionWidth (S : Set ℝ) (a b : ℝ) (ha : a ∉ upperBounds S)
    (hb : b ∈ upperBounds S) (hab : a ≤ b) (n : ℕ) :
    (UpperBoundBisection S a b n).2-(UpperBoundBisection S a b n).1=
      (b-a)*(1/2:ℝ)^n := by
  induction n with
  | zero => simp [UpperBoundBisection]
  | succ n ih =>
    have hh := BisectionBounds S a b ha hb hab n
    have h := (BisectionStepProperties S _ hh.1 hh.2.1 hh.2.2).2.2.2.2.2
    have hs : UpperBoundBisection S a b (n+1) =
        UpperBoundBisectionStep S (UpperBoundBisection S a b n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hs]
    rw [h,ih,pow_succ]
    ring

theorem exercise_2_5_4 (hNIP : NestedIntervalPrinciple)
    (hgeo : Tendsto (fun n : ℕ+ => (1/2:ℝ)^(n:ℕ)) atTop (𝓝 0))
    (S : Set ℝ) (hne : S.Nonempty) (hbd : BddAbove S) : ∃ L, IsLUB S L := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,hb⟩ := hbd
  let a := x-1
  have ha : a ∉ upperBounds S := by intro h; have := h hx; dsimp [a] at this; linarith
  have hab : a ≤ b := by have := hb hx; dsimp [a]; linarith
  let p := UpperBoundBisection S a b
  have hbounds (n : ℕ) := BisectionBounds S a b ha hb hab n
  have hstep (n : ℕ) := BisectionStepProperties S (p n)
    (hbounds n).1 (hbounds n).2.1 (hbounds n).2.2
  have hs (n : ℕ) : p (n+1) = UpperBoundBisectionStep S (p n) :=
    Function.iterate_succ_apply' _ _ _
  have hlo : Monotone (fun n : ℕ => (p n).1) := monotone_nat_of_le_succ (fun n => by
    rw [hs]; exact (hstep n).2.2.1)
  have hhi : Antitone (fun n : ℕ => (p n).2) := antitone_nat_of_succ_le (fun n => by
    rw [hs]; exact (hstep n).2.2.2.2.1)
  obtain ⟨L,hL⟩ := hNIP (fun n => (p (n:ℕ)).1) (fun n => (p (n:ℕ)).2)
    (fun _ _ h => hlo h) (fun _ _ h => hhi h) (fun n => (hbounds n).2.2)
  have hwidth : Tendsto (fun n : ℕ+ => (p (n:ℕ)).2-(p (n:ℕ)).1) atTop (𝓝 0) := by
    have he : (fun n : ℕ+ => (p (n:ℕ)).2-(p (n:ℕ)).1) =
        fun n : ℕ+ => (b-a)*(1/2:ℝ)^(n:ℕ) :=
      funext (fun n => BisectionWidth S a b ha hb hab n)
    rw [he]
    simpa only [mul_zero] using tendsto_const_nhds.mul hgeo
  refine ⟨L,?_,?_⟩
  · intro y hy
    by_contra! hyl
    obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 hwidth (y-L) (by linarith)
    have hh := (abs_lt.mp (hN N le_rfl)).2
    have hupper := (hbounds (N:ℕ)).2.1 hy
    have hlow := (hL N).1
    change (p (N:ℕ)).2-(p (N:ℕ)).1-0<y-L at hh
    change y ≤ (p (N:ℕ)).2 at hupper
    linarith
  · intro u hu
    by_contra! hul
    obtain ⟨N,hN⟩ := (definition_2_2_3 _ _).1 hwidth (L-u) (by linarith)
    have hh := (abs_lt.mp (hN N le_rfl)).2
    have hhigh := (hL N).2
    have hnub := (hbounds (N:ℕ)).1
    apply hnub
    intro y hy
    have hyu := hu hy
    change y ≤ (p (N:ℕ)).1
    change (p (N:ℕ)).2-(p (N:ℕ)).1-0<L-u at hh
    linarith
abbrev NestedIntervalsAndGeometricDecayImplyCompleteness := exercise_2_5_4

end Abbott.UnderstandingAnalysis.Chapter02
