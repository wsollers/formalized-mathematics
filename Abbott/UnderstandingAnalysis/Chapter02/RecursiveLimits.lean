import Abbott.UnderstandingAnalysis.Chapter02.MonotoneAndSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def PositiveIterate (f : ℝ → ℝ) (x : ℝ) (n : ℕ+) : ℝ := f^[n.natPred] x

theorem PositiveIterateInitial (f : ℝ → ℝ) (x : ℝ) : PositiveIterate f x 1=x := rfl

theorem PositiveIterateRecurrence (f : ℝ → ℝ) (x : ℝ) (n : ℕ+) :
    PositiveIterate f x (n+1)=f (PositiveIterate f x n) := by
  have he : (n+1).natPred=n.natPred+1 := by change (n:ℕ)+1-1=(n:ℕ)-1+1; have := n.pos; omega
  unfold PositiveIterate
  rw [he,Function.iterate_succ_apply']

theorem PositiveIterateLimit (f : ℝ → ℝ) (x L : ℝ) :
    Tendsto (PositiveIterate f x) atTop (𝓝 L) ↔ Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 L) := by
  constructor
  · intro h
    simpa [Function.comp_def,PositiveIterate,OrderIso.pnatIsoNat_symm_apply] using h.comp OrderIso.pnatIsoNat.symm.tendsto_atTop
  · intro h
    exact h.comp OrderIso.pnatIsoNat.tendsto_atTop

theorem IterateInInterval (f : ℝ → ℝ) (x lo hi : ℝ) (hx : x ∈ Set.Icc lo hi)
    (hf : Set.MapsTo f (Set.Icc lo hi) (Set.Icc lo hi)) : ∀ n, f^[n] x ∈ Set.Icc lo hi := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hf ih

theorem IterateConverges (f : ℝ → ℝ) (x lo hi : ℝ) (hx : x ∈ Set.Icc lo hi)
    (hf : Set.MapsTo f (Set.Icc lo hi) (Set.Icc lo hi)) (hm : MonotoneOn f (Set.Icc lo hi)) :
    ∃ L ∈ Set.Icc lo hi, Tendsto (PositiveIterate f x) atTop (𝓝 L) := by
  have hb := IterateInInterval f x lo hi hx hf
  have hconv : ∃ L, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 L) := by
    rcases le_total x (f x) with h | h
    · have hs : ∀ n, f^[n] x ≤ f^[n+1] x := by
        intro n; induction n with
        | zero => exact h
        | succ n ih => simpa only [Function.iterate_succ_apply'] using hm (hb n) (hb (n+1)) ih
      exact ⟨_,tendsto_atTop_ciSup (monotone_nat_of_le_succ hs) ⟨hi,fun _ ⟨n,hn⟩ => hn ▸ (hb n).2⟩⟩
    · have hs : ∀ n, f^[n+1] x ≤ f^[n] x := by
        intro n; induction n with
        | zero => exact h
        | succ n ih => simpa only [Function.iterate_succ_apply'] using hm (hb (n+1)) (hb n) ih
      exact ⟨_,tendsto_atTop_ciInf (antitone_nat_of_succ_le hs) ⟨lo,fun _ ⟨n,hn⟩ => hn ▸ (hb n).1⟩⟩
  obtain ⟨L,hL⟩ := hconv
  exact ⟨L,⟨ge_of_tendsto hL (Eventually.of_forall (fun n => (hb n).1)),
    le_of_tendsto hL (Eventually.of_forall (fun n => (hb n).2))⟩,(PositiveIterateLimit _ _ _).2 hL⟩

theorem IterateLimitFixedPoint (f : ℝ → ℝ) (x L : ℝ)
    (h : Tendsto (PositiveIterate f x) atTop (𝓝 L)) (hf : ContinuousAt f L) : L=f L := by
  have hnat := (PositiveIterateLimit _ _ _).1 h
  have hs := hnat.comp (tendsto_add_atTop_nat 1)
  have ht := hf.tendsto.comp hnat
  have he : (fun n : ℕ => f^[n+1] x) = (fun n : ℕ => f (f^[n] x)) := by
    funext n; exact Function.iterate_succ_apply' f n x
  change Tendsto (fun n : ℕ => f^[n+1] x) atTop (𝓝 L) at hs
  rw [he] at hs
  exact tendsto_nhds_unique hs ht

noncomputable def ReciprocalFourSequence := PositiveIterate (fun x => 1/(4-x)) 3

theorem ReciprocalFourConverges : ∃ L ∈ Set.Icc 0 3, Tendsto ReciprocalFourSequence atTop (𝓝 L) := by
  apply IterateConverges (fun x => 1/(4-x)) 3 0 3 (by norm_num)
  · intro x hx
    have hp : 0<4-x := by linarith [hx.2]
    constructor
    · positivity
    · apply (div_le_iff₀ hp).2; linarith [hx.2]
  · intro x hx y hy hxy
    apply one_div_le_one_div_of_le (by linarith [hy.2])
    linarith

theorem exercise_2_4_1_a : ∃ L, Tendsto ReciprocalFourSequence atTop (𝓝 L) := by
  obtain ⟨L,_,hL⟩ := ReciprocalFourConverges
  exact ⟨L,hL⟩
abbrev ReciprocalFourRecursionConverges := exercise_2_4_1_a

theorem exercise_2_4_1_b (L : ℝ) (h : Tendsto ReciprocalFourSequence atTop (𝓝 L)) :
    Tendsto (fun n : ℕ+ => ReciprocalFourSequence (n+1)) atTop (𝓝 L) :=
  h.comp (PositiveIndexTendsto (fun n => n+1) (fun n => by change (n:ℕ)≤(n:ℕ)+1; omega))
abbrev ShiftedReciprocalFourSequenceHasSameLimit := exercise_2_4_1_b

theorem exercise_2_4_1_c : Tendsto ReciprocalFourSequence atTop (𝓝 (2-Real.sqrt 3)) := by
  obtain ⟨L,hL,hconv⟩ := ReciprocalFourConverges
  have hp : 4-L≠0 := by linarith [hL.2]
  have hfixed := IterateLimitFixedPoint (fun x => 1/(4-x)) 3 L hconv
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hp)
  have he : L*(4-L)=1 := (eq_div_iff hp).1 hfixed
  have hs := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hs0 := Real.sqrt_nonneg (3:ℝ)
  have hs1 : 1<Real.sqrt 3 := by nlinarith
  have hroot : L=2-Real.sqrt 3 := by nlinarith [hL.2,sq_nonneg (L-(2-Real.sqrt 3))]
  rwa [hroot] at hconv
abbrev ReciprocalFourRecursionLimit := exercise_2_4_1_c

end Abbott.UnderstandingAnalysis.Chapter02
