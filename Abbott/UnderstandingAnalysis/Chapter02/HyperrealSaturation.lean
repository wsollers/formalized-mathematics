import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Data.Nat.Find

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter

theorem HyperfilterCountableChoice (P : ℕ → ℕ → ℝ → Prop)
    (h : ∀ n,∀ᶠ k in hyperfilter ℕ,∃ x,∀ i≤n,P i k x) :
    ∃ x : ℕ → ℝ,∀ i,∀ᶠ k in hyperfilter ℕ,P i k (x k) := by
  classical
  let good (n k : ℕ) := ∃ x,∀ i≤n,P i k x
  let r (k : ℕ) := Nat.findGreatest (fun n => good n k) k
  let x (k : ℕ) := if hk : good (r k) k then Classical.choose hk else 0
  refine ⟨x,fun i => ?_⟩
  have hk : ∀ᶠ k in hyperfilter ℕ,i≤k :=
    (eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [hk,h i] with k hik hgood
  have hr : good (r k) k := Nat.findGreatest_spec (P := fun n => good n k) hik hgood
  have hir : i≤r k := Nat.le_findGreatest hik hgood
  dsimp [x]
  rw [dif_pos hr]
  exact Classical.choose_spec hr i hir

theorem HyperrealNestedIntervals (a b : ℕ → Hyperreal) (ha : Monotone a) (hb : Antitone b)
    (hab : ∀ n,a n≤b n) : ∃ x,∀ n,a n≤x ∧ x≤b n := by
  choose ar har using fun n => Hyperreal.ofSeq_surjective (a n)
  choose br hbr using fun n => Hyperreal.ofSeq_surjective (b n)
  have hfinite (n : ℕ) : ∀ᶠ k in hyperfilter ℕ,∃ x : ℝ,∀ i≤n,ar i k≤x ∧ x≤br i k := by
    have hi (i : Fin (n+1)) : ∀ᶠ k in hyperfilter ℕ,ar i k≤ar n k ∧ ar n k≤br i k := by
      have hin : (i:ℕ)≤n := by omega
      have hl : Hyperreal.ofSeq (ar i)≤Hyperreal.ofSeq (ar n) := by rw [har,har]; exact ha hin
      have hu : Hyperreal.ofSeq (ar n)≤Hyperreal.ofSeq (br i) := by rw [har,hbr]; exact (hab n).trans (hb hin)
      exact (Hyperreal.ofSeq_le_ofSeq.1 hl).and (Hyperreal.ofSeq_le_ofSeq.1 hu)
    filter_upwards [Filter.eventually_all.mpr hi] with k hk
    refine ⟨ar n k,fun i hin => ?_⟩
    exact hk ⟨i,by omega⟩
  obtain ⟨x,hx⟩ := HyperfilterCountableChoice (fun i k x => ar i k≤x ∧ x≤br i k) hfinite
  refine ⟨Hyperreal.ofSeq x,fun n => ?_⟩
  rw [← har n,← hbr n]
  exact ⟨Hyperreal.ofSeq_le_ofSeq.2 ((hx n).mono fun _ h => h.1),
    Hyperreal.ofSeq_le_ofSeq.2 ((hx n).mono fun _ h => h.2)⟩

theorem FinitePositiveLowerBound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d : ℕ → K) (hd : ∀ i,0<d i) (n : ℕ) : ∃ x,0<x ∧ ∀ i≤n,x<d i := by
  induction n with
  | zero =>
    refine ⟨d 0/2,half_pos (hd 0),fun i hi => ?_⟩
    have he : i=0 := by omega
    subst i
    exact half_lt_self (hd 0)
  | succ n ih =>
    obtain ⟨x,hx,hbound⟩ := ih
    refine ⟨min x (d (n+1)/2),lt_min hx (half_pos (hd _)),fun i hi => ?_⟩
    by_cases hin : i≤n
    · exact (min_le_left _ _).trans_lt (hbound i hin)
    · have he : i=n+1 := by omega
      subst i
      exact (min_le_right _ _).trans_lt (half_lt_self (hd _))

theorem HyperrealCountablePositiveLowerBound (d : ℕ → Hyperreal) (hd : ∀ n,0<d n) :
    ∃ x,0<x ∧ ∀ n,x<d n := by
  choose dr hdr using fun n => Hyperreal.ofSeq_surjective (d n)
  have hfinite (n : ℕ) : ∀ᶠ k in hyperfilter ℕ,∃ x : ℝ,∀ i≤n,0<x ∧ x<dr i k := by
    obtain ⟨e,he,hebound⟩ := FinitePositiveLowerBound d hd n
    obtain ⟨er,her⟩ := Hyperreal.ofSeq_surjective e
    have hi (i : Fin (n+1)) : ∀ᶠ k in hyperfilter ℕ,0<er k ∧ er k<dr i k := by
      have hl : Hyperreal.ofSeq (fun _ => 0)<Hyperreal.ofSeq er := by rw [her]; exact he
      have hu : Hyperreal.ofSeq er<Hyperreal.ofSeq (dr i) := by rw [her,hdr]; exact hebound i (by omega)
      exact (Hyperreal.ofSeq_lt_ofSeq.1 hl).and (Hyperreal.ofSeq_lt_ofSeq.1 hu)
    filter_upwards [Filter.eventually_all.mpr hi] with k hk
    exact ⟨er k,fun i hi => hk ⟨i,by omega⟩⟩
  obtain ⟨x,hx⟩ := HyperfilterCountableChoice (fun i k x => 0<x ∧ x<dr i k) hfinite
  refine ⟨Hyperreal.ofSeq x,?_,fun n => ?_⟩
  · exact Hyperreal.ofSeq_lt_ofSeq.2 ((hx 0).mono fun _ h => h.1)
  · rw [← hdr n]
    exact Hyperreal.ofSeq_lt_ofSeq.2 ((hx n).mono fun _ h => h.2)

theorem HyperrealNotArchimedean : ¬ Archimedean Hyperreal := by
  intro h
  haveI := h
  obtain ⟨n,hn⟩ := exists_nat_gt Hyperreal.omega
  have hh : (n:Hyperreal)<Hyperreal.omega := by exact_mod_cast Hyperreal.coe_lt_omega (n:ℝ)
  exact (lt_asymm hn hh)

end Abbott.UnderstandingAnalysis.Chapter02
