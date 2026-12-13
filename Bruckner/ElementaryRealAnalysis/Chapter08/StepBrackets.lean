import Bruckner.ElementaryRealAnalysis.Chapter08.CauchyProperties
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannClasses
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannOne

/-! §8.6, Exercises 4–5 and Note 234. On each open cell use the infimum and
supremum over its closure. At partition nodes both functions take the
original value, so the comparison is pointwise, including endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04 MeasureTheory
open Chapter05 (IsRealStepOn)
open scoped ENNReal Pointwise

variable {a b : ℝ} {f g : ℝ → ℝ} {n : ℕ} {x c : ℕ → ℝ}

private theorem stepOfCellValues (hp : IntervalPartition a b n x)
    (hc : ∀ i < n, EqOn g (fun _ => c i) (Ioo (x i) (x (i + 1)))) :
    IsRealStepOn (Icc a b) g := by
  let P := x '' Iic n
  let A (i : ℕ) := Ioo (x i) (x (i + 1))
  have hP : P.Finite := (finite_Iic n).image x
  have cover (z : ℝ) (hz : z ∈ Icc a b) : z ∈ P ∨ ∃ i ∈ Iio n, z ∈ A i := by
    rw [(p268_l06 hp).1] at hz
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp hz
    rcases hi'.1.eq_or_lt with h | hl
    · exact Or.inl ⟨i, hi.le, h⟩
    rcases hi'.2.eq_or_lt with h | hr
    · exact Or.inl ⟨i + 1, Nat.succ_le_of_lt hi, h.symm⟩
    exact Or.inr ⟨i, hi, hl, hr⟩
  constructor
  · refine ((hP.image g).union ((finite_Iio n).image c)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases cover z hz with h | ⟨i, hi, h⟩
    · exact Or.inl (mem_image_of_mem g h)
    · exact Or.inr ⟨i, hi, (hc i hi h).symm⟩
  intro y _
  let Q := {z ∈ P | z ∈ Icc a b ∧ g z = y}
  let T := {i ∈ Iio n | c i = y}
  have hQ : Q.Finite := hP.subset (sep_subset _ _)
  have hT : T.Finite := (finite_Iio n).subset (sep_subset _ _)
  refine ⟨((fun z => ({z} : Set ℝ)) '' Q) ∪ (A '' T),
    (hQ.image _).union (hT.image _), ?_, ?_⟩
  · rintro _ (⟨z, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact ordConnected_singleton
    · exact ordConnected_Ioo
  ext z
  constructor
  · rintro ⟨_, (⟨w, hw, rfl⟩ | ⟨i, hi, rfl⟩), hz⟩
    · obtain rfl := mem_singleton_iff.mp hz
      exact hw.2
    · exact ⟨cellSubset hp hi.1 (Ioo_subset_Icc_self hz), (hc i hi.1 hz).trans hi.2⟩
  · rintro ⟨hz, he⟩
    rcases cover z hz with h | ⟨i, hi, h⟩
    · exact ⟨{z}, Or.inl ⟨z, ⟨h, hz, he⟩, rfl⟩, rfl⟩
    · exact ⟨A i, Or.inr ⟨i, ⟨hi, (hc i hi h).symm.trans he⟩, rfl⟩, h⟩

private theorem cellValuesIntegral (hab : a < b) (hp : IntervalPartition a b n x)
    (hc : ∀ i < n, EqOn g (fun _ => c i) (Ioo (x i) (x (i + 1)))) :
    IsRealStepOn (Icc a b) g ∧
      HasRiemannIntegral g a b (∑ i ∈ Finset.range n, (x (i + 1) - x i) * c i) := by
  have hs := stepOfCellValues hp hc
  have hr := corollary_8_18 hab hs
  have hi := (theorem_8_17_value hr.choose_spec).1
  have hcell (i : ℕ) (h : i < n) : IntervalIntegrable g volume (x i) (x (i + 1)) := by
    apply hi.mono_set
    rw [uIcc_of_le (hp.2.2.2 i h).le, uIcc_of_le hab.le]
    exact cellSubset hp h
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hcell
  rw [hp.2.1, hp.2.2.1] at hsum
  refine ⟨hs, (riemannIntegral_iff hr).mpr ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  have h := Finset.mem_range.mp hi'
  rw [intervalIntegral.integral_congr_Ioo_of_le (hp.2.2.2 i h).le (hc i h),
    intervalIntegral.integral_const, smul_eq_mul]

private theorem bracketDifference {U L : ℝ → ℝ} {u l : ℝ}
    (hu : HasRiemannIntegral U a b u) (hl : HasRiemannIntegral L a b l) :
    HasRiemannIntegral (fun z => U z - L z) a b (u - l) := by
  refine ⟨hu.1, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hU⟩ := hu.2 _ (half_pos hε)
  obtain ⟨η, hη, hL⟩ := hl.2 _ (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη, fun n x t hp hm ht => ?_⟩
  have h₁ := abs_lt.mp (hU n x t hp (fun i h => (lt_min_iff.mp (hm i h)).1) ht)
  have h₂ := abs_lt.mp (hL n x t hp (fun i h => (lt_min_iff.mp (hm i h)).2) ht)
  have he : TaggedSum (fun z => U z - L z) n x t =
      TaggedSum U n x t - TaggedSum L n x t := by
    simp only [TaggedSum, p510_l19, mul_sub, Finset.sum_sub_distrib]
  rw [he, abs_lt]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Note 234: read the lower and upper sums as actual integrals of step
functions. Neither cell bound has to be attained. -/
theorem note_234 (hab : a < b) (hb : GloballyBoundedOn f (Icc a b))
    (hp : IntervalPartition a b n x) :
    ∃ L U : ℝ → ℝ, IsRealStepOn (Icc a b) L ∧ IsRealStepOn (Icc a b) U ∧
      (∀ z ∈ Icc a b, L z ≤ f z ∧ f z ≤ U z) ∧
      HasRiemannIntegral L a b (LowerSum f n x) ∧
      HasRiemannIntegral U a b (UpperSum f n x) ∧
      HasRiemannIntegral (fun z => U z - L z) a b (UpperSum f n x - LowerSum f n x) := by
  classical
  let g (c : ℕ → ℝ) (z : ℝ) :=
    if h : ∃ i, i < n ∧ z ∈ Ioo (x i) (x (i + 1)) then c h.choose else f z
  have hg (c : ℕ → ℝ) (i : ℕ) (hi : i < n) :
      EqOn (g c) (fun _ => c i) (Ioo (x i) (x (i + 1))) := by
    intro z hz
    have h : ∃ j, j < n ∧ z ∈ Ioo (x j) (x (j + 1)) := ⟨i, hi, hz⟩
    have he : h.choose = i := by
      rcases lt_trichotomy h.choose i with hlt | he | hgt
      · exact (disjoint_left.mp ((p268_l06 hp).2 _ _ hlt hi) h.choose_spec.2 hz).elim
      · exact he
      · exact (disjoint_left.mp ((p268_l06 hp).2 _ _ hgt h.choose_spec.1) hz h.choose_spec.2).elim
    simp only [g, dif_pos h, he]
  let l (i : ℕ) := sInf (f '' Icc (x i) (x (i + 1)))
  let u (i : ℕ) := sSup (f '' Icc (x i) (x (i + 1)))
  obtain ⟨hsL, hL⟩ := cellValuesIntegral hab hp (hg l)
  obtain ⟨hsU, hU⟩ := cellValuesIntegral hab hp (hg u)
  refine ⟨g l, g u, hsL, hsU, ?_, hL, hU, bracketDifference hU hL⟩
  intro z _
  by_cases h : ∃ i, i < n ∧ z ∈ Ioo (x i) (x (i + 1))
  · obtain ⟨i, hi, hz⟩ := h
    rw [hg l i hi hz, hg u i hi hz]
    have hB : Bornology.IsBounded (f '' Icc (x i) (x (i + 1))) := by
      obtain ⟨M, hM⟩ := hb
      apply (Metric.isBounded_Icc (-M) M).subset
      rintro _ ⟨y, hy, rfl⟩
      exact abs_le.mp (hM y (cellSubset hp hi hy))
    have hmem := mem_image_of_mem f (Ioo_subset_Icc_self hz)
    exact ⟨csInf_le hB.bddBelow hmem, le_csSup hB.bddAbove hmem⟩
  · simp only [g, dif_neg h, le_refl, and_self]

abbrev DarbouxStepBracketsRealizeBothSums := @note_234

theorem exercise_8_6_4 (hf : RiemannIntegrable f a b) :
    ∀ ε : ℝ, 0 < ε → ∃ L U : ℝ → ℝ, IsRealStepOn (Icc a b) L ∧ IsRealStepOn (Icc a b) U ∧
      (∀ z ∈ Icc a b, L z ≤ f z ∧ f z ≤ U z) ∧
      ∃ I : ℝ, HasRiemannIntegral (fun z => U z - L z) a b I ∧ I < ε := by
  intro ε hε
  have hJ := hf.choose_spec
  have hb := p534_l04 hJ
  obtain ⟨n, x, hp, hsmall⟩ := (theorem_8_16 hJ.1).mp hf ε hε
  rw [oscillationSum_eq_ofReal_sub hb hp, ENNReal.ofReal_lt_ofReal_iff hε] at hsmall
  obtain ⟨L, U, hsL, hsU, hLU, _, _, hgap⟩ := note_234 hJ.1 hb hp
  exact ⟨L, U, hsL, hsU, hLU, _, hgap, hsmall⟩

abbrev RiemannIntegrableHasArbitrarilyCloseStepBounds := @exercise_8_6_4

theorem exercise_8_6_5 (h : ∀ ε : ℝ, 0 < ε →
    ∃ L U : ℝ → ℝ, IsRealStepOn (Icc a b) L ∧ IsRealStepOn (Icc a b) U ∧
      (∀ z ∈ Icc a b, L z ≤ f z ∧ f z ≤ U z) ∧
      ∃ I : ℝ, HasRiemannIntegral (fun z => U z - L z) a b I ∧ I < ε) :
    RiemannIntegrable f a b := by
  have hab : a < b := by
    obtain ⟨_, _, _, _, _, _, h₀, _⟩ := h 1 zero_lt_one
    exact h₀.1
  apply (theorem_8_15 hab).mpr
  intro ε hε
  obtain ⟨L, U, hsL, hsU, hLU, I, hI, hsmall⟩ := h _ (half_pos hε)
  obtain ⟨l, hl⟩ := corollary_8_18 hab hsL
  obtain ⟨u, hu⟩ := corollary_8_18 hab hsU
  have hgap : u - l < ε / 2 := (exercise_8_2_2 (bracketDifference hu hl) hI).trans_lt hsmall
  have hb : GloballyBoundedOn f (Icc a b) := by
    obtain ⟨A, hA⟩ := p534_l04 hl
    obtain ⟨B, hB⟩ := p534_l04 hu
    refine ⟨max A B, fun z hz => abs_le.mpr ⟨?_, ?_⟩⟩
    · exact (abs_le.mp ((hA z hz).trans (le_max_left A B))).1.trans (hLU z hz).1
    · exact (hLU z hz).2.trans (abs_le.mp ((hB z hz).trans (le_max_right A B))).2
  have hquarter : 0 < ε / 4 := by linarith only [hε]
  obtain ⟨δ, hδ, hU⟩ := hu.2 _ hquarter
  obtain ⟨η, hη, hL⟩ := hl.2 _ hquarter
  refine ⟨min δ η, lt_min hδ hη, fun n x hp hm => ?_⟩
  rw [oscillationSum_eq_ofReal_sub hb hp, ENNReal.ofReal_lt_ofReal_iff hε]
  apply lt_of_le_of_lt _ (show u - l + ε / 2 < ε by linarith only [hgap])
  apply (p537_l59 hab hb hp).2
  intro r hr
  obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩ := Set.mem_sub.mp hr
  have htU := p520_l42 (f := f) (g := U) hp ht (fun z hz => (hLU z hz).2)
  have hsL' := p520_l42 (f := L) (g := f) hp hs (fun z hz => (hLU z hz).1)
  have ht' := abs_lt.mp (hU n x t hp (fun i hi => (lt_min_iff.mp (hm i hi)).1) ht)
  have hs' := abs_lt.mp (hL n x s hp (fun i hi => (lt_min_iff.mp (hm i hi)).2) hs)
  exact (sub_le_sub htU hsL').trans (by linarith only [ht'.2, hs'.1])

abbrev ArbitrarilyCloseStepBoundsImplyRiemannIntegrable := @exercise_8_6_5

end Bruckner.ElementaryRealAnalysis.Chapter08
