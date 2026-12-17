import Lebl.BasicAnalysis2.Chapter10.Consequences

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory
open scoped Classical ENNReal

variable {ι : Type} [Fintype ι] {s : Set (X ι)} {f : X ι → ℝ}

def cellWidth (s : Set (X ι)) (f : X ι → ℝ) (P : Grid ι) (d : Code P) :=
  sSup (f '' Block s P d) - sInf (f '' Block s P d)

theorem p098_l70 (s : Set (X ι)) (f : X ι → ℝ) (P : Grid ι) :
    U s f P - L s f P = ∑ d : Code P, cellWidth s f P d * volume.real (Block s P d) := by
  simp only [U,L,DarbouxSum,p092_l22,cellWidth,sub_mul,Finset.sum_sub_distrib]
abbrev GridGap := @p098_l70 -- 98:46-78 The difference of the two Darboux sums is the volume-weighted sum of the individual spreads.

theorem p119_l54 (c : IsCompact s) (P : Grid ι) (bad : Set (Code P))
    {B ε : ℝ} (b : 0 ≤ B) (e : 0 < ε) (h : ∀ x ∈ s, |f x| ≤ B)
    (g : ∀ d ∉ bad, (Block s P d).Nonempty → cellWidth s f P d ≤ ε)
    (v : (∑ d : Code P, if d ∈ bad then volume.real (Block s P d) else 0) < ε) :
    U s f P - L s f P ≤ ε * (volume.real s + 2*B) := by
  rw [p098_l70]
  calc
    _ ≤ ∑ d : Code P, (ε * volume.real (Block s P d) +
        2*B * (if d ∈ bad then volume.real (Block s P d) else 0)) := by
      apply Finset.sum_le_sum
      intro d _
      rcases (Block s P d).eq_empty_or_nonempty with z|z
      · simp [z]
      have m : 0 ≤ volume.real (Block s P d) := measureReal_nonneg
      by_cases q : d ∈ bad
      · rw [if_pos q]
        have u : sSup (f '' Block s P d) ≤ B :=
          csSup_le (z.image _) (by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (h x hx.1)).2)
        have l : -B ≤ sInf (f '' Block s P d) :=
          le_csInf (z.image _) (by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (h x hx.1)).1)
        exact (mul_le_mul_of_nonneg_right (show cellWidth s f P d ≤ 2*B by unfold cellWidth; linarith) m).trans
          (le_add_of_nonneg_left (mul_nonneg e.le m))
      rw [if_neg q,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (g d q z) m
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,(p092_l50 c P).2,
        mul_add,mul_comm ε (2*B)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left v.le (by positivity))
abbrev TwoClassEstimate := @p119_l54 -- 119:31-90 A grid with exceptional volume below epsilon has gap at most epsilon times the volume plus twice the height bound times epsilon.

theorem p120_l25 (b : Limited s f) (P : Grid ι) {ε : ℝ} (e : 0 < ε) :
    let bad := {d : Code P | ∃ x ∈ interior (Block s P d), ENNReal.ofReal ε ≤ Osc s f x}
    ε * (∑ d : Code P, if d ∈ bad then volume.real (Block s P d) else 0) ≤ U s f P - L s f P := by
  intro bad
  rw [p098_l70,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  have k : Block s P d ⊆ s := fun _ hx => hx.1
  by_cases q : d ∈ bad
  · rw [if_pos q]
    obtain ⟨x,hx,u⟩ := q
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    exact (ENNReal.ofReal_le_ofReal_iff'.mp (u.trans (p120_l22 b k hx))).resolve_right e.not_ge
  rw [if_neg q,mul_zero]
  rcases (Block s P d).eq_empty_or_nonempty with z|z
  · simp [z]
  obtain ⟨x,hx⟩ := z
  have a := bounds b k
  have m := mem_image_of_mem f hx
  exact mul_nonneg (sub_nonneg.mpr ((csInf_le a.1 m).trans (le_csSup a.2 m))) measureReal_nonneg
abbrev OscillationVolumeEstimate := @p120_l25 -- 120:25-40 The total volume of cells whose interiors meet a high-oscillation level is controlled by the gap divided by that level.

theorem p120_l40 (a b : X ι) (P : Grid ι) :
    volume (⋃ d, frontier (Block (Icc a b) P d)) = 0 := by
  apply measure_iUnion_null
  intro d
  obtain ⟨l,u,h,_⟩ := p092_l45 a b P d
  rw [h]
  exact boxNull l u
abbrev GridFrontierNull := @p120_l40 -- 120:40-48 The union of all the cell boundaries is null.

theorem p124_l06 (r : Riemann s f) {ε : ℝ} (e : 0 < ε) :
    ∃ P, U s f P < RInt s f + ε ∧ RInt s f - ε < L s f P := by
  obtain ⟨P,h⟩ := (proposition_10_1_12 r.1 r.2.1).mp r ε e
  obtain ⟨a,_,b⟩ := bracket r.1 r.2.1 P
  refine ⟨P,?_⟩
  change U s f P < lower s f + ε ∧ lower s f - ε < L s f P
  constructor <;> linarith [r.2.2]
abbrev SimultaneousApproximation := @p124_l06 -- 124:6-20 The same grid approximates the integral from above and below with prescribed accuracy.

theorem p124_l21 (s R : Set (X ι)) (P : Grid ι) :
    U R (Chi s) P = ∑ d : Code P, (if (Block R P d ∩ s).Nonempty then volume.real (Block R P d) else 0) ∧
    L R (Chi s) P = ∑ d : Code P, (if Block R P d ⊆ s then volume.real (Block R P d) else 0) := by
  have h (x) : 0 ≤ Chi s x ∧ Chi s x ≤ 1 := by
    by_cases k : x ∈ s <;> simp [Chi,p123_l08,k]
  constructor <;> apply Finset.sum_congr rfl <;> intro d _
  · let B := Block R P d
    by_cases v : (B ∩ s).Nonempty
    · rw [if_pos v]
      obtain ⟨x,hx,k⟩ := v
      have u : sSup (Chi s '' B) = 1 := by
        apply le_antisymm
        · exact csSup_le ⟨_,mem_image_of_mem _ hx⟩ (by rintro _ ⟨y,_,rfl⟩; exact (h y).2)
        simpa [Chi,p123_l08,k] using le_csSup
          (show BddAbove (Chi s '' B) from ⟨1,by rintro _ ⟨y,_,rfl⟩; exact (h y).2⟩)
          (mem_image_of_mem (Chi s) hx)
      rw [u,one_mul]
    rw [if_neg v]
    rcases B.eq_empty_or_nonempty with z|z
    · simp [show Block R P d = ∅ from z]
    have u : Chi s '' B = {0} := by
      have w (x) (hx : x ∈ B) : Chi s x = 0 := indicator_of_notMem (fun k => v ⟨x,hx,k⟩) _
      exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact w x hx)
        (singleton_subset_iff.mpr ⟨_,z.some_mem,w _ z.some_mem⟩)
    simp [show Chi s '' Block R P d = {0} from u]
  let B := Block R P d
  rcases B.eq_empty_or_nonempty with z|z
  · simp [show Block R P d = ∅ from z]
  by_cases v : B ⊆ s
  · rw [if_pos v]
    have u : Chi s '' B = {1} := by
      have w (x) (hx : x ∈ B) : Chi s x = 1 := indicator_of_mem (v hx) _
      exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact w x hx)
        (singleton_subset_iff.mpr ⟨_,z.some_mem,w _ z.some_mem⟩)
    simp [show Chi s '' Block R P d = {1} from u]
  rw [if_neg v]
  obtain ⟨x,hx,k⟩ := not_subset.mp v
  have u : sInf (Chi s '' B) = 0 := by
    apply le_antisymm
    · simpa [Chi,p123_l08,k] using csInf_le
        (show BddBelow (Chi s '' B) from ⟨0,by rintro _ ⟨y,_,rfl⟩; exact (h y).1⟩)
        (mem_image_of_mem (Chi s) hx)
    exact le_csInf (z.image _) (by rintro _ ⟨y,_,rfl⟩; exact (h y).1)
  rw [u,zero_mul]
abbrev IndicatorCellSums := @p124_l21 -- 124:21-78 The upper indicator sum counts cells meeting the set; the lower sum counts those contained in it.

end Lebl.BasicAnalysis2.Chapter10
