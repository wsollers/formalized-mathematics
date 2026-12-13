import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! §3.12.11. The total of the cubed gap lengths decreases by three times
the summand. The constant on the right of the printed identity is inverted. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

namespace DenseSplits

noncomputable def Cuts (p : ℕ → ℝ) (n : ℕ) : Finset ℝ :=
  insert 0 (insert 1 ((range n).image p))

def Gap (C : Finset ℝ) (z : ℝ × ℝ) : Prop :=
  z.1 ∈ C ∧ z.2 ∈ C ∧ z.1 < z.2 ∧ ∀ t ∈ C, t ≤ z.1 ∨ z.2 ≤ t

def Splits (p l r : ℕ → ℝ) : Prop :=
  ∀ n, Gap (Cuts p n) (l n, r n) ∧ l n < p n ∧ p n < r n

def Fills (p : ℕ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, u < p n ∧ p n < v

private theorem fresh {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective p) (n : ℕ) : p n ∉ Cuts p n := by
  simp only [Cuts, mem_insert, mem_image, mem_range]
  rintro (h | h | ⟨i, hi, he⟩)
  · exact (hp n).1.ne' h
  · exact (hp n).2.ne h
  · exact hi.ne (hinj he)

theorem exists_splits {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective p) : ∃ l r, Splits p l r := by
  have h (n : ℕ) : ∃ a b, Gap (Cuts p n) (a, b) ∧ a < p n ∧ p n < b := by
    let L := (Cuts p n).filter (· < p n)
    let R := (Cuts p n).filter (p n < ·)
    have hl : L.Nonempty := ⟨0, mem_filter.mpr ⟨by simp [Cuts], (hp n).1⟩⟩
    have hr : R.Nonempty := ⟨1, mem_filter.mpr ⟨by simp [Cuts], (hp n).2⟩⟩
    obtain ⟨a, ha, hmax⟩ := L.exists_max_image id hl
    obtain ⟨b, hb, hmin⟩ := R.exists_min_image id hr
    obtain ⟨ha, h₁⟩ := mem_filter.mp ha
    obtain ⟨hb, h₂⟩ := mem_filter.mp hb
    refine ⟨a, b, ⟨ha, hb, h₁.trans h₂, ?_⟩, h₁, h₂⟩
    intro t ht
    rcases lt_trichotomy t (p n) with h | rfl | h
    · exact Or.inl (hmax t (mem_filter.mpr ⟨ht, h⟩))
    · exact False.elim (fresh hp hinj n ht)
    · exact Or.inr (hmin t (mem_filter.mpr ⟨ht, h⟩))
  choose l r hsplit using h
  exact ⟨l, r, hsplit⟩

private theorem gap_insert {C : Finset ℝ} {l r t : ℝ} (hg : Gap C (l, r))
    (hl : l < t) (hr : t < r) (z : ℝ × ℝ) :
    Gap (insert t C) z ↔ z = (l, t) ∨ z = (t, r) ∨ (z ≠ (l, r) ∧ Gap C z) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨hL, hR, _, hide⟩ := hg
  change l ∈ C at hL
  change r ∈ C at hR
  change ∀ u ∈ C, u ≤ l ∨ r ≤ u at hide
  constructor
  · rintro ⟨ha, hb, hab, ho⟩
    change a < b at hab
    change ∀ u ∈ insert t C, u ≤ a ∨ b ≤ u at ho
    have h₁ := ho l (mem_insert_of_mem hL)
    have h₂ := ho r (mem_insert_of_mem hR)
    rcases mem_insert.mp ha with ha | ha
    · change a = t at ha
      subst a
      have hb' : b ∈ C := (mem_insert.mp hb).resolve_left hab.ne'
      have he : b = r := le_antisymm (h₂.resolve_left hr.not_ge)
        ((hide b hb').resolve_left (hl.trans hab).not_ge)
      exact Or.inr (Or.inl (Prod.ext rfl he))
    rcases mem_insert.mp hb with hb | hb
    · change b = t at hb
      subst b
      have he : a = l := le_antisymm ((hide a ha).resolve_right (hab.trans hr).not_ge)
        (h₁.resolve_right hl.not_ge)
      exact Or.inl (Prod.ext he rfl)
    refine Or.inr (Or.inr ⟨?_, ha, hb, hab, fun u hu => ho u (mem_insert_of_mem hu)⟩)
    intro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (ho t (mem_insert_self _ _)).elim hl.not_ge hr.not_ge
  · rintro (he | he | ⟨hne, ha, hb, hab, ho⟩)
    · rw [he]
      refine ⟨mem_insert_of_mem hL, mem_insert_self _ _, hl, ?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact Or.inr le_rfl
      · exact (hide u hu).imp_right (hr.le.trans ·)
    · rw [he]
      refine ⟨mem_insert_self _ _, mem_insert_of_mem hR, hr, ?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact Or.inl le_rfl
      · exact (hide u hu).imp_left (fun h => h.trans hl.le)
    · refine ⟨mem_insert_of_mem ha, mem_insert_of_mem hb, hab, ?_⟩
      intro u hu
      rcases mem_insert.mp hu with he | hu
      · subst u
        change t ≤ a ∨ b ≤ t
        by_contra! h
        have he₁ : a = l := le_antisymm
          ((hide a ha).resolve_right (h.1.trans hr).not_ge)
          ((ho l hL).resolve_right (hl.trans h.2).not_ge)
        have he₂ : b = r := le_antisymm
          ((ho r hR).resolve_left (h.1.trans hr).not_ge)
          ((hide b hb).resolve_left (hl.trans h.2).not_ge)
        exact hne (Prod.ext he₁ he₂)
      · exact ho u hu

private noncomputable def width (z : ℝ × ℝ) := z.2 - z.1

private noncomputable def term (p l r : ℕ → ℝ) (n : ℕ) :=
  (p n - l n) * (r n - p n) * ((p n - l n) + (r n - p n))

private theorem accounting {p l r : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective p) (hs : Splits p l r) (n : ℕ) :
    ∃ S : Finset (ℝ × ℝ), (∀ z, z ∈ S ↔ Gap (Cuts p n) z) ∧
      (∑ z ∈ S, width z) = 1 ∧
      (∑ z ∈ S, width z ^ 3) + 3 * (∑ i ∈ range n, term p l r i) = 1 := by
  induction n with
  | zero =>
    refine ⟨{(0, 1)}, ?_, by simp [width], by simp [width]⟩
    rintro ⟨a, b⟩
    rw [mem_singleton, show Cuts p 0 = {0, 1} by simp [Cuts]]
    constructor
    · intro he
      rw [he]
      refine ⟨by simp, by simp, zero_lt_one, ?_⟩
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
    · rintro ⟨ha, hb, h, _⟩
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all; norm_num at h
  | succ n ih =>
    obtain ⟨S, hS, hw, hc⟩ := ih
    obtain ⟨hg, hl, hr⟩ := hs n
    let d := (l n, r n)
    let a := (l n, p n)
    let b := (p n, r n)
    have hd : d ∈ S := (hS _).mpr hg
    have hna : a ∉ S := fun h => fresh hp hinj n ((hS _).mp h).2.1
    have hnb : b ∉ S := fun h => fresh hp hinj n ((hS _).mp h).1
    have h₁ : b ∉ S.erase d := fun h => hnb (mem_of_mem_erase h)
    have h₂ : a ∉ insert b (S.erase d) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact hl.ne (congrArg Prod.fst h)
      · exact hna (mem_of_mem_erase h)
    have he : Cuts p (n + 1) = insert (p n) (Cuts p n) := by
      ext x
      simp only [Cuts, range_add_one, image_insert, mem_insert]
      tauto
    refine ⟨insert a (insert b (S.erase d)), ?_, ?_, ?_⟩
    · intro z
      rw [he, gap_insert hg hl hr, mem_insert, mem_insert, mem_erase, hS]
    · rw [sum_insert h₂, sum_insert h₁, ← hw, ← add_sum_erase S width hd]
      dsimp [a, b, d, width]
      ring
    · rw [sum_insert h₂, sum_insert h₁, sum_range_succ]
      rw [← add_sum_erase S (fun z => width z ^ 3) hd] at hc
      dsimp [a, b, d, width, term] at hc ⊢
      refine Eq.trans ?_ hc
      ring

private theorem mesh {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1)
    (hd : Fills p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z, Gap (Cuts p n) z → width z < ε := by
  let U := fun i => Set.Ioo (p i - ε / 2) (p i + ε / 2)
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, U i := by
    rintro x ⟨h₀, h₁⟩
    have h : max 0 (x - ε / 2) < min 1 (x + ε / 2) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      constructor <;> constructor <;> linarith
    obtain ⟨i, hi, hj⟩ := hd _ _ (le_max_left _ _) h (min_le_left _ _)
    have hx := (le_max_right _ _).trans_lt hi
    have hy := hj.trans_le (min_le_right _ _)
    exact Set.mem_iUnion.mpr ⟨i, by exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hcover
  filter_upwards [eventually_gt_atTop (S.sup id)] with n hn
  rintro ⟨a, b⟩ ⟨ha, hb, hab, ho⟩
  change a < b at hab
  have hbound (x : ℝ) (hx : x ∈ Cuts p n) : x ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Cuts, mem_insert, mem_image] at hx
    rcases hx with rfl | rfl | ⟨i, _, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hp i).1.le, (hp i).2.le⟩
  have h₀ := (hbound a ha).1
  have h₁ := (hbound b hb).2
  obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp
    (hS (show (a + b) / 2 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩))
  have hlt : i < n := lt_of_le_of_lt (Finset.le_sup (f := id) hi) hn
  have hmem : p i ∈ Cuts p n :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem p (mem_range.mpr hlt)))
  obtain ⟨hu, hv⟩ := hi'
  change b - a < ε
  change ∀ t ∈ Cuts p n, t ≤ a ∨ b ≤ t at ho
  rcases ho _ hmem with h | h <;> linarith

end DenseSplits

open DenseSplits

theorem exercise_3_12_11_corrected {p l r : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective p) (hd : Fills p) (hs : Splits p l r) :
    OrderedSum (fun i => (p i - l i) * (r i - p i) * ((p i - l i) + (r i - p i))) (1 / 3) := by
  change Tendsto (fun n => ∑ i ∈ range n, term p l r i) atTop (𝓝 (1 / 3))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [mesh hp hd hε] with n hn
  obtain ⟨S, hS, htotal, hcube⟩ := accounting hp hinj hs n
  have hw (z : ℝ × ℝ) (hz : z ∈ S) : 0 ≤ width z :=
    sub_nonneg.mpr ((hS _).mp hz).2.2.1.le
  have hlo : 0 ≤ ∑ z ∈ S, width z ^ 3 :=
    sum_nonneg fun z hz => pow_nonneg (hw z hz) _
  have hhi : (∑ z ∈ S, width z ^ 3) ≤ ε := by
    calc
      _ ≤ ∑ z ∈ S, ε * width z := by
        refine sum_le_sum fun z hz => ?_
        have hle : width z ≤ 1 := (single_le_sum hw hz).trans htotal.le
        have hsquare : width z ^ 2 ≤ ε := by
          rw [sq]
          exact (mul_le_of_le_one_right (hw z hz) hle).trans (hn z ((hS _).mp hz)).le
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right hsquare (hw z hz)
      _ = ε := by rw [← mul_sum, htotal, mul_one]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

abbrev DenseSubdivisionSeriesValue := @exercise_3_12_11_corrected

theorem exercise_3_12_11_counterexample :
    ∃ p l r : ℕ → ℝ, (∀ n, p n ∈ Set.Ioo (0 : ℝ) 1) ∧ Function.Injective p ∧
      Fills p ∧ Splits p l r ∧
      ¬ OrderedSum (fun i => (p i - l i) * (r i - p i) * ((p i - l i) + (r i - p i))) 3 := by
  letI : Infinite (Set.Ioo (0 : ℚ) 1) := Set.Ioo.infinite zero_lt_one
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ Set.Ioo (0 : ℚ) 1))
  let p := fun i => ((e i).val : ℝ)
  have hp (n : ℕ) : p n ∈ Set.Ioo (0 : ℝ) 1 := by
    have h₀ : (0 : ℚ) < (e n).val := (e n).property.1
    have h₁ : (e n).val < (1 : ℚ) := (e n).property.2
    dsimp [p]
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩
  have hinj : Function.Injective p :=
    fun _ _ h => e.injective (Subtype.ext (Rat.cast_injective h))
  have hd : Fills p := by
    intro u v hu huv hv
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn huv
    have h₀ : (0 : ℝ) < q := hu.trans_lt hq
    have h₁ : (q : ℝ) < 1 := hq'.trans_le hv
    obtain ⟨n, hn⟩ := e.surjective ⟨q, by exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩⟩
    refine ⟨n, ?_⟩
    simpa only [p, hn] using And.intro hq hq'
  obtain ⟨l, r, hs⟩ := exists_splits hp hinj
  refine ⟨p, l, r, hp, hinj, hd, hs, ?_⟩
  intro h
  have he := theorem_3_7 (exercise_3_12_11_corrected hp hinj hd hs) h
  norm_num at he

abbrev RationalSubdivisionRefutesPrintedValue := exercise_3_12_11_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter03
