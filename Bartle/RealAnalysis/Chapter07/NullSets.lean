import Bartle.RealAnalysis.Chapter07.Fundamental
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Instances.CantorSet

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Filter Set MeasureTheory Metric Topology
open scoped ENNReal Classical
variable {a b e : ℝ} {s t : Set ℝ} {f : ℝ → ℝ}

def Cover (s : Set ℝ) (u v : ℕ → ℝ) (e : ℝ) :=
  (∀ i, u i < v i) ∧ s ⊆ ⋃ i, Ioo (u i) (v i) ∧
  (∑' i, ENNReal.ofReal (v i-u i)) ≤ ENNReal.ofReal e

def definition_7_3_10_a (s : Set ℝ) := ∀ ε : ℝ, 0 < ε → ∃ u v, Cover s u v ε
abbrev Null := definition_7_3_10_a
def definition_7_3_10_b (I : Set ℝ) (p : ℝ → Prop) := Null {x ∈ I | ¬p x}

abbrev budget (e : ℝ) (n : ℕ) := e/2/2^n
theorem geometricBudget (he : 0 < e) :
    ∑' n, ENNReal.ofReal (budget e n) = ENNReal.ofReal e := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_two' e),tsum_geometric_two']

theorem p227_l06 (q : ℕ → ℝ) (he : 0 < e) :
    Cover (range q) (fun n => q n-budget e n/2) (fun n => q n+budget e n/2) e := by
  have p (n) : 0 < budget e n := by unfold budget; positivity
  refine ⟨fun n => by linarith [p n],?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨n,by constructor <;> linarith [p n]⟩
  simp_rw [show ∀ n, q n+budget e n/2-(q n-budget e n/2) = budget e n from fun _ => by ring]
  exact (geometricBudget he).le

theorem p227_l16 (h : s.Countable) : Null s := by
  obtain ⟨q,hq⟩ := countable_iff_exists_subset_range.mp h
  intro ε he
  obtain ⟨p,i,b⟩ := p227_l06 q he
  exact ⟨_,_,p,hq.trans i,b⟩

theorem example_7_3_11 : Null {x ∈ Icc (0:ℝ) 1 | ∃ q : ℚ, x = q} :=
  p227_l16 ((countable_range (fun q : ℚ => (q:ℝ))).mono
    (by rintro x ⟨_,q,rfl⟩; exact mem_range_self _))

theorem p226_l72 (h : Null s) (i : t ⊆ s) : Null t := by
  intro ε he
  obtain ⟨u,v,p,q,r⟩ := h ε he
  exact ⟨u,v,p,i.trans q,r⟩

theorem coverNull : Null s ↔ volume s = 0 := by
  constructor
  · intro H
    by_contra h
    obtain ⟨ε,_,p,q⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr h)
    obtain ⟨u,v,_,i,w⟩ := H ε (ENNReal.ofReal_pos.mp p)
    apply q.not_ge
    refine (measure_mono i).trans ((measure_iUnion_le _).trans ?_)
    simpa only [Real.volume_Ioo] using w
  intro h ε he
  rw [← hausdorffMeasure_real,Measure.hausdorffMeasure_apply] at h
  have B := (iSup₂_le_iff.mp h.le) 1 one_pos
  have p : 0 < ε/4 := by positivity
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp (B.trans_lt (ENNReal.ofReal_pos.mpr p))
  obtain ⟨i,hi⟩ := iInf_lt_iff.mp ht
  obtain ⟨m,hm⟩ := iInf_lt_iff.mp hi
  have D : ∑' n, ediam (t n) ≤ ENNReal.ofReal (ε/4) := by
    refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) hm.le
    rcases (t n).eq_empty_or_nonempty with z|ne
    · simp [z]
    simpa using (le_iSup (fun _ : (t n).Nonempty => ediam (t n) ^ (1:ℝ)) ne)
  let q n := if ht : (t n).Nonempty then ht.choose else (0:ℝ)
  let r n := diam (t n)+budget (ε/4) n
  have A (n) : 0 < budget (ε/4) n := by unfold budget; positivity
  have P (n) : 0 < r n := add_pos_of_nonneg_of_pos diam_nonneg (A n)
  refine ⟨fun n => q n-r n,fun n => q n+r n,fun n => by linarith [P n],?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (i hx)
    have ne : (t n).Nonempty := ⟨x,hn⟩
    have M : q n ∈ t n := by simp only [q,dif_pos ne]; exact ne.choose_spec
    have U := dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.mpr
      (lt_of_le_of_lt (m n) (by simp)).ne) hn M
    rw [Real.dist_eq,abs_le] at U
    exact mem_iUnion.mpr ⟨n,by dsimp [r]; constructor <;> linarith [A n]⟩
  have Q (n) : ENNReal.ofReal (q n+r n-(q n-r n)) ≤
      2*(ediam (t n)+ENNReal.ofReal (budget (ε/4) n)) := by
    rw [show q n+r n-(q n-r n) = 2*r n by ring,ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat,show r n = diam (t n)+budget (ε/4) n from rfl,
      ENNReal.ofReal_add diam_nonneg (A n).le]
    gcongr; exact ENNReal.ofReal_toReal_le
  refine (ENNReal.tsum_le_tsum Q).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,geometricBudget p]
  calc
    _ ≤ 2*(ENNReal.ofReal (ε/4)+ENNReal.ofReal (ε/4)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_add p.le p.le,← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]; ring_nf

theorem exercise_7_3_20_a (u : Null s) (v : Null t) : Null (s ∪ t) :=
  coverNull.mpr (measure_union_null (coverNull.mp u) (coverNull.mp v))

theorem hint_7_3_20 {Z : ℕ → Set ℝ} (h : ∀ n, Null (Z n)) (p : 0 < e) :
    ∃ u v : ℕ → ℕ → ℝ, (∀ n, Cover (Z n) (u n) (v n) (budget e n)) ∧
      (⋃ n, Z n) ⊆ ⋃ n, ⋃ i, Ioo (u n i) (v n i) ∧
      (∑' n, ∑' i, ENNReal.ofReal (v n i-u n i)) ≤ ENNReal.ofReal e := by
  choose u v H using fun n => h n (budget e n) (by unfold budget; positivity)
  exact ⟨u,v,H,iUnion_mono fun n => (H n).2.1,
    (ENNReal.tsum_le_tsum fun n => (H n).2.2).trans (geometricBudget p).le⟩
theorem exercise_7_3_20_b {Z : ℕ → Set ℝ} (h : ∀ n, Null (Z n)) : Null (⋃ n, Z n) :=
  coverNull.mpr (measure_iUnion_null fun n => coverNull.mp (h n))

theorem p227_l18 : ¬ cantorSet.Countable ∧ Null cantorSet := by
  constructor
  · intro h
    letI := h.to_subtype
    letI := Countable.of_equiv _ cantorSetEquivNatToBool
    obtain ⟨seq, onto⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨k, eq⟩ := onto (fun i => !(seq i i))
    have diag := congrFun eq k
    cases h : seq k k <;> simp [h] at diag
  apply coverNull.mpr
  have m : volume cantorSet ≠ ∞ := isCompact_cantorSet.measure_lt_top.ne
  have k := measure_union_le ((· / 3) '' cantorSet) ((fun x => (2+x)/3) '' cantorSet) (μ := volume)
  have E (t : Set ℝ) : (· / 3) '' t = (3 * ·) ⁻¹' t := by
    ext x; constructor
    · rintro ⟨y,i,rfl⟩; simpa [mem_preimage,show 3*(y/3) = y by ring]
    · intro h; exact ⟨3*x,h,by ring⟩
  rw [← cantorSet_eq_union_halves,show (fun x => (2+x)/3) '' cantorSet =
    (· / 3) '' ((2+·) '' cantorSet) by rw [image_image],E,E,
    Real.volume_preimage_mul_left (by norm_num),Real.volume_preimage_mul_left (by norm_num),
    show (2+·) '' cantorSet = ((-2:ℝ)+·) ⁻¹' cantorSet by
      ext x; constructor
      · rintro ⟨y,i,rfl⟩; simpa using i
      · intro i; exact ⟨-2+x,i,by ring⟩,measure_preimage_add] at k
  have H := ENNReal.toReal_mono (by finiteness) k
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at H
  norm_num [ENNReal.toReal_mul] at H
  exact (ENNReal.toReal_eq_zero_iff _).mp (by linarith [ENNReal.toReal_nonneg (a := volume cantorSet)])
    |>.resolve_right m

theorem theorem_7_3_12 (l : a < b) (B : Bnd f a b) : R f a b ↔
    definition_7_3_10_b (Icc a b) (fun x => ContinuousWithinAt f (Icc a b) x) := by
  unfold definition_7_3_10_b
  have A : Null {x ∈ Icc a b | ¬ContinuousWithinAt f (Icc a b) x} ↔
      ∀ᵐ x : ℝ, ¬ (x ∈ Icc a b ∧ ¬ContinuousWithinAt f (Icc a b) x) := by
    simp only [coverNull,ae_iff,not_not]
  rw [A]
  constructor
  · intro h
    filter_upwards [(regular l h).2,volume.ae_ne a,volume.ae_ne b] with x hx u v
    exact fun ⟨i,n⟩ => n (hx ⟨lt_of_le_of_ne i.1 (Ne.symm u),lt_of_le_of_ne i.2 v⟩).continuousWithinAt
  intro H; refine ⟨_,regularHasR l ⟨B,?_⟩⟩
  filter_upwards [H] with x hx
  intro i
  exact (not_not.mp (fun n => hx ⟨Ioo_subset_Icc_self i,n⟩)).continuousAt (Icc_mem_nhds i.1 i.2)

abbrev NullIntervalCover := @definition_7_3_10_a
abbrev VolumeZeroCharacterization := @coverNull
abbrev AlmostEverywhereOnSegment := @definition_7_3_10_b
abbrev NullSubsetInheritance := @p226_l72
abbrev RationalUnitNullity := @example_7_3_11
abbrev GeometricOpenCover := @p227_l06
abbrev CountableNullity := @p227_l16
abbrev UncountableNullWitness := @p227_l18
abbrev LebesgueRiemannCriterion := @theorem_7_3_12
abbrev NullBinaryUnion := @exercise_7_3_20_a
abbrev NullCountableUnion := @exercise_7_3_20_b
abbrev SummableUnionCovers := @hint_7_3_20

end
end Bartle.RealAnalysis.Chapter07
