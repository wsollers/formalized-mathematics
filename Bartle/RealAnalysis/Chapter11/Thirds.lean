import Bartle.RealAnalysis.Chapter07.NullSets
import Mathlib.MeasureTheory.Measure.Real

/-! Finite approximants: scale a retained cell back to the unit segment. -/
namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology MeasureTheory Real

def codes : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (codes n).image (3 * ·) ∪ (codes n).image (fun k => 3*k+2)

def cell (n k : ℕ) := Icc (k/(3:ℝ)^n) (((k:ℝ)+1)/3^n)
def localCoord (n k : ℕ) (x : ℝ) := (3:ℝ)^n*x-k

variable {n k j : ℕ} {x : ℝ}

theorem evenCode (h : k ∈ codes n) : k % 2 = 0 := by
  induction n generalizing k with
  | zero => simp [codes] at h; omega
  | succ n ih =>
    simp only [codes,Finset.mem_union,Finset.mem_image] at h
    rcases h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> have := ih hi <;> omega

theorem codeCount (n : ℕ) : (codes n).card = 2^n := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    have d : Disjoint ((codes n).image (3 * ·)) ((codes n).image (fun k => 3*k+2)) := by
      apply Finset.disjoint_left.mpr
      intro _ h p
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp p
      omega
    rw [codes,Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ (by
      intro a b e; dsimp at e; omega),Finset.card_image_of_injective _ (by
      intro a b e; dsimp at e; omega),ih,pow_succ]
    omega

theorem localCell : x ∈ cell n k ↔ localCoord n k x ∈ Icc (0:ℝ) 1 := by
  simp only [cell,localCoord,mem_Icc,div_le_iff₀ (show 0 < (3:ℝ)^n by positivity),
    le_div_iff₀ (show 0 < (3:ℝ)^n by positivity)]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith

theorem separateCells (n : ℕ) : (codes n : Set ℕ).PairwiseDisjoint (cell n) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro x xi xj
  have a := evenCode (show i ∈ codes n from hi)
  have b := evenCode (show j ∈ codes n from hj)
  obtain ⟨l,r⟩ := localCell.mp xi
  obtain ⟨l',r'⟩ := localCell.mp xj
  unfold localCoord at *
  rcases show i+2 ≤ j ∨ j+2 ≤ i by omega with e|e
  · linarith [show (i:ℝ)+2 ≤ j by exact_mod_cast e]
  · linarith [show (j:ℝ)+2 ≤ i by exact_mod_cast e]

theorem preStep (n : ℕ) (x : ℝ) : x ∈ preCantorSet (n+1) ↔
    3*x ∈ preCantorSet n ∨ 3*x-2 ∈ preCantorSet n := by
  rw [preCantorSet_succ]
  constructor
  · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · left; ring_nf; exact hy
    · right; ring_nf; exact hy
  · rintro (h|h)
    · exact Or.inl ⟨_,h,by ring⟩
    · exact Or.inr ⟨_,h,by ring⟩

theorem p329_l03 (n m : ℕ) (x : ℝ) : x ∈ preCantorSet (n+m) ↔
    ∃ k ∈ codes n, localCoord n k x ∈ preCantorSet m := by
  induction n generalizing m with
  | zero => simp [codes,localCoord]
  | succ n ih =>
    rw [Nat.succ_add,← Nat.add_succ,ih (m+1)]
    all_goals
      simp only [codes,Finset.mem_union,Finset.mem_image,preStep]
      constructor
      · rintro ⟨k,hk,h|h⟩
        · exact ⟨3*k,Or.inl ⟨_,hk,rfl⟩,by
            convert h using 1; unfold localCoord; push_cast; rw [pow_succ]; ring⟩
        · exact ⟨3*k+2,Or.inr ⟨_,hk,rfl⟩,by
            convert h using 1; unfold localCoord; push_cast; rw [pow_succ]; ring⟩
      · rintro ⟨_,(⟨k,hk,rfl⟩|⟨k,hk,rfl⟩),h⟩
        · exact ⟨k,hk,Or.inl (by
            convert h using 1; unfold localCoord; push_cast; rw [pow_succ]; ring)⟩
        · exact ⟨k,hk,Or.inr (by
            convert h using 1; unfold localCoord; push_cast; rw [pow_succ]; ring)⟩

theorem cellCover (n : ℕ) : preCantorSet n = ⋃ k ∈ codes n, cell n k := by
  ext x
  simp only [mem_iUnion,exists_prop,localCell]
  simpa only [Nat.add_zero,preCantorSet_zero] using (p329_l03 n 0 x)

theorem p328_l53 : preCantorSet 1 = Icc 0 (1/3) ∪ Icc (2/3) 1 := by
  ext x
  rw [preStep 0]
  simp only [preCantorSet_zero,mem_union,mem_Icc]
  constructor <;> rintro (⟨h,g⟩|⟨h,g⟩) <;> first | (left; constructor <;> linarith) |
    (right; constructor <;> linarith)

theorem p328_l58 : preCantorSet 2 =
    (Icc 0 (1/9) ∪ Icc (2/9) (1/3)) ∪ (Icc (2/3) (7/9) ∪ Icc (8/9) 1) := by
  ext x
  rw [preStep 1,p328_l53]
  simp only [mem_union,mem_Icc]
  constructor <;> rintro ((⟨h,g⟩|⟨h,g⟩)|(⟨h,g⟩|⟨h,g⟩)) <;>
    first | (left; left; constructor <;> linarith) | (left; right; constructor <;> linarith) |
      (right; left; constructor <;> linarith) | (right; right; constructor <;> linarith)

theorem figure_11_1_1 (n : ℕ) (_ : n ∈ Icc 1 4) :
    preCantorSet n = (⋃ k ∈ codes n, cell n k) ∧
    (codes n : Set ℕ).PairwiseDisjoint (cell n) ∧ (codes n).card = 2^n :=
  ⟨cellCover n,separateCells n,codeCount n⟩

theorem inCell (hk : k ∈ codes n) (hx : x ∈ cell n k) (m : ℕ) :
    x ∈ preCantorSet (n+m) ↔ localCoord n k x ∈ preCantorSet m := by
  rw [p329_l03]
  refine ⟨?_,fun p => ⟨k,hk,p⟩⟩
  rintro ⟨j,hj,p⟩
  have e : k = j := by
    by_contra ne
    exact disjoint_left.mp (separateCells n hk hj ne) hx
      (localCell.mpr (preCantorSet_subset_unitInterval p))
  exact e.symm ▸ p

theorem removeMiddle (hk : k ∈ codes n) (hx : x ∈ cell n k) :
    x ∉ preCantorSet (n+1) ↔ localCoord n k x ∈ Ioo (1/3:ℝ) (2/3) := by
  rw [inCell hk hx,p328_l53]
  obtain ⟨l,r⟩ := localCell.mp hx
  simp only [mem_union,mem_Icc,mem_Ioo,l,r,true_and,and_true,not_or,not_le]

theorem p329_l04 (n : ℕ) :
    preCantorSet n = (⋃ k ∈ codes n, cell n k) ∧
    (codes n : Set ℕ).PairwiseDisjoint (cell n) ∧ (codes n).card = 2^n ∧
    ∀ k ∈ codes n, ((k:ℝ)+1)/3^n - (k:ℝ)/3^n = 1/3^n ∧
      ∀ y ∈ cell n k, y ∉ preCantorSet (n+1) ↔ localCoord n k y ∈ Ioo (1/3:ℝ) (2/3) :=
  ⟨cellCover n,separateCells n,codeCount n,fun _ hk => ⟨by ring,fun _ => removeMiddle hk⟩⟩

theorem definition_11_1_10 : cantorSet = ⋂ n ≥ 1, preCantorSet n := by
  ext x
  simp only [cantorSet,mem_iInter]
  exact ⟨fun h n _ => h n,fun h n => preCantorSet_antitone (Nat.le_succ n)
    (h (n+1) (Nat.succ_pos _))⟩

theorem p329_l22 : IsClosed cantorSet := isClosed_cantorSet

theorem p329_l27 (n : ℕ) : volume.real (preCantorSet n) = (2/3:ℝ)^n := by
  rw [cellCover,measureReal_biUnion_finset (separateCells n) (fun _ _ => measurableSet_Icc)
    (fun _ _ => isCompact_Icc.measure_lt_top.ne)]
  have E (k : ℕ) : volume.real (cell n k) = 1/3^n := by
    rw [cell,volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) (by positivity))]
    ring
  simp only [E,Finset.sum_const,codeCount,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  ring

theorem p329_l25 :
    (∀ n, volume.real (preCantorSet n \ preCantorSet (n+1)) = (2:ℝ)^n/3^(n+1)) ∧
    HasSum (fun n : ℕ => (2:ℝ)^n/3^(n+1)) 1 := by
  constructor
  · intro n
    rw [measureReal_sdiff (preCantorSet_antitone (Nat.le_succ n))
      (isClosed_preCantorSet _).measurableSet
      (measure_ne_top_of_subset preCantorSet_subset_unitInterval isCompact_Icc.measure_lt_top.ne),
      p329_l27,p329_l27,pow_succ (2/3:ℝ) n,div_pow,pow_succ (3:ℝ) n]
    ring
  · have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).mul_left (1/3)
    have E (n : ℕ) : (2:ℝ)^n/3^(n+1) = 1/3 * (2/3)^n := by
      rw [div_pow,pow_succ]; ring
    simp_rw [E]
    rw [show (1:ℝ)/3 * (1-2/3)⁻¹ = 1 by norm_num] at h
    exact h

theorem p329_l50 : Tendsto (fun n => volume.real (preCantorSet n)) atTop (𝓝 0) ∧
    volume cantorSet = 0 ∧ volume.real (Icc (0:ℝ) 1 \ cantorSet) = 1 := by
  have z := Chapter07.coverNull.mp Chapter07.p227_l18.2
  refine ⟨?_,z,?_⟩
  · simp only [p329_l27]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [measureReal_sdiff cantorSet_subset_unitInterval isClosed_cantorSet.measurableSet
    isCompact_Icc.measure_lt_top.ne,volume_real_Icc_of_le zero_le_one,measureReal_def,z]
  simp

theorem p329_l54 {a b : ℝ} (h : a < b) : ¬ Ioo a b ⊆ cantorSet := by
  intro s
  have z := measure_mono_null s p329_l50.2.1
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at z
  linarith

abbrev IteratedCellScaling := @p329_l03
abbrev RetainedGridAndDeletion := @p329_l04
abbrev FirstThirds := @p328_l53
abbrev SecondThirds := @p328_l58
abbrev FirstFourCantorRows := @figure_11_1_1
abbrev SurvivingThirds := @definition_11_1_10
abbrev CantorClosed := @p329_l22
abbrev RetainedLength := @p329_l27
abbrev RemovedLengths := @p329_l25
abbrev VanishingLength := @p329_l50
abbrev NoCantorInterval := @p329_l54

end
end Bartle.RealAnalysis.Chapter11
