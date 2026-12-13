import Bruckner.ElementaryRealAnalysis.Chapter08.TaggedSums
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! §13.12.6. The Euler polygon with `n` segments has vertices indexed from
zero through `n`. Its values outside the partition play no role. The pair of
coordinates is used to evaluate the field; the final theorem uses `Rn 2`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter04 Chapter08 Filter Set Topology

variable {c b y : ℝ} {u : ℕ → ℝ} {n i : ℕ} {f : ℝ × ℝ → ℝ}

theorem p924_l09 (h : c < b) (hn : 0 < n) :
    let x := fun j : ℕ => c + (j : ℝ) * ((b - c) / n)
    IntervalPartition c b n x ∧ ∀ j, x (j + 1) - x j = (b - c) / n := by
  intro x
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw (j : ℕ) : x (j + 1) - x j = (b - c) / n := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨⟨hn, by simp [x], ?_, ?_⟩, hw⟩
  · simp only [x, mul_div_cancel₀ (b - c) hn'.ne']
    ring
  · intro j _
    rw [← sub_pos, hw]
    exact div_pos (sub_pos.mpr h) hn'

abbrev EqualEulerMesh := @p924_l09

def p924_l12 (f : ℝ × ℝ → ℝ) (y : ℝ) (u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => y
  | n + 1 =>
    let k := p924_l12 f y u n
    fun t => if t ≤ u n then k t else k (u n) + f (u n, k (u n)) * (t - u n)

abbrev EulerPolygon := p924_l12

private theorem eulerPrefix (f : ℝ × ℝ → ℝ) (y : ℝ) (u : ℕ → ℝ) (n : ℕ)
    (hu : ∀ j < n, u j < u (j + 1)) :
    let k := EulerPolygon f y u n
    Continuous k ∧ k (u 0) = y ∧
      ∀ j < n, ∀ t ∈ Icc (u j) (u (j + 1)), k t = k (u j) + f (u j, k (u j)) * (t - u j) := by
  induction n with
  | zero => exact ⟨continuous_const, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    have hs : StrictMonoOn u (Iic n) :=
      strictMonoOn_Iic_of_lt_succ fun j hj => hu _ (Nat.lt_succ_of_lt hj)
    obtain ⟨hc, h0, he⟩ := ih fun j hj => hu _ (Nat.lt_succ_of_lt hj)
    let k := EulerPolygon f y u n
    let l := fun t => k (u n) + f (u n, k (u n)) * (t - u n)
    have hl : Continuous l :=
      continuous_const.add (continuous_const.mul (continuous_id'.sub continuous_const))
    have hleft (t : ℝ) (ht : t ≤ u n) : EulerPolygon f y u (n + 1) t = k t :=
      if_pos ht
    refine ⟨hc.if_le hl continuous_id' (continuous_const (y := u n)) ?_, ?_, ?_⟩
    · intro t ht
      change t = u n at ht
      simp [l, ht, k]
    · rw [hleft _ (hs.monotoneOn (Nat.zero_le n) (mem_Iic.mpr le_rfl) (Nat.zero_le n))]
      exact h0
    · intro j hj t ht
      rcases (Nat.le_of_lt_succ hj).lt_or_eq with hj' | hj'
      · have hjn : u (j + 1) ≤ u n := hs.monotoneOn hj' (mem_Iic.mpr le_rfl) hj'
        rw [hleft _ (ht.2.trans hjn), hleft _ (ht.1.trans (ht.2.trans hjn))]
        exact he j hj' t ht
      · subst j
        rw [hleft _ le_rfl]
        rcases ht.1.eq_or_lt with rfl | hlt
        · rw [hleft _ le_rfl]
          simp
        · exact if_neg (not_le.mpr hlt)

theorem p924_l17 (hp : IntervalPartition c b n u) (f : ℝ × ℝ → ℝ) (y : ℝ) :
    let k := EulerPolygon f y u n
    Continuous k ∧ k c = y ∧
      ∀ j < n, ∀ t ∈ Icc (u j) (u (j + 1)), k t = k (u j) + f (u j, k (u j)) * (t - u j) := by
  obtain ⟨hc, h0, he⟩ := eulerPrefix f y u n hp.2.2.2
  rw [hp.2.1] at h0
  exact ⟨hc, h0, he⟩

abbrev ContinuousEulerInterpolation := @p924_l17

theorem p924_l13 (hp : IntervalPartition c b n u) (f : ℝ × ℝ → ℝ) (y : ℝ)
    (hi : i < n) :
    let k := EulerPolygon f y u n
    k (u (i + 1)) = k (u i) + f (u i, k (u i)) * (u (i + 1) - u i) :=
  (p924_l17 hp f y).2.2 i hi _ (right_mem_Icc.mpr (hp.2.2.2 i hi).le)

abbrev EulerVertexRecursion := @p924_l13

private theorem eulerCellSlope (hp : IntervalPartition c b n u) (f : ℝ × ℝ → ℝ) (y : ℝ)
    (hi : i < n) {t : ℝ} (ht : t ∈ Icc (u i) (u (i + 1))) :
    let k := EulerPolygon f y u n
    HasDerivWithinAt k (f (u i, k (u i))) (Icc (u i) (u (i + 1))) t := by
  intro k
  let m := f (u i, k (u i))
  have hd : HasDerivAt (fun z => k (u i) + m * (z - u i)) m t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const (u i)).const_mul m).const_add (k (u i))
  exact hd.hasDerivWithinAt.congr_of_mem ((p924_l17 hp f y).2.2 i hi) ht

theorem p924_l19 (hp : IntervalPartition c b n u) (f : ℝ × ℝ → ℝ) (y : ℝ)
    (hi : i < n) {t : ℝ} (ht : t ∈ Ioo (u i) (u (i + 1))) :
    let k := EulerPolygon f y u n
    HasDerivAt k (f (u i, k (u i))) t :=
  (eulerCellSlope hp f y hi (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

abbrev EulerSlopeInsideCell := @p924_l19

/-- A corner is a genuine change of slope, not every node of a mesh. -/
theorem p924_l20 (hp : IntervalPartition c b n u) (f : ℝ × ℝ → ℝ) (y : ℝ)
    (hi : i + 1 < n) :
    let k := EulerPolygon f y u n
    f (u i, k (u i)) ≠ f (u (i + 1), k (u (i + 1))) →
      ¬ DifferentiableAt ℝ k (u (i + 1)) := by
  intro k hne hd
  have hi' := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hl := right_mem_Icc.mpr (hp.2.2.2 i hi').le
  have hr := left_mem_Icc.mpr (hp.2.2.2 _ hi).le
  have ul := uniqueDiffOn_Icc (hp.2.2.2 i hi') _ hl
  have ur := uniqueDiffOn_Icc (hp.2.2.2 _ hi) _ hr
  apply hne
  exact ((eulerCellSlope hp f y hi' hl).derivWithin ul).symm.trans <|
    (hd.derivWithin ul).trans <| (hd.derivWithin ur).symm.trans <|
      (eulerCellSlope hp f y hi hr).derivWithin ur

abbrev EulerGenuineCornerIsNotDifferentiable := @p924_l20

theorem p925_l24 (h : c < b) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M) :
    ∃ n : ℕ, ∃ u : ℕ → ℝ, IntervalPartition c b n u ∧
      (∀ j, u (j + 1) - u j = (b - c) / n) ∧ MeshBelow n u (δ / M) := by
  have hq : 0 < δ / M := div_pos hδ (lt_of_lt_of_le zero_lt_one hM)
  obtain ⟨n, hn, hd⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (b - c)).eventually (gt_mem_nhds hq))).exists
  obtain ⟨hp, hw⟩ := p924_l09 h hn
  exact ⟨n, _, hp, hw, fun j _ => (hw j).trans_lt hd⟩

abbrev FineEqualEulerSubdivision := @p925_l24

end Bruckner.ElementaryRealAnalysis.Chapter13
