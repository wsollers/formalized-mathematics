import Laures.ABasicCourseInTopology.Chapter04.Mapping
import Laures.ABasicCourseInTopology.Chapter02.Pushout
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.LocallyFinite

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Filter Topology Chapter02

def integersInLine := range ((↑) : ℤ → ℝ)
def seamProjection := Prod.map (collapseMap integersInLine) (id : ℚ → ℚ)

private theorem irrationalWindow (n : ℕ) :
    ∃ r, Irrational r ∧ 0 < r ∧ r < 1 / (n + 1 : ℝ) := exists_irrational_btwn (by positivity)
private def center (n : ℕ) : ℝ := (irrationalWindow n).choose

-- A graph over the rationals gets arbitrarily close to its integer but never hits it.
private def sheet (n : ℕ) : Set (ℝ × ℚ) :=
  {z | z.1 = n + min (1/2 : ℝ) |(z.2 : ℝ) - center n|}
private def curtain := ⋃ n, sheet n

private theorem closedCurtain : IsClosed curtain := by
  have h : LocallyFinite sheet := by
    intro z
    obtain ⟨N,hN⟩ := exists_nat_gt z.1
    refine ⟨Prod.fst ⁻¹' Iio (N : ℝ),
      (isOpen_Iio.preimage continuous_fst).mem_nhds hN, (finite_Iio N).subset ?_⟩
    rintro n ⟨⟨x,y⟩, he, hx⟩
    change x = (n : ℝ) + min (1/2 : ℝ) |(y : ℝ) - center n| at he
    change x < (N : ℝ) at hx
    have nonneg : 0 ≤ min (1/2 : ℝ) |(y : ℝ) - center n| :=
      le_min (by norm_num) (abs_nonneg _)
    have hn : (n : ℝ) < N := by linarith
    exact mem_Iio.mpr (Nat.cast_lt.mp hn)
  exact h.isClosed_iUnion fun n => isClosed_eq continuous_fst
    (continuous_const.add (continuous_const.min
      (((Rat.continuous_coe_real.comp continuous_snd).sub continuous_const).abs)))

private theorem avoidsSeam {x : ℝ} {q : ℚ} (h : (x,q) ∈ curtain) : x ∉ integersInLine := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  rintro ⟨m,rfl⟩
  change (m : ℝ) = n + min (1/2 : ℝ) |(q : ℝ) - center n| at hn
  have hp : 0 < |(q : ℝ) - center n| :=
    abs_pos.mpr (sub_ne_zero.mpr (((irrationalWindow n).choose_spec.1.ne_rat q).symm))
  have h₁ : (n : ℝ) < m := by linarith [lt_min (by norm_num : (0 : ℝ) < 1/2) hp]
  have h₂ : (m : ℝ) < n + 1 := by linarith [min_le_left (1/2 : ℝ) |(q : ℝ) - center n|]
  have h₃ : (n : ℤ) < m := by exact_mod_cast h₁
  have h₄ : m < (n : ℤ) + 1 := by exact_mod_cast h₂
  omega

private theorem saturatedCurtain : seamProjection ⁻¹' (seamProjection '' curtain) = curtain := by
  apply Subset.antisymm _ (subset_preimage_image _ _)
  rintro ⟨x,q⟩ ⟨⟨y,r⟩, hy, he⟩
  have h : r = q := congrArg Prod.snd he
  have h' := (example_2_4_16_kernel integersInLine y x).mp (congrArg Prod.fst he)
  obtain rfl := h'.resolve_right (fun e => avoidsSeam hy e.1)
  exact h ▸ hy

private theorem notClosedCurtain : ¬ IsClosed (seamProjection '' curtain) := by
  let p := collapseMap integersInLine
  have hz : (0 : ℝ) ∈ integersInLine := ⟨0, by simp⟩
  have hmiss : (p 0, (0 : ℚ)) ∉ seamProjection '' curtain := by
    intro h
    apply avoidsSeam (x := 0) (q := 0) _ hz
    rw [← saturatedCurtain]
    exact h
  intro h
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (h.isOpen_compl.mem_nhds hmiss)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hc : 0 < center n ∧ center n < ε := by
    have h' := (irrationalWindow n).choose_spec.2
    exact ⟨h'.1,h'.2.trans ((div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      (by nlinarith [(div_lt_iff₀ he).mp hn]))⟩
  have hp : p (n : ℝ) = p 0 :=
    collapseSame integersInLine (show (n : ℝ) ∈ integersInLine from ⟨n,by simp⟩) hz
  have ha : p ⁻¹' A ∈ 𝓝 (n : ℝ) := p.continuous.continuousAt (by rw [hp]; exact hA)
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hc.2 (lt_add_of_pos_right (center n) hd))
  let x : ℝ := n + min (1/2 : ℝ) |(q : ℝ) - center n|
  have hx : x ∈ Metric.ball (n : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [x]
    rw [add_sub_cancel_left, abs_of_nonneg (le_min (by norm_num) (abs_nonneg _))]
    exact (min_le_right _ _).trans_lt (by rw [abs_of_pos (sub_pos.mpr hq)]; linarith [lt_min_iff.mp hq'])
  have hy : q ∈ Metric.ball (0 : ℚ) ε := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos (hc.1.trans hq)]
    exact (lt_min_iff.mp hq').1
  exact hAB (show (p x,q) ∈ A ×ˢ B from ⟨hδ hx,hε hy⟩)
    ⟨(x,q), mem_iUnion.mpr ⟨n,rfl⟩, rfl⟩

theorem exercise_4_4_81_closed : ¬ IsClosedMap seamProjection :=
  fun h => notClosedCurtain (h _ closedCurtain)
abbrev RationalProductNotClosed := exercise_4_4_81_closed

theorem exercise_4_4_81_quotient : ¬ IsQuotientMap seamProjection := by
  intro h
  apply notClosedCurtain
  rw [← h.isCoinducing.isClosed_preimage, saturatedCurtain]
  exact closedCurtain
abbrev RationalProductNotQuotient := exercise_4_4_81_quotient

end Laures.ABasicCourseInTopology.Chapter04
