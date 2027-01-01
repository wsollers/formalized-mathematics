import Kinsey.TopologyOfSurfaces.Chapter03.Bases
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set TopologicalSpace Metric
open scoped Topology
noncomputable section

def boxes (edge : ℝ → ℝ → Set ℝ) : Set (Set ℂ) :=
  {U | ∃ z : ℂ, ∃ a > 0, ∃ b > 0,
    U = {w : ℂ | w.re ∈ edge (z.re - a) (z.re + a) ∧
                  w.im ∈ edge (z.im - b) (z.im + b)}}

theorem exercise_3_6_counterexample :
    ∃ U ∈ boxes Icc, ¬ IsOpen U := by
  refine ⟨_, ⟨0,1,one_pos,1,one_pos,rfl⟩, fun h => ?_⟩
  have hh := h.preimage Complex.continuous_ofReal
  have he : Complex.ofReal ⁻¹' {w : ℂ | w.re ∈ Icc ((0 : ℂ).re - 1) ((0 : ℂ).re + 1) ∧
      w.im ∈ Icc ((0 : ℂ).im - 1) ((0 : ℂ).im + 1)} = Icc (-1 : ℝ) 1 := by
    ext x
    simp
  rw [he] at hh
  have h1 : (1 : ℝ) ∈ interior (Icc (-1 : ℝ) 1) := by
    rw [hh.interior_eq]
    exact ⟨by norm_num, le_rfl⟩
  rw [interior_Icc] at h1
  exact lt_irrefl _ h1.2
abbrev InclusiveBoxNotEuclideanOpen := exercise_3_6_counterexample

theorem figure_3_2 :
    boxes Ioo = preimage Complex.equivRealProdCLM.toHomeomorph ''
      image2 (· ×ˢ ·) (definition_3_2 ℝ) (definition_3_2 ℝ) := by
  ext U
  constructor
  · rintro ⟨z,a,ha,b,hb,rfl⟩
    refine ⟨_, ⟨ball z.re a, ⟨z.re,a,ha,rfl⟩, ball z.im b, ⟨z.im,b,hb,rfl⟩, rfl⟩, ?_⟩
    rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    rfl
  · rintro ⟨_,⟨_,⟨x,a,ha,rfl⟩,_,⟨y,b,hb,rfl⟩,rfl⟩,rfl⟩
    refine ⟨⟨x,y⟩,a,ha,b,hb,?_⟩
    rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    rfl
abbrev RectanglesFromIntervals := figure_3_2

theorem exercise_3_6_corrected :
    -- strict bounds because of Errata Kinsey-024
    IsTopologicalBasis (boxes Ioo) ∧ definition_3_9 (definition_3_2 ℂ) (boxes Ioo) := by
  have h := (exercise_3_2 ℝ).1
  have b : IsTopologicalBasis (boxes Ioo) := by
    rw [figure_3_2]
    exact (h.prod h).isInducing Complex.equivRealProdCLM.toHomeomorph.isInducing
  exact ⟨b, (exercise_3_2 ℂ).1.eq_generateFrom.symm.trans b.eq_generateFrom⟩
abbrev StrictBoxesGiveEuclideanTopology := exercise_3_6_corrected

def p046_l22 : Set (Set ℝ) := {U | ∃ a b, a < b ∧ U = Ico a b}
abbrev HalfOpenIntervals := p046_l22

def lowerLine : TopologicalSpace ℝ := generateFrom p046_l22

theorem p046_l22_basis : @IsTopologicalBasis ℝ lowerLine p046_l22 := by
  apply (p043_l24 p046_l22).mp
  constructor
  · intro x
    exact ⟨Ico x (x + 1), ⟨x,x+1,by linarith,rfl⟩,le_rfl,by linarith⟩
  · rintro _ ⟨a,b,_,rfl⟩ _ ⟨c,d,_,rfl⟩ x ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    have h := lt_min hb hd
    exact ⟨Ico x (min b d), ⟨x,_,h,rfl⟩, ⟨le_rfl,h⟩, fun _ hy =>
      ⟨⟨ha.trans hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩,
       ⟨hc.trans hy.1, lt_of_lt_of_le hy.2 (min_le_right _ _)⟩⟩⟩
abbrev LowerLimitBasis := p046_l22_basis

lemma lower_open {a b : ℝ} (h : a < b) : IsOpen[lowerLine] (Ico a b) := by
  letI := lowerLine
  exact p046_l22_basis.isOpen ⟨a,b,h,rfl⟩

theorem p046_l26 :
    IsOpen[lowerLine] (Ico (0 : ℝ) 1) ∧
    (∀ ε : ℝ, 0 < ε → ¬ Ioo (-ε) ε ⊆ Ico (0 : ℝ) 1) ∧
    lowerLine ≠ (inferInstance : TopologicalSpace ℝ) := by
  have h (ε : ℝ) (hε : 0 < ε) (e : Ioo (-ε) ε ⊆ Ico (0 : ℝ) 1) : False := by
    have bad := (e (show -ε / 2 ∈ Ioo (-ε) ε from ⟨by linarith, by linarith⟩)).1
    linarith
  refine ⟨lower_open zero_lt_one,h,fun e => ?_⟩
  have ho := lower_open (a := 0) (b := 1) zero_lt_one
  rw [e] at ho
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho 0 ⟨le_rfl,zero_lt_one⟩
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hs
  exact h r hr hs
abbrev HalfOpenNotUsual := p046_l26

variable (X : Type*) [TopologicalSpace X]

theorem p047_l05 [DiscreteTopology X] :
    IsTopologicalBasis {U : Set X | U.Nonempty} ∧
    ∀ U : Set X, IsOpen U ∧ IsClosed U := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ _ => isOpen_discrete _) ?_,
    fun U => ⟨isOpen_discrete U,isClosed_discrete U⟩⟩
  exact fun x _ hx _ => ⟨{x},singleton_nonempty x,mem_singleton x,singleton_subset_iff.mpr hx⟩
abbrev DiscreteNonemptyBasis := p047_l05

theorem p047_l09 [IndiscreteTopology X] :
    IsTopologicalBasis ({univ} : Set (Set X)) ∧ ∀ U : Set X,
      (IsOpen U ↔ U = ∅ ∨ U = univ) ∧ (IsClosed U ↔ U = ∅ ∨ U = univ) := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds ?_ ?_, fun U =>
    ⟨IndiscreteTopology.isOpen_iff U,IndiscreteTopology.isClosed_iff U⟩⟩
  · rintro _ rfl
    exact isOpen_univ
  · intro x U hx h
    rcases (IndiscreteTopology.isOpen_iff U).mp h with rfl | rfl
    · exact hx.elim
    · exact ⟨univ,rfl,mem_univ _,Subset.rfl⟩
abbrev IndiscreteUniversalBasis := p047_l09

end
end Kinsey.TopologyOfSurfaces.Chapter03
