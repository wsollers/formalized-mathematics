import Tao.Analysis2.Chapter06.PlanePartials

/-! PDF 154 and 157. Two branches approach the same point
from opposite sides. Arbitrarily near the point their values
differ while the independent coordinate agrees. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Metric Topology

theorem branchingPair {V : Set (RowVector 2)} {z : RowVector 2} (ho : IsOpen V) (hz : z ∈ V)
    {u v : ℝ → RowVector 2} (hu : Continuous u) (hv : Continuous v)
    (ha : u 0 = z) (hb : v 0 = z) :
    ∃ t ∈ Ioo (0:ℝ) 1, u t ∈ V ∧ v t ∈ V := by
  have he : 0 ∈ (u ⁻¹' V) ∩ (v ⁻¹' V) := by simp [ha,hb,hz]
  obtain ⟨δ,hδ,h⟩ := isOpen_iff.mp ((ho.preimage hu).inter (ho.preimage hv)) 0 he
  let t := min (δ/2) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have hs : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨t,⟨ht,(min_le_right _ _).trans_lt (by norm_num)⟩,h ?_⟩
  simpa [mem_ball,Real.dist_eq,abs_of_pos ht] using hs

theorem planePairContinuous {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t : ℝ => (!₂[u t,v t] : RowVector 2)) := by
  apply rowContinuous
  intro i
  fin_cases i <;> simp <;> assumption

theorem p154_l12 {V : Set (RowVector 2)} (ho : IsOpen V) {a : ℝ} (ha : a^2 = 1)
    (hz : !₂[a,0] ∈ V) (U : Set (RowVector 1)) (g : RowVector 1 → ℝ) :
    planeCircle ∩ V ≠ coordinateGraph 1 U g := by
  let x := fun t : ℝ => a * Real.sqrt (1-t^2)
  have hc : Continuous x := by unfold x; fun_prop
  obtain ⟨t,ht,hu,hv⟩ := branchingPair ho hz
    (planePairContinuous hc continuous_id') (planePairContinuous hc continuous_id'.neg)
    (by simp [x]) (by simp [x])
  have he : (x t)^2 = 1-t^2 := by
    rw [show x t = a * Real.sqrt (1-t^2) from rfl,mul_pow,ha,one_mul,
      Real.sq_sqrt (by nlinarith [ht.1,ht.2])]
  have hp : (!₂[x t,t] : RowVector 2) ∈ planeCircle ∩ V :=
    ⟨by simp [planeCircle,he],hu⟩
  have hq : (!₂[x t,-t] : RowVector 2) ∈ planeCircle ∩ V :=
    ⟨by simp [planeCircle,he],hv⟩
  intro hg
  rw [hg] at hp hq
  have h := graphSeparation hp hq (by ext j; fin_cases j; rfl)
  have hf : t = -t := congrArg (fun z : RowVector 2 => z 1) h
  linarith [ht.1]

abbrev CircleEndpointsNotVerticalGraphs := @p154_l12

theorem p157_l28 {V : Set (RowVector 2)} (ho : IsOpen V) (hz : 0 ∈ V)
    (i : Fin 2) (U : Set (RowVector 1)) (g : RowVector 1 → ℝ) :
    {z | z ∈ V ∧ planeConstraint (-1) 0 z = 0} ≠ coordinateGraph i U g := by
  have zero (u v : ℝ) (hu : u = 0) (hv : v = 0) :
      (!₂[u,v] : RowVector 2) = 0 := by ext k; fin_cases k <;> simp [hu,hv]
  intro hg
  fin_cases i
  · obtain ⟨t,ht,hu,hv⟩ := branchingPair ho hz
      (planePairContinuous continuous_id' continuous_id')
      (planePairContinuous continuous_id'.neg continuous_id')
      (zero _ _ rfl rfl) (zero _ _ (neg_zero) rfl)
    have hp : (!₂[t,t] : RowVector 2) ∈ {z | z ∈ V ∧ planeConstraint (-1) 0 z = 0} :=
      ⟨hu,by simp [planeConstraint]⟩
    have hq : (!₂[-t,t] : RowVector 2) ∈ {z | z ∈ V ∧ planeConstraint (-1) 0 z = 0} :=
      ⟨hv,by simp [planeConstraint]⟩
    rw [hg] at hp hq
    have he := graphSeparation hp hq (by ext j; fin_cases j; rfl)
    have hf : t = -t := congrArg (fun z : RowVector 2 => z 0) he
    linarith [ht.1]
  · obtain ⟨t,ht,hu,hv⟩ := branchingPair ho hz
      (planePairContinuous continuous_id' continuous_id')
      (planePairContinuous continuous_id' continuous_id'.neg)
      (zero _ _ rfl rfl) (zero _ _ rfl neg_zero)
    have hp : (!₂[t,t] : RowVector 2) ∈ {z | z ∈ V ∧ planeConstraint (-1) 0 z = 0} :=
      ⟨hu,by simp [planeConstraint]⟩
    have hq : (!₂[t,-t] : RowVector 2) ∈ {z | z ∈ V ∧ planeConstraint (-1) 0 z = 0} :=
      ⟨hv,by simp [planeConstraint]⟩
    rw [hg] at hp hq
    have he := graphSeparation hp hq (by ext j; fin_cases j; rfl)
    have hf : t = -t := congrArg (fun z : RowVector 2 => z 1) he
    linarith [ht.1]

abbrev CrossingNeitherLocalGraph := @p157_l28

end

end Tao.Analysis2.Chapter06
