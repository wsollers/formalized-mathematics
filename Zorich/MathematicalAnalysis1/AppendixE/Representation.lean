import Zorich.MathematicalAnalysis1.AppendixE.Mass
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Compact

namespace Zorich.MathematicalAnalysis1.AppendixE
noncomputable section
open Chapter06 ExaminationTopics Set Filter Topology
open scoped BoundedContinuousFunction
variable {a b : ℝ}

-- A second copy with the discrete topology permits discontinuous step approximants.
private structure Site (a b : ℝ) where
  point : Icc a b

private instance : TopologicalSpace (Site a b) := ⊥
private instance : DiscreteTopology (Site a b) := ⟨rfl⟩
private abbrev Steps (a b : ℝ) := Site a b →ᵇ ℝ

private def copyToSteps (a b : ℝ) : C(Icc a b, ℝ) →ₗᵢ[ℝ] Steps a b where
  toFun f := BoundedContinuousFunction.mkOfBound
    ⟨fun x => f x.point,continuous_of_discreteTopology⟩ (2 * ‖f‖)
    (fun x y => f.dist_le_two_norm x.point y.point)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x =>
        f.norm_coe_le_norm x.point
    · suffices bound : ∀ G : Steps a b, (∀ x, G x = f x.point) → ‖f‖ ≤ ‖G‖ from
        bound _ (fun _ => rfl)
      intro G eqG
      apply (f.norm_le (norm_nonneg G)).mpr
      intro x
      rw [← eqG (⟨x⟩ : Site a b)]
      exact G.norm_coe_le_norm _

-- The first cut includes a, but the initial cumulative function itself is zero.
private def prefixStep (a b t : ℝ) : Steps a b :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => if a < t ∧ (x.point : ℝ) ≤ t then 1 else 0,continuous_of_discreteTopology⟩
    1 (by intro x y; dsimp; split_ifs <;> norm_num [Real.dist_eq])

private def approximate (f : ℝ → ℝ) (q : Tagged a b) : Steps a b :=
  ∑ i ∈ Finset.range q.p.n, f (q.t i) •
    (prefixStep a b (q.p.x (i+1)) - prefixStep a b (q.p.x i))

private lemma stepValue (f : ℝ → ℝ) (q : Tagged a b) (x : Site a b) :
    ∃ t ∈ Icc a b, dist t (x.point : ℝ) ≤ Mesh q.p ∧ approximate f q x = f t := by
  let z : ℝ := x.point
  have hz : z ∈ Icc a b := x.point.property
  obtain ⟨i,hi,l,r⟩ : ∃ i < q.p.n, (q.p.x i < z ∨ q.p.x i = a ∧ z = a) ∧
      z ≤ q.p.x (i+1) := by
    rcases hz.1.eq_or_lt with e | h
    · exact ⟨0,q.p.pos,Or.inr ⟨q.p.first,e.symm⟩,
        (e.symm.trans q.p.first.symm).le.trans (q.p.inc 0 q.p.pos).le⟩
    obtain ⟨i,u,v⟩ := locate q.p (show z ∈ Ioc a b from ⟨h,hz.2⟩)
    exact ⟨i,u,Or.inl v.1,v.2⟩
  have u : q.p.x i ≤ z := l.elim (·.le) (fun h => le_of_eq (h.1.trans h.2.symm))
  refine ⟨q.t i,inside q.p hi (q.mem i hi),?_,?_⟩
  · change dist _ z ≤ _
    apply le_trans _ (width_le q.p hi)
    rw [Real.dist_eq,abs_le]
    unfold dx
    constructor <;> linarith [(q.mem i hi).1,(q.mem i hi).2]
  have P (j : ℕ) : prefixStep a b (q.p.x j) x =
      if a < q.p.x j ∧ z ≤ q.p.x j then 1 else 0 := rfl
  have lo (j : ℕ) (h : j ≤ i) : prefixStep a b (q.p.x j) x = 0 := by
    rw [P, if_neg]
    have m := nodes q.p h hi.le
    rintro ⟨v,w⟩
    rcases l with e | ⟨e,_⟩ <;> linarith
  have up (j : ℕ) (h : i < j) (hj : j ≤ q.p.n) : prefixStep a b (q.p.x j) x = 1 := by
    have m := nodes q.p h hj
    rw [P,if_pos ⟨((node_mem q.p hi.le).1.trans_lt (q.p.inc i hi)).trans_le m,r.trans m⟩]
  let ev : Steps a b →ₗ[ℝ] ℝ :=
    { toFun := fun v => v x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change ev (approximate f q) = _
  rw [approximate, map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [map_smul,map_sub]
    change f (q.t i) • (prefixStep a b (q.p.x (i+1)) x - prefixStep a b (q.p.x i) x) = _
    rw [up (i+1) (by omega) hi,lo i le_rfl]; simp
  intro j hj ne
  have k := Finset.mem_range.mp hj
  rw [map_smul,map_sub]
  change f (q.t j) • (prefixStep a b (q.p.x (j+1)) x - prefixStep a b (q.p.x j) x) = _
  rcases lt_or_gt_of_ne ne with h | h
  · rw [lo (j+1) h,lo j h.le]; simp
  · rw [up (j+1) (by omega) k,up j h k.le]; simp

theorem p603_l40 (hab : a < b) (L : C(Icc a b, ℝ) →L[ℝ] ℝ) :
    ∃ g : ℝ → ℝ, ∀ f : ℝ → ℝ, ∀ h : ContinuousOn f (Icc a b),
      topic_2_1_9 f g a b (L ⟨fun x => f x,continuousOn_iff_continuous_restrict.mp h⟩) := by
  let T := copyToSteps a b
  let E := T.equivRange
  obtain ⟨A,hA,_⟩ := exists_extension_norm_eq (LinearMap.range T.toLinearMap)
    (L.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have ext (v : C(Icc a b,ℝ)) : A (T v) = L v := by
    have H := hA (E v)
    change A (T v) = L (E.symm (E v)) at H
    rwa [E.symm_apply_apply] at H
  refine ⟨fun t => A (prefixStep a b t),fun f h => ⟨hab,?_⟩⟩
  let v : C(Icc a b,ℝ) := ⟨fun x => f x,continuousOn_iff_continuous_restrict.mp h⟩
  have lim : Tendsto (approximate f) (FineFilter a b) (𝓝 (T v)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨δ,d,H⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous h) _ (half_pos he)
    refine fine_basis.eventually_iff.mpr ⟨δ,d,fun q hq => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply (BoundedContinuousFunction.norm_le (half_pos he).le).mpr
    intro x
    obtain ⟨t,ht,U,V⟩ := stepValue f q x
    change ‖approximate f q x - f x.point‖ ≤ _
    rw [V, ← dist_eq_norm]
    exact (H t ht _ x.point.property (U.trans_lt hq)).le
  change Tendsto _ _ (𝓝 (L v))
  rw [← ext]
  apply ((A.continuous.tendsto _).comp lim).congr
  intro q
  simp [Function.comp_def, approximate, weightedSum, map_sum,map_smul,map_sub]
abbrev ContinuousFunctionalAsStieltjes := @p603_l40

open MeasureTheory

def cumulative (μ : Measure (Icc a b)) (t : ℝ) :=
  μ.real {x : Icc a b | a < t ∧ (x : ℝ) ≤ t}

theorem p599_l78_measure (hab : a < b) (μ : Measure (Icc a b)) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    topic_2_1_9 f (cumulative μ) a b (∫ x : Icc a b, f x ∂μ) := by
  let P (t : ℝ) := {x : Icc a b | a < t ∧ (x : ℝ) ≤ t}
  have meas (t : ℝ) : MeasurableSet (P t) := by
    by_cases h : a < t
    · simp only [P,h,true_and]
      change MeasurableSet ((fun x : Icc a b => (x : ℝ)) ⁻¹' Iic t)
      exact (measurableSet_Iic (a := t)).preimage
        (measurable_subtype_coe : Measurable (fun x : Icc a b => (x : ℝ)))
    simp [P,h]
  let v (t : ℝ) := (P t).indicator (fun _ => (1 : ℝ))
  have cut (t : ℝ) (x : Icc a b) : v t x = prefixStep a b t ⟨x⟩ := by
    change v t x = if a < t ∧ (x : ℝ) ≤ t then 1 else 0
    split_ifs with u
    · exact indicator_of_mem (show x ∈ P t from u) _
    · exact indicator_of_notMem (show x ∉ P t from u) _
  have I (t) : Integrable (v t) μ := (integrable_const _).indicator (meas t)
  have V (t) : (∫ x, v t x ∂μ) = cumulative μ t := integral_indicator_one (meas t)
  let F (q : Tagged a b) (i : ℕ) (x : Icc a b) :=
    f (q.t i) * (v (q.p.x (i+1)) x - v (q.p.x i) x)
  let S (q : Tagged a b) (x : Icc a b) := ∑ i ∈ Finset.range q.p.n, F q i x
  have G (q : Tagged a b) (i) (_ : i ∈ Finset.range q.p.n) : Integrable (F q i) μ :=
    ((I _).sub (I _)).const_mul _
  have B (q : Tagged a b) : (∫ x, S q x ∂μ) = weightedSum f (cumulative μ) q := by
    unfold S weightedSum
    rw [integral_finsetSum _ (G q)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [F]; rw [integral_const_mul,integral_sub (I _) (I _),V,V]
  have J : Integrable (fun x : Icc a b => f x) μ :=
    (continuousOn_iff_continuous_restrict.mp hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hab,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  let η := ε / (μ.real univ + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,d,H⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  refine fine_basis.eventually_iff.mpr ⟨δ,d,fun q hq => ?_⟩
  rw [← B,dist_eq_norm,← integral_sub (integrable_finsetSum _ (G q)) J]
  refine (norm_integral_le_of_norm_le_const (C := η) (Eventually.of_forall ?_)).trans_lt ?_
  · intro x
    obtain ⟨t,ht,l,e⟩ := stepValue f q ⟨x⟩
    have val : S q x = f t := by
      let ev : Steps a b →ₗ[ℝ] ℝ :=
        { toFun := fun v => v ⟨x⟩, map_add' := by intros; rfl, map_smul' := by intros; rfl }
      change ev (approximate f q) = _ at e
      rw [approximate,map_sum] at e
      refine Eq.trans (Finset.sum_congr rfl ?_) e
      intro i _
      dsimp only [F]; rw [cut,cut,map_smul,map_sub] <;> rfl
    change ‖S q x - f x‖ ≤ η
    rw [val,← dist_eq_norm]
    exact (H _ ht _ x.property (l.trans_lt hq)).le
  · have e : η * (μ.real univ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
abbrev CumulativeMassTaggedLimit := @p599_l78_measure

end
end Zorich.MathematicalAnalysis1.AppendixE
