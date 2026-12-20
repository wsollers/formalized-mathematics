import Lebl.BasicAnalysis2.Chapter10.Green
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Metric Filter
open scoped Topology Matrix ENNReal Classical

lemma graphNull (f : ℝ → ℝ) (c : Continuous f) :
    volume {x : Plane | x 1 = f (x 0)} = 0 := by
  have z : volume {p : ℝ × ℝ | p.2 = f p.1} = 0 := by
    rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null (measurableSet_graph c.measurable)
    exact Eventually.of_forall fun x => measure_singleton (f x)
  rw [← (volume_preserving_finTwoArrow ℝ).map_eq,MeasurableEquiv.map_apply] at z
  exact z

lemma graphFrontier (f : ℝ → ℝ) (c : Continuous f) :
    volume (frontier {x : Plane | f (x 0) < x 1}) = 0 ∧
      volume (frontier {x : Plane | x 1 < f (x 0)}) = 0 := by
  have l := c.comp (continuous_apply (A := fun _ : Fin 2 => ℝ) 0)
  constructor
  · apply measure_mono_null _ (graphNull f c)
    intro x hx
    have w : f (x 0) ≤ x 1 := closure_minimal (fun (z : Plane) p => show f (z 0) ≤ z 1 from le_of_lt p)
      (isClosed_le l (continuous_apply 1)) hx.1
    exact w.eq_or_lt.elim Eq.symm fun h => False.elim
      (hx.2 (interior_maximal Subset.rfl (isOpen_lt l (continuous_apply 1)) h))
  apply measure_mono_null _ (graphNull f c)
  intro x hx
  have w : x 1 ≤ f (x 0) := closure_minimal (fun (z : Plane) p => show z 1 ≤ f (z 0) from le_of_lt p)
    (isClosed_le (continuous_apply 1) l) hx.1
  exact w.eq_or_lt.elim id fun h => False.elim
    (hx.2 (interior_maximal Subset.rfl (isOpen_lt (continuous_apply 1) l) h))

theorem exercise_10_5_3_a {a b : ℝ} {f g : ℝ → ℝ} (d : a ≤ b)
    (c : ContinuousOn f (Icc a b)) (e : ContinuousOn g (Icc a b)) :
    Jordan (Strip a b f g) := by
  let p := fun x => max a (min x b)
  have w (x) : p x ∈ Icc a b := ⟨le_max_left _ _,max_le d (min_le_right _ _)⟩
  have u : Continuous (f ∘ p) := c.comp_continuous (by unfold p; fun_prop) w
  have v : Continuous (g ∘ p) := e.comp_continuous (by unfold p; fun_prop) w
  apply fromBoundary
  · obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    obtain ⟨D,k⟩ := isCompact_Icc.exists_bound_of_continuousOn e
    apply (isCompact_Icc (a := (![a,-C] : Plane)) (b := ![b,D])).isBounded.subset
    intro x hx
    have r := Ioo_subset_Icc_self hx.1
    have l := (abs_le.mp (show |f (x 0)| ≤ C by simpa using h _ r)).1
    have m := (abs_le.mp (show |g (x 0)| ≤ D by simpa using k _ r)).2
    exact ⟨fun i => by fin_cases i; exact hx.1.1.le; exact l.trans hx.2.1.le,
      fun i => by fin_cases i; exact hx.1.2.le; exact hx.2.2.le.trans m⟩
  let A := {x : Plane | a < x 0}
  let B := {x : Plane | x 0 < b}
  have m : Convex ℝ A := by
    intro x hx y hy r t hr ht rt
    change a < r*x 0+t*y 0
    rcases hr.eq_or_lt with h|h
    · subst r; simpa [show t = 1 by linarith] using (show a < y 0 from hy)
    linarith [mul_lt_mul_of_pos_left (show a < x 0 from hx) h,
      mul_le_mul_of_nonneg_left (show a < y 0 from hy).le ht,congrArg (fun q => q*a) rt]
  have n : Convex ℝ B := by
    intro x hx y hy r t hr ht rt
    change r*x 0+t*y 0 < b
    rcases hr.eq_or_lt with h|h
    · subst r; simpa [show t = 1 by linarith] using (show y 0 < b from hy)
    linarith [mul_lt_mul_of_pos_left (show x 0 < b from hx) h,
      mul_le_mul_of_nonneg_left (show y 0 < b from hy).le ht,congrArg (fun q => q*b) rt]
  have q : Strip a b f g = (A ∩ B) ∩
      ({x | (f ∘ p) (x 0) < x 1} ∩ {x | x 1 < (g ∘ p) (x 0)}) := by
    ext x
    by_cases k : x 0 ∈ Ioo a b
    · have l : p (x 0) = x 0 := by simp [p,min_eq_left k.2.le,max_eq_right k.1.le]
      simp [A,B,Strip,p126_l09,k,k.1,k.2,l]
    simp [A,B,Strip,p126_l09,mem_Ioo] at k ⊢; exact fun u v => (v.not_ge (k u)).elim
  rw [q]
  exact null_frontier_inter (null_frontier_inter (m.addHaar_frontier volume) (n.addHaar_frontier volume))
    (null_frontier_inter (graphFrontier _ u).1 (graphFrontier _ v).2)
abbrev GraphStripJordan := @exercise_10_5_3_a -- 127:21-23 Clamp the two endpoint functions; the only boundary contributions are two lines and two null graphs.
abbrev p126_l15 := @exercise_10_5_3_a
abbrev StripMeasurable := @p126_l15 -- 126:7-15 Jordan measurability does not need any strict separation at the end fibers.

theorem proposition_10_5_8_counterexample :
    let s := Strip 0 1 (fun _ => 0) (fun _ => 1)
    let f := fun x : Plane => (x 0)⁻¹
    Jordan s ∧ ContinuousOn f s ∧ ¬OnRegion s f := by
  intro s f
  have j : Jordan s := exercise_10_5_3_a zero_le_one continuousOn_const continuousOn_const
  refine ⟨j,(continuous_apply 0).continuousOn.inv₀ (fun _ h => h.1.1.ne'),fun r => ?_⟩
  obtain ⟨C,h,k⟩ := ((regionChar j).mp r).1
  have a : 0 < C+2 := by linarith
  have b : (C+2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have w := k ![(C+2)⁻¹,1/2] ⟨⟨inv_pos.mpr a,b⟩,by norm_num⟩
  simp [f,abs_of_pos a] at w
  linarith
abbrev UnboundedStrip := proposition_10_5_8_counterexample -- 126:15-25 Reciprocal abscissa on the open unit square is continuous but has no proper Riemann integral there.

def p127_l32 (r a b : ℕ → ℝ) :=
  (∀ i, 0 ≤ a i ∧ a i < r i ∧ r i < b i ∧ b i ≤ 1) ∧
    (∑' i, ENNReal.ofReal (b i-a i)) < ENNReal.ofReal (1/2)
abbrev SmallIntervals := p127_l32 -- 127:31-36 The total interval cost is strictly less than half the unit length.
abbrev holes (a b : ℕ → ℝ) := ⋃ i, Ioo (a i) (b i)
variable {r a b : ℕ → ℝ}
theorem exercise_10_5_4_a (h : ∀ i, r i ∈ Ioo (0:ℝ) 1) :
    ∃ a b, SmallIntervals r a b := by
  obtain ⟨δ,p,k⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.ofReal_pos.mpr (show (0:ℝ) < 1/2 by norm_num)).ne' ℕ
  let d := fun i => min ((δ i : ℝ)/2) (min (r i) (1-r i))
  have l (i) : 0 < d i := lt_min (half_pos (NNReal.coe_pos.mpr (p i)))
    (lt_min (h i).1 (sub_pos.mpr (h i).2))
  refine ⟨fun i => r i-d i,fun i => r i+d i,fun i => ?_,lt_of_le_of_lt
    (ENNReal.tsum_le_tsum fun i => ?_) k⟩
  · have w := (min_le_right ((δ i : ℝ)/2) (min (r i) (1-r i)))
    have m : d i ≤ r i := w.trans (min_le_left _ _)
    have n : d i ≤ 1-r i := w.trans (min_le_right _ _)
    constructor; exact sub_nonneg.mpr m
    exact ⟨sub_lt_self _ (l i),lt_add_of_pos_right _ (l i),by linarith⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith [show d i ≤ (δ i:ℝ)/2 from min_le_left _ _])
abbrev AllocateIntervals := @exercise_10_5_4_a -- 127:31-37 Give each enumerated point a positive summable budget truncated at both ends.

theorem exercise_10_5_4_b (p : SmallIntervals r a b) (d : Ioo (0:ℝ) 1 ⊆ closure (range r)) :
    frontier (holes a b) = Icc 0 1 \ holes a b := by
  have z : IsOpen (holes a b) := isOpen_iUnion fun _ => isOpen_Ioo
  rw [frontier,z.interior_eq]
  have k : holes a b ⊆ Icc 0 1 := iUnion_subset fun i _ h =>
    ⟨(p.1 i).1.trans h.1.le,h.2.le.trans (p.1 i).2.2.2⟩
  have m : range r ⊆ holes a b := forall_mem_range.mpr fun i =>
    mem_iUnion.mpr ⟨i,(p.1 i).2.1,(p.1 i).2.2.1⟩
  have e : Icc (0:ℝ) 1 ⊆ closure (holes a b) := by
    rw [← closure_Ioo zero_ne_one]
    exact closure_minimal (d.trans (closure_mono m)) isClosed_closure
  rw [Subset.antisymm (closure_minimal k isClosed_Icc) e]
abbrev FatFrontier := @exercise_10_5_4_b -- 127:38-38 Density of the enumerated rationals makes the closure the entire unit interval.

theorem exercise_10_5_4_c (p : SmallIntervals r a b) (d : Ioo (0:ℝ) 1 ⊆ closure (range r)) :
    volume (frontier (holes a b)) ≠ 0 ∧
    ¬Jordan ((Homeomorph.funUnique (Fin 1) ℝ) ⁻¹' holes a b) := by
  have z : volume (frontier (holes a b)) ≠ 0 := by
    intro h
    rw [exercise_10_5_4_b p d] at h
    have l : volume (holes a b) < ENNReal.ofReal (1/2) :=
      (measure_iUnion_le _).trans_lt (by simpa [Real.volume_Ioo] using p.2)
    have k : Icc (0:ℝ) 1 ⊆ holes a b ∪ (Icc 0 1 \ holes a b) := by
      intro x hx; by_cases m : x ∈ holes a b <;> simp [m,hx]
    have v := (measure_mono (μ := volume) k).trans (measure_union_le _ _)
    rw [h,add_zero,Real.volume_Icc,sub_zero] at v
    exact l.not_ge ((ENNReal.ofReal_le_ofReal (by norm_num : (1:ℝ)/2 ≤ 1)).trans v)
  refine ⟨z,fun j => z ?_⟩
  have e := nullBoundary j
  rw [← Homeomorph.preimage_frontier] at e
  rw [← (volume_preserving_funUnique (Fin 1) ℝ).map_eq,MeasurableEquiv.map_apply]
  exact e
abbrev DenseOpenNotJordan := @exercise_10_5_4_c -- 127:39-39 A null boundary would force the open union to have length at least one.

def p127_l40 (a b : ℕ → ℝ) :=
  (holes a b ×ˢ Ioo (0:ℝ) 2) ∪ (Ioo (0:ℝ) 1 ×ˢ Ioo (1:ℝ) 2)
abbrev Comb := p127_l40 -- 127:40-43 Connect the vertical strips by an open horizontal band.

theorem exercise_10_5_4_d (p : SmallIntervals r a b) (d : Ioo (0:ℝ) 1 ⊆ closure (range r)) :
    let W := (Homeomorph.finTwoArrow : Plane ≃ₜ ℝ × ℝ) ⁻¹' Comb a b
    IsOpen W ∧ Bornology.IsBounded W ∧ IsConnected W ∧ ¬Jordan W := by
  let e : Plane ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow
  let B := Ioo (0:ℝ) 1 ×ˢ Ioo (1:ℝ) 2
  let A := fun i => Ioo (a i) (b i) ×ˢ Ioo (0:ℝ) 2
  have o : IsOpen (holes a b) := isOpen_iUnion fun i => isOpen_Ioo
  have u : IsOpen (Comb a b) := (o.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)
  have k : holes a b ⊆ Ioo 0 1 := iUnion_subset fun i _ h =>
    ⟨(p.1 i).1.trans_lt h.1,h.2.trans_le (p.1 i).2.2.2⟩
  intro W
  refine ⟨u.preimage e.continuous,?_,?_,fun j => ?_⟩
  · apply (isCompact_Icc (a := (0:Plane)) (b := ![1,2])).isBounded.subset
    intro x hx
    have t : x 0 ∈ Ioo (0:ℝ) 1 ∧ x 1 ∈ Ioo (0:ℝ) 2 := by
      rcases hx with h|h
      · exact ⟨k h.1,h.2⟩
      exact ⟨h.1,lt_trans zero_lt_one h.2.1,h.2.2⟩
    exact ⟨fun i => by fin_cases i; exact t.1.1.le; exact t.2.1.le,
      fun i => by fin_cases i; exact t.1.2.le; exact t.2.2.le⟩
  · have c : IsConnected B := (isConnected_Ioo zero_lt_one).prod (isConnected_Ioo (by norm_num))
    have h (i) : IsConnected (A i ∪ B) := by
      obtain ⟨l,m,n,t⟩ := p.1 i
      have q : IsConnected (A i) :=
        (isConnected_Ioo (m.trans n)).prod (isConnected_Ioo (by norm_num))
      exact q.union ⟨(r i,3/2),⟨⟨m,n⟩,by norm_num⟩,⟨l.trans_lt m,n.trans_le t⟩,by norm_num⟩ c
    obtain ⟨x,hx⟩ := c.nonempty
    have z : IsConnected (Comb a b) := by
      refine ⟨⟨x,Or.inr hx⟩,?_⟩
      have eq : Comb a b = ⋃ i, A i ∪ B := by
        rw [← iUnion_union]
        congr 1
        ext y; simp [Comb,p127_l40,A,B,holes,exists_and_right]
      rw [eq]
      exact isPreconnected_iUnion ⟨x,mem_iInter.mpr fun _ => Or.inr hx⟩
        (fun i => (h i).isPreconnected)
    have v : W = e.symm '' Comb a b := by
      change e ⁻¹' Comb a b = _
      exact (e.symm.image_eq_preimage_symm _).symm
    rw [v]; exact z.image _ e.symm.continuous.continuousOn
  have z : volume (frontier (Comb a b)) = 0 := by
    have h := nullBoundary j
    change volume (frontier (e ⁻¹' Comb a b)) = 0 at h
    rw [← e.preimage_frontier] at h
    rw [← (volume_preserving_finTwoArrow ℝ).map_eq,MeasurableEquiv.map_apply]
    exact h
  have m : frontier (holes a b) ×ˢ Ioo (0:ℝ) 1 ⊆ frontier (Comb a b) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [frontier,o.interior_eq] at hx
    rw [frontier,u.interior_eq]
    refine ⟨closure_mono (subset_union_left (s := holes a b ×ˢ Ioo (0:ℝ) 2)) ?_,?_⟩
    · rw [closure_prod_eq]
      exact ⟨hx.1,subset_closure ⟨hy.1,hy.2.trans (by norm_num)⟩⟩
    exact fun h => h.elim (fun q => hx.2 q.1) (fun q => hy.2.not_ge q.2.1.le)
  have l := measure_mono_null m z
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one] at l
  exact (exercise_10_5_4_c p d).1 l
abbrev ConnectedNotJordan := @exercise_10_5_4_d -- 127:40-43 The upper band meets each tooth while the lower half retains a positive-area boundary.

end Lebl.BasicAnalysis2.Chapter10
