import Tao.Analysis2.Chapter07.FaceCover

/-! Exercise 7.2.4, PDF 168. The finite covers of the coordinate
faces have total price tending to zero. The boundary is contained
in a finite union of translates of those faces. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Filter Topology
open scoped ENNReal

variable {n : ℕ} {H : Set (Coordinates n) → Prop} {m : Set (Coordinates n) → ℝ≥0∞}

theorem p168_l46 (g : MeasureGoal H m) (i : Fin n) : m (zeroFace i) = 0 := by
  have ht : Tendsto (fun q : ℕ => ENNReal.ofReal ((2:ℝ)^n / q)) atTop (𝓝 0) := by
    have h : Tendsto (fun q : ℕ => (2:ℝ)^n / q) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp h
  refine le_antisymm (ge_of_tendsto ht ?_) bot_le
  filter_upwards [eventually_gt_atTop 0] with q hq
  obtain ⟨t,hcov⟩ := faceCover i hq
  have hm := g.translateCover t (g.borel _ (.inr (faceClosed i))) (g.inside _) hcov
  exact hm.trans ((mul_le_mul_right (p168_l43 g hq) _).trans (facePrice i hq))

abbrev CoordinateFaceNull := @p168_l46

def cubeFaces (i : Fin n) (r : ℝ) :=
  zeroFace i ∪ translate (Pi.single i r) (zeroFace i)

theorem faceUnionNull (g : MeasureGoal H m) (i : Fin n) (r : ℝ) :
    H (cubeFaces i r) ∧ m (cubeFaces i r) = 0 := by
  have hz := g.borel _ (.inr (faceClosed i))
  obtain ⟨ht,he⟩ := g.shift (Pi.single i r) _ hz
  let A (b : Bool) := cond b (zeroFace i) (translate (Pi.single i r) (zeroFace i))
  have hm : ∀ b, H (A b) := fun b => Bool.casesOn b ht hz
  have hs := g.finiteSubadd A hm
  rw [Fintype.sum_bool] at hs
  change m (⋃ b, A b) ≤ m (zeroFace i) + m (translate (Pi.single i r) (zeroFace i)) at hs
  rw [he,p168_l46 g i,add_zero] at hs
  rw [cubeFaces,union_eq_iUnion]
  exact ⟨(g.boolean A hm).1,le_antisymm hs bot_le⟩

theorem boundaryCovered {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    closedBox (cube n hr) \ inside (cube n hr) ⊆ ⋃ i, cubeFaces i r := by
  intro x hx
  have hc : x ∈ Icc (0 : Coordinates n) 1 := ⟨hx.1.1,fun i => (hx.1.2 i).trans hu⟩
  have h : ¬ ∀ i, 0 < x i ∧ x i < r := hx.2
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine mem_iUnion.mpr ⟨i,?_⟩
  by_cases he : x i = 0
  · exact .inl ⟨hc,he⟩
  have hl : 0 < x i := lt_of_le_of_ne (hc.1 i) (Ne.symm he)
  have hr' : x i = r := le_antisymm (hx.1.2 i) (not_lt.mp fun hlt => hi ⟨hl,hlt⟩)
  refine .inr ⟨x - Pi.single i r,⟨⟨?_,?_⟩,?_⟩,add_sub_cancel _ _⟩
  · intro j
    by_cases hji : j = i
    · simp [hji,hr']
    · simpa [Pi.single_eq_of_ne hji] using hc.1 j
  · intro j
    by_cases hji : j = i
    · simp [hji,hr']
    · simpa [Pi.single_eq_of_ne hji] using hc.2 j
  · simp [hr']

theorem p168_l45_boundary (g : MeasureGoal H m) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    m (closedBox (cube n hr) \ inside (cube n hr)) = 0 := by
  have hm (i) := (faceUnionNull g i r).1
  have h := g.mono _ _ (differenceClosed g.complement g.boolean (g.closedBox _) (g.inside _))
    (g.boolean _ hm).1 (boundaryCovered hr hu)
  have hb := h.trans (g.finiteSubadd _ hm)
  simp_rw [fun i => (faceUnionNull g i r).2,Finset.sum_const_zero] at hb
  exact le_antisymm hb bot_le

abbrev CubeBoundaryNull := @p168_l45_boundary

theorem exercise_7_2_4 (g : MeasureGoal H m) {q : ℕ} (hq : 0 < q) :
    m (inside (cube n (reciprocalPositive hq))) = ((q : ℝ≥0∞)^n)⁻¹ ∧
    m (closedBox (cube n (reciprocalPositive hq))) = ((q : ℝ≥0∞)^n)⁻¹ := by
  have hr := reciprocalPositive hq
  have hu : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq)
  have he := g.split (g.inside _) (g.closedBox _) (inside_subset (cube n hr))
  rw [p168_l45_boundary g hr hu,add_zero] at he
  have hl := p168_l45 g hq
  rw [he] at hl ⊢
  exact ⟨le_antisymm (p168_l43 g hq) hl,le_antisymm (p168_l43 g hq) hl⟩

abbrev ReciprocalCubeMeasures := @exercise_7_2_4

end

end Tao.Analysis2.Chapter07
