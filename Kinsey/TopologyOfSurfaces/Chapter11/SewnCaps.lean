import Kinsey.TopologyOfSurfaces.Chapter11.SphereShift

/-! The two discs glued into a cut handle, sewn to each other along the cut. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology Real
open scoped ContDiff InnerProductSpace
noncomputable section

lemma roll_level {p : UnitTwoSphere} {s : ℝ} (h : p.val 2 = tanh (2*π*s)) :
    ∃ y : Point 2, y 0 = s ∧ roll y = p := by
  obtain ⟨y,rfl⟩ := roll_onto (p := p) (h ▸ tanh_sq_lt_one _)
  exact ⟨y,mul_left_cancel₀ (by positivity) (tanh_injective h),rfl⟩

lemma globe_height : Continuous fun p : UnitTwoSphere => p.val 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val

variable {ε : ℝ} (hε : ε^2 = 1) (sign : ε = 1 ∨ ε = -1)

/-- The motion of the sphere that takes the equator to the rim of the upper cap. -/
def step : UnitTwoSphere ≃ₜ UnitTwoSphere := pushMap hε (2*π)

include sign in
lemma step_roll (y : Point 2) : step hε (roll y) = slide roll (flip ε) east y := by
  have := push_roll hε 1 y sign
  rwa [mul_one,one_smul] at this

lemma step_height (p : UnitTwoSphere) : tanh (2*π) ≤ (step hε p).val 2 ↔ 0 ≤ p.val 2 :=
  push_height hε (2*π) p

lemma step_local : LocalDiffeomorphism 2 (step hε) := push_local hε (2*π)

include sign in
/-- Let `w` be a tangent field on the sphere which reads the same, up to the turn
`ε`, along the rims of the lower cap `p₂ ≤ 0` and of the upper cap `tanh 2π ≤ p₂`,
and has no zero on them. The two caps sewn along their rims are again a sphere:
take the lower cap as its lower half and bring the upper cap down by `step`. Then
`w` becomes a tangent field `u` on it, so the indices of `w` at its zeros in the
two caps add up to two. -/
theorem caps_sewn {w : UnitTwoSphere → Point 3} (hw : TangentVectorField sphere_smooth w)
    (hi : IsolatedZeros w) (ne : ∀ y : Point 2, y 0 = 0 → w (roll y) ≠ 0)
    (meet : ∀ y : Point 2, y 0 = 0 → unroll roll w (flip ε y+east) = flip ε (unroll roll w y)) :
    ∃ u : UnitTwoSphere → Point 3, TangentVectorField sphere_smooth u ∧ IsolatedZeros u ∧
      (∀ p, p.val 2 ≤ 0 → u p = w p) ∧
      (∀ (σ τ : Window 2 (sphere (0 : Point 3) 1)), Over (step hε) σ τ → ∀ y,
        0 ≤ (σ.map y).val 2 → σ.pull u y = τ.pull w y) ∧
      ∃ Z : Finset UnitTwoSphere, (∀ p, p ∈ Z ↔ w p = 0 ∧ (p.val 2 ≤ 0 ∨ tanh (2*π) ≤ p.val 2)) ∧
        ∑ p ∈ Z, site sphere_smooth w p = total sphere_smooth u ∧ total sphere_smooth u = 2 := by
  classical
  let loc := step_local hε
  let l := lift loc w
  have hl : TangentVectorField sphere_smooth l := ⟨lift_cont loc hw.2 hw.1,lift_tangent loc hw.2⟩
  have side : Immersed (slide roll (flip ε) east) := roll_immersed.slide (flip_inj hε) east
  have agree (p : UnitTwoSphere) (h : p.val 2 = 0) : w p = l p := by
    obtain ⟨y,y0,rfl⟩ := roll_level (s := 0) (by rw [h,mul_zero,tanh_zero])
    have e : steep (slide roll (flip ε) east) y (unroll roll w y) =
        w (slide roll (flip ε) east y) := by
      rw [roll_immersed.slide_steep]
      change steep roll (flip ε y+east) (flip ε (unroll roll w y)) = _
      rw [← meet y y0]
      exact roll_immersed.steep_unroll roll_open hw.2 _
    exact ((lift_steep loc hw.2 roll_immersed side roll_open (side.opened sphere_smooth)
      (step_roll hε sign) e).trans (roll_immersed.steep_unroll roll_open hw.2 y)).symm
  have nowhere (p : UnitTwoSphere) (h : p.val 2 = 0) : w p ≠ 0 := by
    obtain ⟨y,y0,rfl⟩ := roll_level (s := 0) (by rw [h,mul_zero,tanh_zero])
    exact ne y y0
  let u : UnitTwoSphere → Point 3 := fun p => if p.val 2 ≤ 0 then w p else l p
  have low (p) (h : p.val 2 ≤ 0) : u p = w p := if_pos h
  have up (p) (h : 0 ≤ p.val 2) : u p = l p := by
    rcases h.eq_or_lt with k | k
    · rw [low p k.symm.le,agree p k.symm]
    · exact if_neg k.not_ge
  have hu : TangentVectorField sphere_smooth u := by
    refine ⟨Continuous.if_le hw.1 hl.1 globe_height continuous_const agree,fun p => ?_⟩
    rcases le_total (p.val 2) 0 with h | h
    · rw [low p h]; exact hw.2 p
    · rw [up p h]; exact hl.2 p
  have fw : {p | w p = 0}.Finite := exercise_11_19 hw hi
  let A := fw.toFinset.filter fun p => p.val 2 ≤ 0
  let B := fw.toFinset.filter fun p => tanh (2*π) ≤ p.val 2
  let B' := B.image (step hε).symm
  have memA (p) : p ∈ A ↔ w p = 0 ∧ p.val 2 ≤ 0 := by simp [A]
  have memB (p) : p ∈ B ↔ w p = 0 ∧ tanh (2*π) ≤ p.val 2 := by simp [B]
  have back (p) : step hε ((step hε).symm p) = p := (step hε).apply_symm_apply p
  have zl (p) : l p = 0 ↔ w (step hε p) = 0 := lift_zero loc hw.2 p
  have zeros (p) (h : u p = 0) : p ∈ A ∪ B' := by
    rcases le_total (p.val 2) 0 with k | k
    · exact Finset.mem_union_left _ ((memA p).mpr ⟨(low p k).symm.trans h,k⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨step hε p,(memB _).mpr
        ⟨(zl p).mp ((up p k).symm.trans h),(step_height hε p).mpr k⟩,(step hε).symm_apply_apply p⟩)
  have fu : {p | u p = 0}.Finite := (A ∪ B').finite_toSet.subset zeros
  have iu : IsolatedZeros u := (isolated_iff u).mpr fun p hp => ⟨hp,lone_of fu p⟩
  have fl : {p | l p = 0}.Finite :=
    (fw.preimage ((step hε).injective.injOn)).subset fun p hp => (zl p).mp hp
  have tpos : 0 < tanh (2*π) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun p ha hb =>
    absurd (((memB p).mp hb).2.trans ((memA p).mp ha).2) tpos.not_ge
  have dis' : Disjoint A B' := Finset.disjoint_left.mpr fun p ha hb => by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    have h := (step_height hε ((step hε).symm q)).mp (by rw [back]; exact ((memB q).mp hq).2)
    exact nowhere _ (le_antisymm ((memA _).mp ha).2 h) ((memA _).mp ha).1
  refine ⟨u,hu,iu,low,fun σ τ c y h => ?_,A ∪ B,fun p => ?_,?_,round_total hu iu⟩
  · have e : u (σ.map y) = σ.slope y (τ.pull w y) := (up _ h).trans (lift_eq loc hw.2 c y)
    rw [Window.pull,e,σ.read_slope]
  · rw [Finset.mem_union,memA,memB,← and_or_left]
  · rw [total_eq sphere_smooth hu zeros,Finset.sum_union dis,Finset.sum_union dis',
      Finset.sum_image (fun _ _ _ _ e => (step hε).symm.injective e)]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => site_germ sphere_smooth hw hu ?_
      have h := (memA p).mp hp
      have k : p.val 2 < 0 := lt_of_le_of_ne h.2 fun e => nowhere p e h.1
      filter_upwards [globe_height.continuousAt.eventually (gt_mem_nhds k)] with q hq
      exact (low q (le_of_lt hq)).symm
    · refine Finset.sum_congr rfl fun p hp => ?_
      have h := (memB p).mp hp
      let x := (step hε).symm p
      have nn : 0 ≤ x.val 2 := (step_height hε x).mp (by rw [back]; exact h.2)
      have lx : l x = 0 := (zl x).mpr (by rw [back]; exact h.1)
      have k : 0 < x.val 2 := lt_of_le_of_ne nn fun e => nowhere x e.symm ((agree x e.symm).trans lx)
      have s1 : site sphere_smooth u x = site sphere_smooth l x := by
        refine site_germ sphere_smooth hu hl ?_
        filter_upwards [globe_height.continuousAt.eventually (lt_mem_nhds k)] with q hq
        exact up q (le_of_lt hq)
      have s2 := lift_site (m := 0) loc sphere_smooth sphere_smooth hw (x := x) (lone_of fw _)
        (lone_of fl _)
      rw [back] at s2
      exact (s1.trans s2).symm

end
end Kinsey.TopologyOfSurfaces.Chapter11
