import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Staircase

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral




local notation "P" => remark_10_41_vertices
variable {a b : R k}

def remark_10_41_scale (a b x : R k) := a + x * (b-a)
noncomputable abbrev CellScaling := @remark_10_41_scale
local notation "T" => remark_10_41_scale

theorem remark_10_41_range (l : a ≤ b) :
    T a b '' Icc 0 1 = Icc a b := by
  ext x
  constructor
  · rintro ⟨y,⟨h,g⟩,rfl⟩
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg h (sub_nonneg.mpr l))
    exact (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr l) g) _).trans_eq
      (add_sub_cancel _ _)
  rintro ⟨h,g⟩
  let y := fun i => (x i - a i)/(b i - a i)
  refine ⟨y,⟨fun i => div_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (l i)),?_⟩,?_⟩
  · intro i
    change y i ≤ 1
    rcases (l i).eq_or_lt with e|e
    · simp [y,e]
    exact (div_le_one (sub_pos.mpr e)).mpr (by linarith [g i])
  funext i
  simp only [remark_10_41_scale,y,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  rcases (l i).eq_or_lt with e|e
  · have q := (h i).antisymm ((g i).trans_eq e.symm)
    simp [e,e.symm.trans q]
  rw [div_mul_cancel₀ _ (sub_pos.mpr e).ne',add_sub_cancel]
noncomputable abbrev CellScalingRange := @remark_10_41_range

theorem helper_scale_injective (l : ∀ i, a i < b i) : Injective (T a b) := by
  intro x y h
  funext i
  exact mul_right_cancel₀ (sub_pos.mpr (l i)).ne' (congrFun (add_left_cancel h) i)
noncomputable abbrev NondegenerateScaling := @helper_scale_injective

def remark_10_41_piece (a b : R k) (σ : Equiv.Perm (Fin k)) := T a b ∘ P σ
noncomputable abbrev CellSimplexVertices := @remark_10_41_piece
local notation "R₀" => remark_10_41_piece

theorem remark_10_41_map (a b : R k) (σ : Equiv.Perm (Fin k)) :
    S (R₀ a b σ) = T a b ∘ S (P σ) := by
  funext x i
  simp [definition_10_26_simplex,remark_10_41_piece,remark_10_41_scale,
    remark_10_41_vertices,Finset.sum_apply,Finset.sum_mul,mul_assoc]
noncomputable abbrev ScaledSimplexMap := @remark_10_41_map

theorem remark_10_41_partition (l : a ≤ b) :
    (⋃ σ : Equiv.Perm (Fin k), S (R₀ a b σ) '' Q k) = Icc a b := by
  simp_rw [remark_10_41_map,image_comp]
  rw [← image_iUnion,remark_10_41_cover,remark_10_41_range l]
noncomputable abbrev CellTriangulation := @remark_10_41_partition

theorem remark_10_41_null (l : ∀ i, a i < b i) {σ τ : Equiv.Perm (Fin k)} (e : σ ≠ τ) :
    AEDisjoint volume (S (R₀ a b σ) '' Q k) (S (R₀ a b τ) '' Q k) := by
  simp only [remark_10_41_map,image_comp]
  unfold AEDisjoint
  rw [← Set.image_inter (helper_scale_injective l)]
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _ (remark_10_41_overlap e)
  unfold remark_10_41_scale; fun_prop
noncomputable abbrev ScaledNullOverlap := @remark_10_41_null

def helper_orientation (p : Fin (k+1) → R k) : ℤˣ :=
  if 0 ≤ (fderiv ℝ (S p) 0).det then 1 else -1
noncomputable abbrev AffineOrientation := @helper_orientation

theorem helper_signed_substitution {p : Fin (k+1) → R k} (h : Injective (S p))
    (A : (Fin k → Fin k) → (R k) → ℝ) :
    F A (S p '' Q k) id = ((helper_orientation p : ℤ) : ℝ) * F A (Q k) (S p) := by
  obtain ⟨L,u,_⟩ := definition_10_26_linear p
  have b (x) : HasFDerivAt (S p) L.toContinuousLinearMap x := by
    rw [show S p = fun x => p 0 + L.toContinuousLinearMap x from funext u]
    exact L.toContinuousLinearMap.hasFDerivAt.const_add _
  unfold definition_10_11_integral
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume example_10_4_closed.measurableSet
    (f' := fderiv ℝ (S p)) (fun x _ => (b x).differentiableAt.hasFDerivAt.hasFDerivWithinAt) h.injOn,← integral_const_mul]
  congr 1
  funext x
  simp only [smul_eq_mul,Finset.mul_sum,id_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [helper_top_jacobian (b x).differentiableAt,helper_orientation,(b x).fderiv,(b 0).fderiv]
  split
  next l => rw [abs_of_nonneg l]; simp; ring
  next l => rw [abs_of_neg (lt_of_not_ge l)]; simp; ring
noncomputable abbrev SignedSimplexSubstitution := @helper_signed_substitution

theorem remark_10_41 (l : a ≤ b) :
    ∃ C : List (ℤˣ × (Fin (k+1) → R k)),
      ∀ A : (Fin k → Fin k) → (R k) → ℝ, (∀ I, ContinuousOn (A I) (Icc a b)) →
        F A (Icc a b) id = definition_10_28_integral C A := by
  classical
  by_cases t : ∀ i, a i < b i
  · let e := (Fintype.equivFin (Equiv.Perm (Fin k))).symm
    let g := R₀ a b
    let D (σ) := S (g σ) '' Q k
    refine ⟨List.ofFn fun i => (helper_orientation (g (e i)),g (e i)),fun A c => ?_⟩
    have w : IntegrableOn (fun x => ∑ I, A I (id x) * J I id x) (Icc a b) :=
      helper_form_integrable (.inl ⟨_,_,l,rfl⟩) (mapsTo_id _)
        (fun _ _ => contDiffAt_id) c
    have h : (⋃ σ, D σ) = Icc a b := remark_10_41_partition l
    have m (σ) : MeasurableSet (D σ) := by
      apply IsCompact.measurableSet
      apply example_10_4_compact.image
      unfold definition_10_26_simplex
      fun_prop
    rw [definition_10_28_integral,List.map_ofFn,List.sum_ofFn,definition_10_11_integral,
      ← h,integral_iUnion_ae (fun σ => (m σ).nullMeasurableSet)
        (fun _ _ u => remark_10_41_null t u) (by rwa [h]),tsum_fintype]
    symm
    refine Fintype.sum_equiv e _ _ fun i => ?_
    exact (helper_signed_substitution (p := g (e i)) (by
      unfold g
      rw [remark_10_41_map]
      exact (helper_scale_injective t).comp (helper_prefix_injective _)) A).symm
  push Not at t
  obtain ⟨i,u⟩ := t
  have z : volume (Icc a b) = 0 := by
    rw [volume_pi]
    apply measure_mono_null _ (Measure.pi_hyperplane (fun _ => volume) i (a i))
    exact fun x hx => le_antisymm ((hx.2 i).trans u) (hx.1 i)
  exact ⟨[],fun A _ => by simp [definition_10_28_integral,definition_10_11_integral,Measure.restrict_eq_zero.mpr z]⟩
noncomputable abbrev CellAsChain := @remark_10_41

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
