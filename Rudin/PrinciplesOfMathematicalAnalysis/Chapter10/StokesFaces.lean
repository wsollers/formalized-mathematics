import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SimplexFTC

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
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

local notation "face" => definition_10_30_face
local notation "d" => definition_10_18
local notation "Jm" => definition_10_14_sign
variable {f : (R (k+1)) → ℝ}

local notation "ins" => helper_insert

def theorem_10_33_upper (r : Fin (k+1)) :=
  (V (k+1) ∘ (0 : Fin (k+2)).succAbove) ∘ r.cycleRange.symm
noncomputable abbrev ReorderedTopFace := @theorem_10_33_upper

theorem theorem_10_33_upper_map (r : Fin (k+1)) (v : R k) :
    S (theorem_10_33_upper r) v = ins r v (1-∑ i, v i) := by
  rw [helper_weights_affine,Fin.sum_univ_succ]
  funext j
  simp only [theorem_10_33_upper,comp_apply,Fin.cycleRange_symm_zero,
    Fin.cycleRange_symm_succ,Fin.succAbove_zero_apply,helper_vertices,Fin.cons_succ,
    helper_weights,Fin.cons_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  refine r.succAboveCases ?_ (fun i => ?_) j
  · simp [helper_insert,Pi.single_apply,Fin.ne_succAbove,Fin.succAbove_ne]
  simp [helper_insert,Pi.single_apply,Fin.succAbove_ne,Fin.succAbove_right_injective.eq_iff]
noncomputable abbrev UpperSliceEndpoint := @theorem_10_33_upper_map

theorem theorem_10_33_lower_map (r : Fin (k+1)) (v : R k) :
    face r.succ v = ins r v 0 := by
  rw [definition_10_30_face,helper_weights_affine,Fin.sum_univ_succ]
  funext j
  simp only [comp_apply,Fin.succ_succAbove_zero,Fin.succ_succAbove_succ,
    helper_vertices,Fin.cons_succ,helper_weights,Fin.cons_zero,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply]
  refine r.succAboveCases ?_ (fun i => ?_) j
  · simp [helper_insert,Pi.single_apply,Fin.ne_succAbove,Fin.succAbove_ne]
  simp [helper_insert,Pi.single_apply,Fin.succAbove_ne,Fin.succAbove_right_injective.eq_iff]
noncomputable abbrev LowerSliceEndpoint := @theorem_10_33_lower_map

variable (I : Fin k → Fin (k+1))

theorem theorem_10_33_minor (r : Fin (k+1)) (x : R (k+1)) (v : R k) :
    J (Fin.cons r I) id x = (-1:ℝ)^r.val * J I (face r.succ) v := by
  rw [definition_10_11_matrix _ (differentiableAt_id), Matrix.det_succ_row_zero,
    Finset.sum_eq_single r]
  · rw [definition_10_30_face,theorem_10_27_minor,helper_augmented_det]
    simp only [Matrix.of_apply,Fin.cons_zero,fderiv_id,ContinuousLinearMap.id_apply,
      Pi.single_eq_same,mul_one]
    congr 2
    ext i j
    simp [helper_vertices,Fin.succ_succAbove_succ]
  · intro j _ h
    simp [Pi.single_apply,Ne.symm h]
  simp
noncomputable abbrev BoundaryCofactor := @theorem_10_33_minor

theorem theorem_10_33_top_minor (r : Fin (k+1)) (h : ∀ i, I i ≠ r) (v : R k) :
    J I (S (theorem_10_33_upper r)) v = J I (face r.succ) v := by
  rw [definition_10_30_face,theorem_10_27_minor,theorem_10_27_minor,
    helper_augmented_det,helper_augmented_det]
  congr 1
  ext i j
  simp [theorem_10_33_upper,helper_vertices,Fin.cycleRange_symm_zero,
    Fin.cycleRange_symm_succ,Fin.succ_succAbove_succ,Pi.single_apply,h]
noncomputable abbrev TopFaceMinor := @theorem_10_33_top_minor

theorem theorem_10_33_reorder (r : Fin (k+1)) (h : ∀ i, I i ≠ r) (f : (R (k+1)) → ℝ) :
    (∫ v in Q k, f (face 0 v) * J I (face 0) v) =
    (-1:ℝ)^r.val * ∫ v in Q k, f (ins r v (1-∑ i, v i)) * J I (face r.succ) v := by
  rw [← theorem_10_27_substitution r.cycleRange.symm
    (fun v => f (face 0 v) * J I (face 0) v), ← integral_const_mul]
  congr 1
  funext v
  rw [← theorem_10_33_upper_map,← theorem_10_33_top_minor I r h]
  unfold theorem_10_33_upper definition_10_30_face
  rw [theorem_10_27_reorder _ _ _ _ (helper_reparam r.cycleRange.symm v),theorem_10_27_reparam]
  simp [Fin.sign_cycleRange,← mul_assoc,mul_comm,mul_left_comm]
  left
  rw [← mul_pow]
  simp
noncomputable abbrev OrientedUpperIntegral := @theorem_10_33_reorder

theorem theorem_10_33_component (h : ∀ x ∈ Q (k+1), ContDiffAt ℝ 1 f x) :
    (∑ j : Fin (k+1), ∫ x in Q (k+1), fderiv ℝ f x (vec j) * J (Fin.cons j I) id x) =
    ∑ j : Fin (k+2), (-1:ℝ)^j.val * ∫ v in Q k, f (face j v) * J I (face j) v := by
  have non : ¬Surjective I := by
    intro b
    simpa using Fintype.card_le_of_surjective I b
  unfold Surjective at non
  push Not at non
  obtain ⟨r,b⟩ := non
  have van (j : Fin (k+1)) (a : j ≠ r) (x : R (k+1)) : J (Fin.cons j I) id x = 0 := by
    apply definition_10_13_repeated _ _ differentiableAt_id
    intro inj
    obtain ⟨i,e⟩ := Finite.injective_iff_surjective.mp inj r
    cases i using Fin.cases with
    | zero => exact a e
    | succ i => exact b i e
  have low (j : Fin (k+1)) (a : j ≠ r) (v : R k) : J I (face j.succ) v = 0 := by
    have q := van j a 0
    rw [theorem_10_33_minor I j _ v] at q
    exact (mul_eq_zero.mp q).resolve_left (by simp)
  rw [Finset.sum_eq_single r,Fin.sum_univ_succ,Finset.sum_eq_single r]
  · simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,
      theorem_10_33_reorder I r b,theorem_10_33_minor I r _ 0]
    have cont : ContinuousOn f (Q (k+1)) := fun x hx => (h x hx).continuousAt.continuousWithinAt
    have top : IntegrableOn (fun v => f (ins r v (1-∑ i, v i))) (Q k) := by
      simp_rw [← theorem_10_33_upper_map]
      apply ContinuousOn.integrableOn_compact example_10_4_compact
      apply cont.comp (f := S (theorem_10_33_upper r))
      · unfold definition_10_26_simplex
        fun_prop
      intro v hv
      rw [theorem_10_33_upper_map,helper_insert_mem]
      exact ⟨hv,sub_nonneg.mpr hv.2,le_rfl⟩
    have bot : IntegrableOn (fun v => f (face r.succ v)) (Q k) := by
      apply ContinuousOn.integrableOn_compact example_10_4_compact
      apply cont.comp _ (definition_10_30_maps r.succ)
      unfold definition_10_30_face definition_10_26_simplex
      fun_prop
    simp_rw [definition_10_30_face,theorem_10_27_minor]
    rw [integral_mul_const,theorem_10_33_ftc r h]
    simp_rw [← theorem_10_33_lower_map]
    rw [integral_sub top bot,integral_mul_const,integral_mul_const]
    unfold definition_10_30_face
    ring
  · intro j _ a
    simp [low j a]
  · simp
  · intro j _ a
    simp [van j a]
  simp
noncomputable abbrev ComponentStokes := @theorem_10_33_component

theorem theorem_10_33_standard (B : (Fin k → Fin (k+1)) → (R (k+1)) → ℝ)
    (h : ∀ I x, x ∈ Q (k+1) → ContDiffAt ℝ 1 (B I) x) :
    F (d B) (Q (k+1)) id =
    ∑ j : Fin (k+2), (-1:ℝ)^j.val * F B (Q k) (face j) := by
  have c (I : Fin (k+1) → Fin (k+1)) :
      IntegrableOn (fun x => d B I (id x) * J I id x) (Q (k+1)) := by
    apply ContinuousOn.integrableOn_compact example_10_4_compact
    apply ContinuousOn.mul
    · exact fun x hx => (((h _ x hx).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    rw [show J I id = fun _ => J I id 0 by funext x; simp [definition_10_11_matrix _ differentiableAt_id]]
    exact continuousOn_const
  have a (j : Fin (k+2)) (I : Fin k → Fin (k+1)) :
      IntegrableOn (fun v => B I (face j v) * J I (face j) v) (Q k) := by
    apply ContinuousOn.integrableOn_compact example_10_4_compact
    apply ContinuousOn.mul
    · have b : ContinuousOn (B I) (Q (k+1)) := fun x hx => (h _ x hx).continuousAt.continuousWithinAt
      apply b.comp _ (definition_10_30_maps j)
      unfold definition_10_30_face definition_10_26_simplex
      fun_prop
    rw [show J I (face j) = fun _ => J I (face j) 0 by funext x; simp [definition_10_30_face,theorem_10_27_minor]]
    exact continuousOn_const
  unfold definition_10_11_integral
  rw [integral_finsetSum _ (fun I _ => c I), ← Equiv.sum_comp
    (Fin.consEquiv (n := k) (fun _ => Fin (k+1))), Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [show ∀ j : Fin (k+2), (∫ v in Q k, ∑ I, B I (face j v) * J I (face j) v) =
    ∑ I, ∫ v in Q k, B I (face j v) * J I (face j) v from
    fun j => integral_finsetSum _ (fun I _ => a j I),Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  simpa [Fin.consEquiv,definition_10_18,Function.comp_def] using theorem_10_33_component I (h I)
noncomputable abbrev StandardSimplexStokes := @theorem_10_33_standard

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
