import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BasicForms

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {L I : Fin k → Fin n} {v : R n}

def theorem_10_15_surface (v : R n) (I : Fin k → Fin n) (u : R k) : R n :=
  v + ∑ i, u i • (Pi.single (I i) (1:ℝ) : R n)
noncomputable abbrev CoordinateTestSurface := @theorem_10_15_surface

local notation "T" => theorem_10_15_surface

theorem theorem_10_15_smooth (v : R n) (I : Fin k → Fin n) :
    ContDiff ℝ 1 (T v I) ∧ T v I 0 = v := by
  constructor
  · unfold theorem_10_15_surface
    fun_prop
  simp [theorem_10_15_surface]
noncomputable abbrev SmoothTestSurface := @theorem_10_15_smooth

theorem theorem_10_15_selected (v : R n) (h : StrictMono I) (u : R k) :
    J I (T v I) u = 1 := by
  have e : (fun x i => T v I x (I i)) = fun x : R k => (v ∘ I) + id x := by
    funext x i
    simp [theorem_10_15_surface,Finset.sum_apply,Pi.single_apply,h.injective.eq_iff]
  rw [definition_10_11_jacobian,e,((hasFDerivAt_id (𝕜 := ℝ) u).const_add (v ∘ I)).fderiv]
  exact LinearMap.det_id
noncomputable abbrev SelectedMinor := @theorem_10_15_selected

theorem theorem_10_15_other (v : R n) (h : StrictMono I) (l : StrictMono L)
    (ne : L ≠ I) (u : R k) : J L (T v I) u = 0 := by
  have q : ∃ i, ∀ j, L i ≠ I j := by
    by_contra! b
    apply ne
    have c : (Finset.univ.image I).card = k := by
      rw [Finset.card_image_of_injective _ h.injective]; simp
    have t (i) : L i ∈ Finset.univ.image I := by
      obtain ⟨j,e⟩ := b i
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩
    exact (Finset.orderEmbOfFin_unique c t l).trans
      (Finset.orderEmbOfFin_unique c (fun i => Finset.mem_image_of_mem I (Finset.mem_univ i)) h).symm
  obtain ⟨i,a⟩ := q
  have e : (fun x => T v I x (L i)) = fun _ : R k => v (L i) := by
    funext x
    simp [theorem_10_15_surface,Finset.sum_apply,Pi.single_apply,a]
  have d := (theorem_10_15_smooth v I).1.differentiable one_ne_zero u
  let p : (R n) →L[ℝ] ℝ := ContinuousLinearMap.proj (L i)
  have z : fderiv ℝ (fun x => T v I x (L i)) u =
      p.comp (fderiv ℝ (T v I) u) := (p.hasFDerivAt.comp u d.hasFDerivAt).fderiv
  rw [e,fderiv_const_apply] at z
  rw [definition_10_11_matrix _ d]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  exact DFunLike.congr_fun z.symm (Pi.single j 1)
noncomputable abbrev OtherMinorZero := @theorem_10_15_other

theorem theorem_10_15_integral (v : R n) (h : StrictMono I)
    (s : ∀ L, ¬StrictMono L → A L = 0) (D : Set (R k)) :
    F A D (T v I) = ∫ u in D, A I (T v I u) := by
  unfold definition_10_11_integral
  congr 1
  funext u
  rw [Finset.sum_eq_single I, theorem_10_15_selected v h,mul_one]
  · intro L _ ne
    by_cases l : StrictMono L
    · rw [theorem_10_15_other v h l ne,mul_zero]
    simp [s L l]
  simp
noncomputable abbrev TestSurfaceIntegral := @theorem_10_15_integral

open Metric
theorem theorem_10_15 (o : IsOpen E) (c : ∀ L, ContinuousOn (A L) E)
    (s : ∀ L, ¬StrictMono L → A L = 0) (z : definition_10_13 E A 0)
    (h : StrictMono I) (m : v ∈ E) : A I v = 0 := by
  by_contra b
  obtain ⟨g,a⟩ := theorem_10_15_smooth v I
  have t : Tendsto (T v I) (𝓝 0) (𝓝 v) := by
    simpa [a] using (g.continuous.tendsto (0:R k))
  have u : Tendsto (fun x => A I v * A I (T v I x)) (𝓝 0) (𝓝 (A I v * A I v)) :=
    tendsto_const_nhds.mul (((c I).continuousAt (o.mem_nhds m)).tendsto.comp t)
  obtain ⟨r,p,q⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (t (o.mem_nhds m)) (u (Ioi_mem_nhds (mul_self_pos.mpr b))))
  let W := closedBall (0 : R k) r
  have w : definition_10_10_domain W := by
    refine Or.inl ⟨fun _ => -r,fun _ => r,fun _ => by dsimp; linarith,?_⟩
    unfold W
    rw [closedBall_pi _ p.le]
    ext x
    simp [Real.closedBall_zero_eq_Icc,Set.mem_pi,forall_and,Pi.le_def]
  have M : MapsTo (T v I) W E := fun _ hx => (q hx).1
  have P (x) (hx : x ∈ W) : 0 < A I v * A I (T v I x) := (q hx).2
  have C : ContinuousOn (fun x => A I v * A I (T v I x)) W :=
    continuousOn_const.mul ((c I).comp g.continuous.continuousOn M)
  have pos : 0 < ∫ x in W, A I v * A I (T v I x) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _
      (C.integrableOn_compact (definition_10_10_compact w))).mpr
    · exact (measure_closedBall_pos volume (0 : R k) p).trans_le
        (measure_mono fun x hx => ⟨(P x hx).ne',hx⟩)
    exact (ae_restrict_mem (isClosed_closedBall.measurableSet)).mono fun x hx => (P x hx).le
  have eq := definition_10_13_zero.mp z W _ w M (fun _ _ => g.contDiffAt)
  rw [theorem_10_15_integral v h s] at eq
  rw [integral_const_mul,eq,mul_zero] at pos
  exact lt_irrefl _ pos
noncomputable abbrev StandardFormUniqueness := @theorem_10_15

theorem theorem_10_15_nonstandard (i j : Fin n) (h : i ≠ j) :
    let A := definition_10_13_term ![i,j] 1 + definition_10_13_term ![j,i] 1
    A ![i,j] = 1 ∧ definition_10_13 E A 0 := by
  intro B
  have e : ![i,j] ≠ ![j,i] := fun q => h (congrFun q 0)
  refine ⟨by funext x; simp [B,definition_10_13_term,e],definition_10_13_zero.mpr ?_⟩
  intro D Φ d m p
  have c (L I : Fin 2 → Fin n) : ContinuousOn (definition_10_13_term L 1 I) E := by
    unfold definition_10_13_term
    by_cases g : I = L <;> simp [definition_10_13_term,g,continuousOn_const]
  unfold B
  rw [definition_10_13_add d m p (c _) (c _),definition_10_13_anti i j D Φ d m p,
    definition_10_13_neg,neg_add_cancel]
noncomputable abbrev RedundantCoefficients := @theorem_10_15_nonstandard

def definition_10_16 {p q : ℕ} (I : Fin p → Fin n) (L : Fin q → Fin n) :=
  definition_10_13_term (Fin.append I L) 1
noncomputable abbrev BasicWedge := @definition_10_16

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
