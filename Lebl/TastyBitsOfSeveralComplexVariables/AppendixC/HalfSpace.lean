import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Stokes
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Integration
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory
open scoped ContDiff

variable {n : ℕ}

theorem p224_l54_graph (j : Fin (n+1)) {u : R n → ℝ} {y : R n}
    (h : DifferentiableAt ℝ u y) :
    Minor (fun z => fiber j z (u z)) j.succAbove y = 1 := by
  let G (z : R n) := fiber j z (u z)
  have d : DifferentiableAt ℝ G y := by
    rw [differentiableAt_pi]
    intro i
    refine j.succAboveCases ?_ (fun l => ?_) i
    · simpa [G,fiber] using h
    simp only [G,fiber,Fin.insertNth_apply_succAbove]
    fun_prop
  have e (l : Fin n) (v : R n) : fderiv ℝ G y v (j.succAbove l) = v l := by
    have d₁ := (hasFDerivAt_apply (𝕜 := ℝ) (j.succAbove l) (G y)).comp y d.hasFDerivAt
    have d₂ := hasFDerivAt_apply (𝕜 := ℝ) l y
    have eq : (fun x : R (n+1) => x (j.succAbove l)) ∘ G = fun x : R n => x l := by
      funext x; simp [G,fiber]
    rw [eq] at d₁
    exact DFunLike.congr_fun (d₁.unique d₂) v
  change (Matrix.of fun i l => fderiv ℝ G y (Pi.single l 1) (j.succAbove i)).det = 1
  rw [← Matrix.det_one (n := Fin n) (R := ℝ)]
  congr 1; ext i l
  simp [e,Pi.single_apply,Matrix.one_apply,eq_comm]
abbrev GraphProjectionMinor := @p224_l54_graph

theorem p224_l57_side (j : Fin (n+1)) (φ : R n → R (n+1)) (y : R n) (l : Fin n)
    (h : ∀ i ≠ j, fderiv ℝ φ y (Pi.single l 1) i = 0) :
    Minor φ j.succAbove y = 0 :=
  Matrix.det_eq_zero_of_column_eq_zero l fun i => h _ (j.succAbove_ne i)
abbrev VerticalSideMinor := @p224_l57_side

private lemma slice (j : Fin (n+1)) (g : R (n+1) → ℂ) (hg : Integrable g) :
    (∫ x, g x) = ∫ y : R n, ∫ t : ℝ, g (fiber j y t) := by
  let e : ℝ × R n ≃ᵐ R (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm _
  have h := he.integrable_comp_of_integrable hg
  rw [Measure.volume_eq_prod] at h
  rw [← he.integral_comp',Measure.volume_eq_prod,integral_prod_symm (fun z => g (e z)) h] <;> rfl

private lemma fiberFTC (j : Fin (n+1)) (f : R (n+1) → ℂ)
    (s : ContDiff ℝ 1 f) (c : HasCompactSupport f) (y : R n) :
    (∫ t : ℝ, pd j f (fiber j y t)) = 0 ∧
    (∫ t in Ici (0:ℝ), pd j f (fiber j y t)) = -f (fiber j y 0) := by
  let g := f ∘ fiber j y
  have e : fiber j y = update (fiber j y 0) j := by funext u; simp [fiber]
  have sg : ContDiff ℝ 1 g := by
    unfold g; rw [e]; exact s.comp (contDiff_update _ _ _)
  have cg : HasCompactSupport g := by
    apply HasCompactSupport.intro (c.image (continuous_apply j))
    intro t ht
    by_contra nz
    exact ht ⟨fiber j y t,subset_tsupport f nz,Fin.insertNth_apply_same _ _ _⟩
  have d : (fun t => pd j f (fiber j y t)) = deriv g := by
    funext t
    have dt : HasDerivAt (fiber j y) (Pi.single j 1) t := by
      rw [e]; exact hasDerivAt_update _ _ _
    exact ((s.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t dt).deriv.symm
  have hi : Integrable (deriv g) volume := (sg.continuous_deriv le_rfl).integrable_of_hasCompactSupport cg.deriv
  have top := HasCompactSupport.integral_Ioi_deriv_eq sg cg 0
  have bot := HasCompactSupport.integral_Iic_deriv_eq sg cg 0
  rw [d,integral_Ici_eq_integral_Ioi,top,
    ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn,
    top,bot,add_neg_cancel]
  exact ⟨rfl,rfl⟩

private lemma partial_integrable (j : Fin (n+1)) {f : R (n+1) → ℂ}
    (s : ContDiff ℝ 1 f) (c : HasCompactSupport f) : Integrable (pd j f) :=
  ((s.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (c.fderiv_apply ℝ (Pi.single j 1))

theorem p224_l03_interior (j : Fin (n+1)) (f : R (n+1) → ℂ)
    (s : ContDiff ℝ 1 f) (c : HasCompactSupport f) : (∫ x, pd j f x) = 0 := by
  rw [slice j _ (partial_integrable j s c)]
  simp only [(fun y => (fiberFTC j f s c y).1),integral_zero]
abbrev InteriorPatchCancellation := @p224_l03_interior

private lemma upper_partial (j : Fin (n+1)) (f : R (n+1) → ℂ)
    (s : ContDiff ℝ 1 f) (c : HasCompactSupport f) :
    (∫ x in Upper n, pd j f x) =
      if j = Fin.last n then -(∫ y, f (plane n y)) else 0 := by
  have hm : MeasurableSet (Upper n) :=
    measurableSet_le measurable_const (measurable_pi_apply (Fin.last n))
  rw [← integral_indicator hm,slice j _ ((partial_integrable j s c).indicator hm)]
  by_cases hj : j = Fin.last n
  · rw [if_pos hj,← integral_neg]
    subst j
    apply integral_congr_ae
    filter_upwards with y
    have e (t : ℝ) :
        (Upper n).indicator (pd (Fin.last n) f) (fiber (Fin.last n) y t) =
          (Ici 0).indicator (fun u => pd (Fin.last n) f (fiber (Fin.last n) y u)) t := by
      simp [indicator,Upper,p216_l27,fiber]
    simp only [e,integral_indicator measurableSet_Ici]
    exact (fiberFTC _ f s c y).2
  rw [if_neg hj]
  obtain ⟨l,hl⟩ : Fin.last n ∈ range j.succAbove := by simpa using Ne.symm hj
  have e (y : R n) (t : ℝ) : fiber j y t ∈ Upper n ↔ 0 ≤ y l := by
    change 0 ≤ fiber j y t (Fin.last n) ↔ _
    unfold fiber
    rw [← hl,Fin.insertNth_apply_succAbove]
  have z (y : R n) :
      (∫ t, (Upper n).indicator (pd j f) (fiber j y t)) = 0 := by
    by_cases h : 0 ≤ y l
    · simp only [indicator,e,h,if_true]
      exact (fiberFTC j f s c y).1
    simp [indicator,e,h]
  simp [z]

-- All tangential slices have two zero ends; only the inward coordinate
-- survives. The sign includes both the missing index and the lower endpoint.
theorem p224_l03_local (f : Fin (n+1) → R (n+1) → ℂ)
    (s : ∀ i, ContDiff ℝ ∞ (f i)) (c : ∀ i, HasCompactSupport (f i)) :
    (∀ x, D (∑ i, fun y => f i y • Omitted i) x =
      (∑ i, parity i * pd i (f i) x) • VolumeForm (n+1)) ∧
    (∫ x in Upper n, ∑ i, parity i * pd i (f i) x) =
      (-1:ℂ)^(n+1) * ∫ y, f (Fin.last n) (plane n y) := by
  constructor
  · intro x
    unfold Omitted p224_l26
    rw [d_sum isOpen_univ (mem_univ x) _ _
      (fun i => p220_l16.term (s i).contDiffOn (blade_grade i.succAbove)),Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ =>
      p224_l28 i ((s i).differentiable (by simp) _)
  have one (i) : ContDiff ℝ 1 (f i) := (s i).of_le (by simp)
  have hi (i) : IntegrableOn (fun x => parity i * pd i (f i) x) (Upper n) :=
    ((partial_integrable i (one i) (c i)).const_mul _).integrableOn
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_eq_single (Fin.last n)]
  · rw [integral_const_mul,upper_partial _ _ (one _) (c _),if_pos rfl]
    simp [parity,pow_succ]
  · intro i _ h
    rw [integral_const_mul,upper_partial _ _ (one _) (c _),if_neg h,mul_zero]
  · simp
abbrev StokesOnUpperHalfSpace := @p224_l03_local

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
