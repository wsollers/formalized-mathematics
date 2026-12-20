import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Derivative
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Function Set MeasureTheory
open scoped ContDiff

variable {n : ℕ}

def p224_l26 (j : Fin (n+1)) := blade j.succAbove
abbrev Omitted := @p224_l26
def parity (j : Fin (n+1)) : ℂ := (-1)^j.val

theorem p224_l28_sign (j : Fin (n+1)) :
    dx j * Omitted j = parity j • VolumeForm (n+1) := by
  let b := covBasis (n+1)
  have h := (ExteriorAlgebra.ιMulti ℂ (n+1)).neg_one_pow_smul_map_insertNth
    j (b j) (j.removeNth b)
  rw [Fin.insertNth_self_removeNth,ExteriorAlgebra.ιMulti_succ_apply
    (Matrix.vecCons _ _)] at h
  have tail : Matrix.vecTail (Matrix.vecCons (b j) (j.removeNth b)) = b ∘ j.succAbove := by
    funext i; simp [Matrix.vecTail,Fin.removeNth]
  rw [tail] at h
  simpa [b,parity,VolumeForm,p221_l63,dx,Omitted,p224_l26,blade,
    ← Int.cast_smul_eq_zsmul ℂ] using h.symm
abbrev OmissionSign := @p224_l28_sign

theorem p218_l20_sign (n : ℕ) :
    (-dx (Fin.last n)) * Omitted (Fin.last n) = (-1:ℂ)^(n+1) • VolumeForm (n+1) := by
  rw [neg_mul,p224_l28_sign,pow_succ',mul_smul,neg_one_smul]
  rfl
abbrev OutwardFirstOnUpperHalfSpace := p218_l20_sign

lemma repeated {i j : Fin (n+1)} (h : i ≠ j) : dx i * Omitted j = 0 := by
  obtain ⟨t,rfl⟩ : i ∈ range j.succAbove := by simpa using h
  exact ExteriorAlgebra.ι_mul_prod_list (covBasis (n+1) ∘ j.succAbove) t

theorem p224_l28 (j : Fin (n+1)) {f : R (n+1) → ℂ} {x : R (n+1)}
    (hf : DifferentiableAt ℝ f x) :
    D (fun y => f y • Omitted j) x = (parity j * pd j f x) • VolumeForm (n+1) := by
  rw [p223_l05 hf,Finset.sum_eq_single j,p224_l28_sign,smul_smul,mul_comm]
  · intro i _ hij; rw [repeated hij,smul_zero]
  · simp
abbrev DifferentialWithMissingCoordinate := @p224_l28

def omittedEquiv (n : ℕ) : Fin (n+1) ≃ Index (n+1) n := by
  let e (i : Fin (n+1)) := powersetCard.ofFinEmbEquiv i.succAboveOrderEmb
  refine Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨?_,?_⟩)
  · intro i j hij
    have h := congrArg (fun f : Fin n ↪o Fin (n+1) => range f)
      (powersetCard.ofFinEmbEquiv.injective hij)
    simpa using h
  · rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,powersetCard.card]
    simp [Nat.choose_symm (show n ≤ n+1 by omega)]

theorem p224_l57 {U : Set (R (n+1))} {form : R (n+1) → A (n+1)} (h : Smooth U n form) :
    ∃ f : Fin (n+1) → R (n+1) → ℂ, (∀ i, ContDiffOn ℝ ∞ (f i) U) ∧
      form = ∑ i, fun x => f i x • Omitted i := by
  refine ⟨fun i => coeff form (omittedEquiv n i),fun _ => (p220_l37 h).1 _,?_⟩
  funext x
  rw [(p220_l37 h).2 x,← (omittedEquiv n).sum_comp,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have e : ordered (omittedEquiv n i) = i.succAboveOrderEmb :=
    powersetCard.ofFinEmbEquiv.symm_apply_apply _
  rw [e]; rfl
abbrev ExpandCodimensionOne := @p224_l57

def projection (j : Fin (n+1)) (x : R (n+1)) : R n := j.removeNth x
def fiber (j : Fin (n+1)) (y : R n) (t : ℝ) : R (n+1) := j.insertNth t y

structure p224_l20 (K : Set (R (n+1))) (j : Fin (n+1)) where
  lo : R n → ℝ
  hi : R n → ℝ
  smoothLo : ContDiffOn ℝ ∞ lo (projection j '' K)
  smoothHi : ContDiffOn ℝ ∞ hi (projection j '' K)
  section_eq : ∀ y ∈ projection j '' K, ∀ t,
    fiber j y t ∈ K ↔ t ∈ Icc (lo y) (hi y)
abbrev Band := @p224_l20

variable {K V : Set (R (n+1))} {j : Fin (n+1)}

lemma ends (b : Band K j) {y} (hy : y ∈ projection j '' K) : b.lo y ≤ b.hi y := by
  obtain ⟨x,hx,rfl⟩ := hy
  have h := (b.section_eq _ (mem_image_of_mem _ hx) (x j)).mp
    (by simpa [fiber,projection,Fin.insertNth_self_removeNth] using hx)
  exact h.1.trans h.2

theorem p224_l23 (b : Band K j) (hne : K.Nonempty) : ¬ IsOpen K := by
  obtain ⟨x,hx⟩ := hne
  let y := projection j x
  have hy : y ∈ projection j '' K := mem_image_of_mem _ hx
  have cf : Continuous (fiber j y) := by
    have e : fiber j y = update (fiber j y 0) j := by
      funext t; simp [fiber]
    rw [e]; exact continuous_pi fun i => by
      by_cases hi : i = j <;> simp [hi,update_of_ne] <;> fun_prop
  intro o
  have h : fiber j y (b.hi y) ∈ K := (b.section_eq _ hy _).mpr ⟨ends b hy,le_rfl⟩
  obtain ⟨t,ht,hgt⟩ := ((cf.continuousAt.continuousWithinAt
    (s := Ioi (b.hi y))).eventually (o.mem_nhds h) |>.and self_mem_nhdsWithin).exists
  exact (not_le.mpr hgt) ((b.section_eq y hy t).mp ht).2
abbrev ClosedFibersObstructOpenness := @p224_l23

theorem p224_l38 (b : Band K j) (mk : MeasurableSet K)
    (mp : MeasurableSet (projection j '' K)) (g : R (n+1) → ℂ) (hg : IntegrableOn g K) :
    (∫ x in K, g x) =
      ∫ y in projection j '' K, ∫ t in b.lo y..b.hi y, g (fiber j y t) := by
  let e : ℝ × R n ≃ᵐ R (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm _
  have gi : Integrable (K.indicator g) := (integrable_indicator_iff mk).mpr hg
  have hgi := he.integrable_comp_of_integrable gi
  rw [Measure.volume_eq_prod] at hgi
  rw [← integral_indicator mk,← he.integral_comp',Measure.volume_eq_prod,
    integral_prod_symm (fun z => K.indicator g (e z)) hgi,← integral_indicator mp]
  apply integral_congr_ae
  filter_upwards with y
  change (∫ t : ℝ, K.indicator g (fiber j y t)) = _
  by_cases hy : y ∈ projection j '' K
  · rw [indicator_of_mem hy,intervalIntegral.integral_of_le (ends b hy),
      Measure.restrict_congr_set Ioc_ae_eq_Icc,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    simp [indicator,b.section_eq y hy t]
  rw [indicator_of_notMem hy]
  have out (t) : fiber j y t ∉ K := by
    intro h
    exact hy ⟨_,h,Fin.removeNth_insertNth _ _ _⟩
  simp [indicator_of_notMem,out]
abbrev SliceFubini := @p224_l38

theorem p224_l47 (b : Band K j) {y} (hy : y ∈ projection j '' K)
    (f : R (n+1) → ℂ) (h : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    (∫ t in b.lo y..b.hi y, pd j f (fiber j y t)) =
      f (fiber j y (b.hi y)) - f (fiber j y (b.lo y)) := by
  have d (t : ℝ) : HasDerivAt (fiber j y) (Pi.single j 1) t := by
    have e : fiber j y = update (fiber j y 0) j := by funext u; simp [fiber]
    rw [e]; exact hasDerivAt_update _ _ _
  have s (t) (ht : t ∈ Set.uIcc (b.lo y) (b.hi y)) : ContDiffAt ℝ ∞ f (fiber j y t) :=
    h _ ((b.section_eq y hy t).mpr (by rwa [uIcc_of_le (ends b hy)] at ht))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ fiber j y)
    (fun t ht => ((s t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (d t)) ?_
  apply ContinuousOn.intervalIntegrable
  intro t ht
  exact (((s t ht).continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := (Pi.single j 1 : R (n+1))))).comp
      (d t).continuousAt |>.continuousWithinAt
abbrev VerticalFundamentalTheorem := @p224_l47

-- Increasing projected coordinates have upper sign (-1)^j and opposite
-- lower sign. A side tangent to the j-axis pulls the omitted minor to zero.
def p224_l54 (b : Band K j) (f : R (n+1) → ℂ) :=
  parity j * ∫ y in projection j '' K, f (fiber j y (b.hi y)) - f (fiber j y (b.lo y))
abbrev GraphFlux := @p224_l54

theorem p224_l30 (b : Band K j) (c : IsCompact K) (f : R (n+1) → ℂ)
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    (∫ x in K, parity j * pd j f x) = GraphFlux b f := by
  have cp : Continuous (projection j) := continuous_pi fun i => continuous_apply (j.succAbove i)
  have dc : ContinuousOn (pd j f) K := fun x hx =>
    (((h x hx).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := (Pi.single j 1 : R (n+1))))).continuousWithinAt
  rw [integral_const_mul,p224_l38 b c.measurableSet (c.image cp).measurableSet _
    (dc.integrableOn_compact c)]
  exact congrArg (parity j * ·) (setIntegral_congr_fun (c.image cp).measurableSet
    fun _ hy => p224_l47 b hy f h)
abbrev StokesOmittedTerm := @p224_l30

theorem p224_l58 (B : ∀ i, Band K i) (c : IsCompact K) (o : IsOpen V) (s : K ⊆ V)
    {form : R (n+1) → A (n+1)} (h : Smooth V n form) :
    ∃ f : Fin (n+1) → R (n+1) → ℂ,
      (∀ i, ContDiffOn ℝ ∞ (f i) V) ∧ form = (∑ i, fun x => f i x • Omitted i) ∧
      (∀ x ∈ K, D form x = (∑ i, parity i * pd i (f i) x) • VolumeForm (n+1)) ∧
      (∫ x in K, ∑ i, parity i * pd i (f i) x) = ∑ i, GraphFlux (B i) (f i) := by
  obtain ⟨f,hf,e⟩ := p224_l57 h
  refine ⟨f,hf,e,?_,?_⟩
  · intro x hx
    rw [e]
    unfold Omitted p224_l26
    rw [d_sum o (s hx) _ _ (fun i => p220_l16.term (hf i) (blade_grade i.succAbove)),
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => p224_l28 i (smooth_at o (hf i) (s hx))
  have hi (i : Fin (n+1)) : IntegrableOn (fun x => parity i * pd i (f i) x) K :=
    (continuousOn_const.mul ((pd_smooth o (hf i) i).continuousOn.mono s)).integrableOn_compact c
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ =>
    p224_l30 (B i) c _ (fun x hx => (hf i).contDiffAt (o.mem_nhds (s hx)))
abbrev StokesByCoordinateGraphs := @p224_l58

abbrev p224_l12 := @MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
abbrev StokesOnBoxes := @p224_l12

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
