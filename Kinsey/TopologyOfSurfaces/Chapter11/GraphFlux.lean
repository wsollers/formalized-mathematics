import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Constructions.Pi

/-! The divergence theorem on one side of a graph. A field of compact support has the same
total divergence on the side as its flux across the graph. The proof straightens the graph
by a shear, which keeps volumes and only needs a continuously differentiable height. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open MeasureTheory Set Function
open scoped ContDiff
noncomputable section
namespace Flux

/-- The sum of the partial derivatives of the components. -/
def divergence {n : ℕ} (G : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k, fderiv ℝ (G · k) x (Pi.single k 1)

/-- The half line on one side of zero, and the sign of its outward direction. -/
def half (above : Bool) : Set ℝ := if above then Ici 0 else Iic 0
def outer (above : Bool) : ℝ := if above then -1 else 1

lemma half_measurable (b : Bool) : MeasurableSet (half b) := by
  cases b
  · exact measurableSet_Iic
  · exact measurableSet_Ici

lemma half_deriv (b : Bool) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x in half b, deriv f x = outer b * f 0 := by
  cases b
  · change ∫ x in Iic 0, deriv f x = 1 * f 0
    rw [hc.integral_Iic_deriv_eq hf,one_mul]
  · change ∫ x in Ici 0, deriv f x = -1 * f 0
    rw [integral_Ici_eq_integral_Ioi,hc.integral_Ioi_deriv_eq hf,neg_one_mul]

section
variable {E : Type*} [NormedAddCommGroup E]

lemma slice_right {f : ℝ × E → ℝ} (hc : HasCompactSupport f) (s : ℝ) :
    HasCompactSupport fun y => f (s,y) :=
  .intro (hc.image continuous_snd) fun _ hy => image_eq_zero_of_notMem_tsupport
    fun k => hy ⟨_,k,rfl⟩

lemma slice_left {f : ℝ × E → ℝ} (hc : HasCompactSupport f) (y : E) :
    HasCompactSupport fun s => f (s,y) :=
  .intro (hc.image continuous_fst) fun _ hs => image_eq_zero_of_notMem_tsupport
    fun k => hs ⟨_,k,rfl⟩

variable [NormedSpace ℝ E]

lemma deriv_cont {f : E → ℝ} (hf : ContDiff ℝ 1 f) (v : E) :
    Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma deriv_compact {f : E → ℝ} (hc : HasCompactSupport f) (v : E) :
    HasCompactSupport fun x => fderiv ℝ f x v :=
  (hc.fderiv ℝ).comp_left (g := fun l : E →L[ℝ] ℝ => l v) rfl

variable [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

lemma whole {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have i := (deriv_cont hf v).integrable_of_hasCompactSupport (μ := μ) (deriv_compact hc v)
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := fun _ : E => (1:ℝ))
    (g := f) (v := v) (by simp) (by simpa using i)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => by fun_prop) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using e

lemma half_zero (b : Bool) {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : E) : ∫ z in half b ×ˢ univ, fderiv ℝ f z (0,v) ∂(volume : Measure ℝ).prod μ = 0 := by
  have i := (deriv_cont hf (0,v)).integrable_of_hasCompactSupport
    (μ := (volume : Measure ℝ).prod μ) (deriv_compact hc _)
  rw [setIntegral_prod _ i.integrableOn]
  refine (setIntegral_congr_fun (g := fun _ => (0:ℝ)) (half_measurable b) fun s _ => ?_).trans
    (by simp)
  change ∫ y in univ, fderiv ℝ f (s,y) (0,v) ∂μ = 0
  have sm : ContDiff ℝ 1 fun y => f (s,y) := hf.comp (contDiff_const.prodMk contDiff_id)
  rw [setIntegral_univ]
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (whole (μ := μ) sm (slice_right hc s) v)
  have d := ((hf.differentiable one_ne_zero (s,y)).hasFDerivAt).comp y
    ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
  exact (congrArg (· v) d.fderiv).symm

lemma half_top (b : Bool) {f : ℝ × E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {w : E → ℝ} (hw : Continuous w) :
    ∫ z in half b ×ˢ univ, w z.2 * fderiv ℝ f z (1,0) ∂(volume : Measure ℝ).prod μ =
      outer b * ∫ y, w y * f (0,y) ∂μ := by
  have i := ((hw.comp continuous_snd).mul (deriv_cont hf (1,(0:E)))).integrable_of_hasCompactSupport
    (μ := (volume : Measure ℝ).prod μ) ((deriv_compact hc _).mul_left)
  rw [← Measure.prod_restrict,integral_prod_symm _ (by
    rw [Measure.prod_restrict]; exact i.integrableOn),setIntegral_univ,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change ∫ s in half b, w y * fderiv ℝ f (s,y) (1,0) = outer b * (w y * f (0,y))
  have e : ∀ s, fderiv ℝ f (s,y) (1,0) = deriv (fun s => f (s,y)) s := fun s => by
    have d := ((hf.differentiable one_ne_zero (s,y)).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    exact d.deriv.symm
  simp_rw [e]
  have sm : ContDiff ℝ 1 fun s => f (s,y) := hf.comp (contDiff_id.prodMk contDiff_const)
  rw [integral_const_mul,half_deriv b sm (slice_left hc y)]
  ring
end

variable {n : ℕ} (i : Fin (n+1)) {g : (Fin n → ℝ) → ℝ}

/-- Move the flat wall to the graph. -/
def shear (hg : Continuous g) : ℝ × (Fin n → ℝ) ≃ₜ (Fin (n+1) → ℝ) where
  toFun z := i.insertNth (z.1 + g z.2) z.2
  invFun x := (x i - g (i.removeNth x),i.removeNth x)
  left_inv z := by simp
  right_inv x := by simp
  continuous_toFun := (continuous_fst.add (hg.comp continuous_snd)).finInsertNth i continuous_snd
  continuous_invFun := by
    have c : Continuous fun x : Fin (n+1) → ℝ => i.removeNth x :=
      continuous_pi fun j => continuous_apply _
    exact ((continuous_apply i).sub (hg.comp c)).prodMk c

lemma shear_preserves (hg : Continuous g) : MeasurePreserving (shear i hg) := by
  have a : MeasurePreserving (fun z : (Fin n → ℝ) × ℝ => (z.1,z.2 + g z.1)) :=
    (MeasurePreserving.id volume).skew_product (g := fun y s => s + g y)
      (by fun_prop) (.of_forall fun y => (measurePreserving_add_right volume (g y)).map_eq)
  have m := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  exact m.comp (Measure.measurePreserving_swap.comp (a.comp Measure.measurePreserving_swap))

lemma shear_smooth (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (shear i hg.continuous) := by
  refine contDiff_pi.mpr fun k => ?_
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j,rfl⟩
  · simp only [shear,Homeomorph.homeomorph_mk_coe,Equiv.coe_fn_mk,Fin.insertNth_apply_same]
    fun_prop
  · simp only [shear,Homeomorph.homeomorph_mk_coe,Equiv.coe_fn_mk,Fin.insertNth_apply_succAbove]
    fun_prop

lemma shear_deriv (hg : ContDiff ℝ 1 g) (z : ℝ × (Fin n → ℝ)) (t : ℝ) (v : Fin n → ℝ) :
    fderiv ℝ (shear i hg.continuous) z (t,v) = i.insertNth (t + fderiv ℝ g z.2 v) v := by
  have hd := (shear_smooth i hg).differentiable one_ne_zero z
  funext k
  change ((ContinuousLinearMap.proj k).comp (fderiv ℝ (shear i hg.continuous) z)) (t,v) = _
  rw [← fderiv_apply hd]
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j,rfl⟩
  · simp only [shear,Homeomorph.homeomorph_mk_coe,Equiv.coe_fn_mk,Fin.insertNth_apply_same]
    have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add
      ((hg.differentiable one_ne_zero z.2).hasFDerivAt.comp z hasFDerivAt_snd)
    exact congrArg (· (t,v)) d.fderiv
  · simp only [shear,Homeomorph.homeomorph_mk_coe,Equiv.coe_fn_mk,Fin.insertNth_apply_succAbove]
    have d := (hasFDerivAt_apply (𝕜 := ℝ) j z.2).comp z hasFDerivAt_snd
    exact congrArg (· (t,v)) d.fderiv

/-- The part of space on one side of a graph. -/
def side (above : Bool) (g : (Fin n → ℝ) → ℝ) : Set (Fin (n+1) → ℝ) :=
  {x | if above then g (i.removeNth x) ≤ x i else x i ≤ g (i.removeNth x)}

lemma side_shear (b : Bool) (hg : Continuous g) :
    shear i hg ⁻¹' side i b g = half b ×ˢ univ := by
  ext z
  cases b <;> simp [side,half,shear]

/-- The graph, and the upward vector across it. -/
def graphPoint (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ := i.insertNth (g y) y
def upward (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  i.insertNth 1 fun j => -fderiv ℝ g y (Pi.single j 1)

theorem graph_flux (b : Bool) (hg : ContDiff ℝ 1 g) {G : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    ∫ x in side i b g, divergence G x =
      outer b * ∫ y, ∑ k, G (graphPoint i g y) k * upward i g y k := by
  let S := shear i hg.continuous
  let H (k : Fin (n+1)) (z : ℝ × (Fin n → ℝ)) : ℝ := G (S z) k
  have sG (k) : ContDiff ℝ 1 (G · k) := contDiff_pi.mp hG k
  have sH (k) : ContDiff ℝ 1 (H k) := (sG k).comp (shear_smooth i hg)
  have cH (k) : HasCompactSupport (H k) :=
    (hc.comp_left (g := fun v : Fin (n+1) → ℝ => v k) rfl).comp_homeomorph S
  have dH (k z t v) : fderiv ℝ (H k) z (t,v) =
      fderiv ℝ (G · k) (S z) (i.insertNth (t + fderiv ℝ g z.2 v) v) := by
    have d := ((sG k).differentiable one_ne_zero (S z)).hasFDerivAt.comp z
      ((shear_smooth i hg).differentiable one_ne_zero z).hasFDerivAt
    rw [← shear_deriv i hg]
    exact congrArg (· (t,v)) d.fderiv
  have top (k z) : fderiv ℝ (H k) z (1,0) = fderiv ℝ (G · k) (S z) (Pi.single i 1) := by
    rw [dH,map_zero,add_zero,Fin.insertNth_zero_right]
  have flat (k z) (j : Fin n) : fderiv ℝ (G · k) (S z) (Pi.single (i.succAbove j) 1) =
      fderiv ℝ (H k) z (0,Pi.single j 1) -
        fderiv ℝ g z.2 (Pi.single j 1) * fderiv ℝ (H k) z (1,0) := by
    rw [top,dH,← smul_eq_mul,← map_smul,← map_sub]
    congr 1
    funext l
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨m,rfl⟩
    · simp [(Fin.succAbove_ne _ j).symm]
    · simp [Pi.single_apply,Fin.succAbove_ne]
  have split (z) : divergence G (S z) = (1 * fderiv ℝ (H i) z (1,0)) +
      ∑ j : Fin n, (fderiv ℝ (H (i.succAbove j)) z (0,Pi.single j 1) -
        fderiv ℝ g z.2 (Pi.single j 1) * fderiv ℝ (H (i.succAbove j)) z (1,0)) := by
    rw [divergence,Fin.sum_univ_succAbove _ i,top,one_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => flat _ z j)
  have cg (j : Fin n) : Continuous fun y => fderiv ℝ g y (Pi.single j 1) :=
    deriv_cont hg _
  have i0 (k) (v : ℝ × (Fin n → ℝ)) : Integrable fun z => fderiv ℝ (H k) z v :=
    (deriv_cont (sH k) v).integrable_of_hasCompactSupport (deriv_compact (cH k) v)
  have i1 (k) {w : (Fin n → ℝ) → ℝ} (hw : Continuous w) :
      Integrable fun z => w z.2 * fderiv ℝ (H k) z (1,0) :=
    ((hw.comp continuous_snd).mul (deriv_cont (sH k) _)).integrable_of_hasCompactSupport
      (deriv_compact (cH k) _).mul_left
  have i2 (k) {w : (Fin n → ℝ) → ℝ} (hw : Continuous w) : Integrable fun y => w y * H k (0,y) :=
    (hw.mul ((sH k).continuous.comp (continuous_const.prodMk continuous_id)))
      |>.integrable_of_hasCompactSupport (slice_right (cH k) 0).mul_left
  have e := (shear_preserves i hg.continuous).setIntegral_preimage_emb
    (S.toMeasurableEquiv.measurableEmbedding) (divergence G) (side i b g)
  rw [side_shear] at e
  rw [← e]
  change ∫ z in half b ×ˢ univ, divergence G (S z) = _
  simp_rw [split]
  have i3 (j : Fin n) : IntegrableOn (fun z => fderiv ℝ (H (i.succAbove j)) z (0,Pi.single j 1) -
      fderiv ℝ g z.2 (Pi.single j 1) * fderiv ℝ (H (i.succAbove j)) z (1,0)) (half b ×ˢ univ) :=
    ((i0 _ _).sub (i1 _ (cg j))).integrableOn
  rw [integral_add (i1 i continuous_const).integrableOn (integrable_finsetSum _ fun j _ => i3 j),
    integral_finsetSum _ fun j _ => i3 j]
  rw [Measure.volume_eq_prod,half_top b (sH i) (cH i) continuous_const]
  have t (j : Fin n) : ∫ z in half b ×ˢ univ, fderiv ℝ (H (i.succAbove j)) z (0,Pi.single j 1) -
      fderiv ℝ g z.2 (Pi.single j 1) * fderiv ℝ (H (i.succAbove j)) z (1,0)
        ∂(volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) =
      outer b * ∫ y, -fderiv ℝ g y (Pi.single j 1) * H (i.succAbove j) (0,y) := by
    refine (integral_sub (i0 (i.succAbove j) (0,Pi.single j 1)).integrableOn
      (i1 (i.succAbove j) (cg j)).integrableOn).trans ?_
    rw [Measure.volume_eq_prod]
    rw [half_zero b (sH _) (cH _),half_top b (sH _) (cH _) (cg j),zero_sub]
    simp_rw [neg_mul]
    rw [integral_neg,mul_neg]
  have i4 (j : Fin n) : Integrable fun y =>
      -fderiv ℝ g y (Pi.single j 1) * H (i.succAbove j) (0,y) := i2 _ (cg j).neg
  rw [Finset.sum_congr rfl fun j _ => t j,← Finset.mul_sum,← mul_add,
    ← integral_finsetSum _ fun j _ => i4 j,
    ← integral_add (i2 i continuous_const) (integrable_finsetSum _ fun j _ => i4 j)]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h0 (k) : H k (0,y) = G (graphPoint i g y) k := by
    simp [H,S,shear,graphPoint]
  simp only [h0]
  rw [Fin.sum_univ_succAbove _ i]
  simp [upward,mul_comm]

end Flux
end
end Kinsey.TopologyOfSurfaces.Chapter11
