import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Stokes

/-!
## Strict coordinate fibers for an open domain, p. 224

Inclusive endpoints would contradict openness by p224_l23. For the
open-domain correction, keep the printed smooth bounds, take strict
fibers, and use one-sided traces of the coefficient at the two ends.
Lebl's Fubini and fundamental theorem argument needs an integrable
partial derivative. This gives integrability of the difference of
the traces even when neither trace is separately integrable.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Filter
open scoped ContDiff Topology

variable {n : ℕ} {U : Set (R (n+1))} {j : Fin (n+1)}

structure OpenBand (U : Set (R (n+1))) (j : Fin (n+1)) where
  isOpen : IsOpen U
  lo : R n → ℝ
  hi : R n → ℝ
  smoothLo : ContDiffOn ℝ ∞ lo (projection j '' U)
  smoothHi : ContDiffOn ℝ ∞ hi (projection j '' U)
  section_eq : ∀ y ∈ projection j '' U, ∀ t, fiber j y t ∈ U ↔ t ∈ Ioo (lo y) (hi y)

namespace OpenBand

variable (b : OpenBand U j)

lemma endsStrict {y} (hy : y ∈ projection j '' U) : b.lo y < b.hi y := by
  obtain ⟨x,hx,rfl⟩ := hy
  have h := (b.section_eq _ (mem_image_of_mem _ hx) (x j)).mp
    (by simpa [fiber,projection,Fin.insertNth_self_removeNth] using hx)
  exact h.1.trans h.2

lemma fiberDerivative (y : R n) (t : ℝ) :
    HasDerivAt (fiber j y) (Pi.single j 1) t := by
  have e : fiber j y = update (fiber j y 0) j := by funext u; simp [fiber]
  rw [e]
  exact hasDerivAt_update _ _ _

include b in
lemma openProjection : IsOpen (projection j '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have cont : Continuous (fun y => fiber j y (x j)) := by
    apply continuous_pi
    intro i
    refine j.succAboveCases ?_ (fun m => ?_) i
    · simp [fiber, continuous_const]
    simp [fiber, continuous_apply]
  have target : fiber j (projection j x) (x j) ∈ U := by
    simpa [fiber,projection,Fin.insertNth_self_removeNth] using hx
  refine mem_of_superset (cont.continuousAt.preimage_mem_nhds (b.isOpen.mem_nhds target)) ?_
  intro y hy
  exact ⟨_,hy,Fin.removeNth_insertNth _ _ _⟩

lemma graphEnds {y} (hy : y ∈ projection j '' U) :
    fiber j y (b.lo y) ∈ frontier U ∧ fiber j y (b.hi y) ∈ frontier U := by
  have cont : Continuous (fiber j y) := continuous_iff_continuousAt.mpr
    fun t => (fiberDerivative y t).continuousAt
  have sub : fiber j y '' Ioo (b.lo y) (b.hi y) ⊆ U :=
    image_subset_iff.mpr fun t ht => (b.section_eq y hy t).mpr ht
  have inc := (image_closure_subset_closure_image cont (s := Ioo (b.lo y) (b.hi y))).trans
    (closure_mono sub)
  rw [closure_Ioo (b.endsStrict hy).ne] at inc
  rw [frontier, b.isOpen.interior_eq]
  exact ⟨⟨inc (mem_image_of_mem _ (left_mem_Icc.mpr (b.endsStrict hy).le)),
    fun h => (lt_irrefl _) ((b.section_eq y hy _).mp h).1⟩,
    ⟨inc (mem_image_of_mem _ (right_mem_Icc.mpr (b.endsStrict hy).le)),
    fun h => (lt_irrefl _) ((b.section_eq y hy _).mp h).2⟩⟩

variable {f : R (n+1) → ℂ}

/-- Anchor the primitive at an interior point of each fiber. -/
def extendSlice (b : OpenBand U j) (f : R (n+1) → ℂ) (y : R n) (t : ℝ) :=
  let mid := (b.lo y + b.hi y) / 2
  f (fiber j y mid) + ∫ s in mid..t, pd j f (fiber j y s)

lemma slice {y : R n} (hy : y ∈ projection j '' U)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (int : Integrable (fun t => U.indicator (pd j f) (fiber j y t))) :
    Tendsto (f ∘ fiber j y) (𝓝[>] (b.lo y)) (𝓝 (b.extendSlice f y (b.lo y))) ∧
    Tendsto (f ∘ fiber j y) (𝓝[<] (b.hi y)) (𝓝 (b.extendSlice f y (b.hi y))) ∧
    (∫ t, U.indicator (pd j f) (fiber j y t)) =
      b.extendSlice f y (b.hi y) - b.extendSlice f y (b.lo y) := by
  let g := pd j f ∘ fiber j y
  have same : (fun t => U.indicator (pd j f) (fiber j y t)) =
      (Ioo (b.lo y) (b.hi y)).indicator g := by
    funext t
    simp [indicator, b.section_eq y hy t, g]
  rw [same] at int ⊢
  have ends := b.endsStrict hy
  have integrable : IntervalIntegrable g volume (b.lo y) (b.hi y) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ends.le).mpr
      ((integrable_indicator_iff measurableSet_Ioo).mp int)
  have derivative (t) (ht : t ∈ Ioo (b.lo y) (b.hi y)) :
      HasDerivAt (f ∘ fiber j y) (g t) t :=
    (diff _ ((b.section_eq y hy t).mpr ht)).hasFDerivAt.comp_hasDerivAt t
      (fiberDerivative y t)
  let mid := (b.lo y + b.hi y) / 2
  have inside : mid ∈ Ioo (b.lo y) (b.hi y) := ⟨by unfold mid; linarith, by unfold mid; linarith⟩
  have closed : Ioo (b.lo y) (b.hi y) ⊆ uIcc (b.lo y) (b.hi y) := by
    rw [uIcc_of_le ends.le]
    exact Ioo_subset_Icc_self
  have cont : ContinuousOn (b.extendSlice f y) (uIcc (b.lo y) (b.hi y)) :=
    continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' integrable (closed inside))
  have eq : EqOn (f ∘ fiber j y) (b.extendSlice f y) (Ioo (b.lo y) (b.hi y)) := by
    intro t ht
    have sub : uIcc mid t ⊆ Ioo (b.lo y) (b.hi y) := by
      intro s hs
      exact ⟨lt_of_lt_of_le (lt_min inside.1 ht.1) hs.1,
        lt_of_le_of_lt hs.2 (max_lt inside.2 ht.2)⟩
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => derivative s (sub hs)) (integrable.mono_set (sub.trans closed))
    change _ = (f ∘ fiber j y) mid + ∫ s in mid..t, g s
    rw [e, add_sub_cancel]
  have limit (x : ℝ) (hx : x ∈ uIcc (b.lo y) (b.hi y)) (s : Set ℝ)
      (hs : Ioo (b.lo y) (b.hi y) ∈ 𝓝[s] x) :
      Tendsto (f ∘ fiber j y) (𝓝[s] x) (𝓝 (b.extendSlice f y x)) :=
    ((cont x hx).mono_of_mem_nhdsWithin (mem_of_superset hs closed)).congr'
      (eventually_of_mem hs fun _ ht => (eq ht).symm)
  have left := limit _ left_mem_uIcc _ (Ioo_mem_nhdsGT ends)
  have right := limit _ right_mem_uIcc _ (Ioo_mem_nhdsLT ends)
  refine ⟨left, right, ?_⟩
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ends.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ends derivative integrable left right

end OpenBand

/-- The strict-fiber correction. Both endpoint graphs lie on the
frontier. The difference of the traces is integrable and its signed
integral equals that of the missing partial derivative. -/
theorem p224_l20_open (b : OpenBand U j) {f : R (n+1) → ℂ}
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x) (int : IntegrableOn (pd j f) U) :
    (∀ y ∈ projection j '' U, fiber j y (b.lo y) ∈ frontier U ∧
      fiber j y (b.hi y) ∈ frontier U) ∧
    ∃ lower upper : R n → ℂ,
      (∀ᵐ y ∂volume, y ∈ projection j '' U →
        Tendsto (f ∘ fiber j y) (𝓝[>] (b.lo y)) (𝓝 (lower y)) ∧
        Tendsto (f ∘ fiber j y) (𝓝[<] (b.hi y)) (𝓝 (upper y))) ∧
      IntegrableOn (fun y => upper y - lower y) (projection j '' U) ∧
      (∫ x in U, parity j * pd j f x) =
        parity j * ∫ y in projection j '' U, upper y - lower y := by
  let lower (y : R n) := b.extendSlice f y (b.lo y)
  let upper (y : R n) := b.extendSlice f y (b.hi y)
  let e : ℝ × R n ≃ᵐ R (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j).symm _
  have mu := b.isOpen.measurableSet
  have mp := b.openProjection.measurableSet
  have gi := (integrable_indicator_iff mu).mpr int
  have product := he.integrable_comp_of_integrable gi
  rw [Measure.volume_eq_prod] at product
  refine ⟨fun _ hy => b.graphEnds hy, lower, upper, ?_, ?_⟩
  · filter_upwards [product.prod_left_ae] with y good hy
    have h := b.slice hy diff good
    exact ⟨h.1,h.2.1⟩
  have agree : (fun y => ∫ t : ℝ, U.indicator (pd j f) (e (t,y))) =ᵐ[volume]
      (projection j '' U).indicator (fun y => upper y - lower y) := by
    filter_upwards [product.prod_left_ae] with y good
    by_cases hy : y ∈ projection j '' U
    · rw [indicator_of_mem hy]
      exact (b.slice hy diff good).2.2
    rw [indicator_of_notMem hy]
    have out (t) : fiber j y t ∉ U :=
      fun h => hy ⟨_,h,Fin.removeNth_insertNth _ _ _⟩
    change (∫ t, U.indicator (pd j f) (fiber j y t)) = 0
    simp [indicator_of_notMem, out]
  refine ⟨(integrable_indicator_iff mp).mp
    (product.integral_prod_right.congr agree), ?_⟩
  rw [integral_const_mul, ← integral_indicator mu, ← he.integral_comp', Measure.volume_eq_prod,
    integral_prod_symm (fun z => U.indicator (pd j f) (e z)) product,
    integral_congr_ae agree, integral_indicator mp]

abbrev OpenBandGraphFormula := @p224_l20_open

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
