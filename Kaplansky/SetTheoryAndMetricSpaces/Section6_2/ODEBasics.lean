import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_2
open Set Metric
open scoped NNReal

abbrev odeFunctionSpace (A B : ℝ) := ↥(closedBall (0 : C(Icc (-A) A, ℝ)) B)
abbrev OdeFunctionSpace := odeFunctionSpace
abbrev picardOperator (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) := ODE.picard f 0 0 φ
abbrev PicardOperator := picardOperator

theorem shrinkODEInterval (A B K L : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hL : 0 < L) : ∃ a, 0 < a ∧ a ≤ A ∧ a*K ≤ B ∧ a*L < 1 := by
  refine ⟨min A (min (B/K) (1/(2*L))), lt_min hA (lt_min (div_pos hB hK) (by positivity)),
    min_le_left _ _, ?_, ?_⟩
  · exact (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_left _ _))
  · have h : min A (min (B/K) (1/(2*L))) ≤ 1/(2*L) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (show 0 < 2*L by positivity)).mp h
    nlinarith
abbrev ShrinkODEInterval := shrinkODEInterval

theorem odeFunctionSpaceComplete (A B : ℝ) (hB : 0 ≤ B) :
    CompleteSpace (odeFunctionSpace A B) ∧ Nonempty (odeFunctionSpace A B) ∧
    (∀ φ : C(Icc (-A) A, ℝ), φ ∈ closedBall 0 B ↔ ∀ t, |φ t| ≤ B) := by
  refine ⟨isClosed_closedBall.isComplete.completeSpace_coe, ⟨⟨0, mem_closedBall_self hB⟩⟩, ?_⟩
  intro φ
  simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ContinuousMap.norm_le (f := φ) hB
abbrev OdeFunctionSpaceComplete := odeFunctionSpaceComplete

theorem picardSelfMap (f : ℝ → ℝ → ℝ) (A B K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hAK : A*K ≤ B)
    (hf : ContinuousOn (Function.uncurry f) (Icc (-A) A ×ˢ Icc (-B) B))
    (hbound : ∀ t ∈ Icc (-A) A, ∀ y ∈ Icc (-B) B, |f t y| ≤ K) :
    ∃ T : odeFunctionSpace A B → odeFunctionSpace A B,
      ∀ φ, (∀ t : Icc (-A) A, (T φ).val t =
        ODE.picard f 0 0 (φ.val.IccExtend (by linarith)) t) ∧
        (∀ t : Icc (-A) A, |(T φ).val t| ≤ |(t : ℝ)| * K) := by
  classical
  have hI : -A ≤ A := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith, hA⟩
  have build (φ : odeFunctionSpace A B) :
      ∃ ψ : odeFunctionSpace A B,
        (∀ t : Icc (-A) A, ψ.val t = ODE.picard f 0 0 (φ.val.IccExtend hI) t) ∧
        (∀ t : Icc (-A) A, |ψ.val t| ≤ |(t : ℝ)| * K) := by
    let g : ℝ → ℝ := φ.val.IccExtend hI
    have hm : MapsTo g (Icc (-A) A) (Icc (-B) B) := by
      intro t ht
      have hb := (odeFunctionSpaceComplete A B hB).2.2 φ.val |>.mp φ.property
      change -B ≤ g t ∧ g t ≤ B
      rw [← abs_le]
      simpa only [g, ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht] using hb ⟨t,ht⟩
    have hg : ContinuousOn g (Icc (-A) A) := (φ.val.IccExtend hI).continuous.continuousOn
    have hp : ContinuousOn (ODE.picard f 0 0 g) (Icc (-A) A) :=
      fun t ht => (ODE.hasDerivWithinAt_picard_Icc h0 hf hg hm 0 ht).continuousWithinAt
    let ψ : C(Icc (-A) A, ℝ) := ⟨fun t => ODE.picard f 0 0 g t, hp.restrict⟩
    have hψ (t : Icc (-A) A) : |ψ t| ≤ |(t : ℝ)| * K := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
        (f := fun s => f s (g s)) (C := K) (fun s hs => by
          have hsI := uIcc_subset_Icc h0 t.property (uIoc_subset_uIcc hs)
          simpa only [Real.norm_eq_abs] using hbound s hsI (g s) (hm hsI))
      simpa only [ψ, ContinuousMap.coe_mk, ODE.picard_apply, zero_add, Real.norm_eq_abs,
        sub_zero, mul_comm] using hi
    refine ⟨⟨ψ, (odeFunctionSpaceComplete A B hB).2.2 ψ |>.mpr (fun t => ?_)⟩,
      fun _ => rfl, hψ⟩
    exact (hψ t).trans ((mul_le_mul_of_nonneg_right (abs_le.mpr t.property) hK).trans hAK)
  choose T hT using build
  exact ⟨T,hT⟩
abbrev PicardSelfMap := picardSelfMap

theorem odeIntegralEquivalence (f : ℝ → ℝ → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hf : ContinuousOn (Function.uncurry f) (Icc (-A) A ×ˢ Icc (-B) B))
    (y : ℝ → ℝ) (hy : ContinuousOn y (Icc (-A) A))
    (hm : MapsTo y (Icc (-A) A) (Icc (-B) B)) :
    (y 0 = 0 ∧ ∀ t ∈ Icc (-A) A, HasDerivWithinAt y (f t (y t)) (Icc (-A) A) t) ↔
      ∀ t ∈ Icc (-A) A, y t = ODE.picard f 0 0 y t := by
  have h0 : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith,hA⟩
  constructor
  · rintro ⟨hy0,hd⟩ t ht
    have hs := uIcc_subset_Icc h0 ht
    have he := ODE.picard_eq_of_hasDerivAt (hf.mono (prod_mono hs Subset.rfl))
      (fun s hs' => (hd s (hs hs')).mono hs) (hm.mono_left hs)
    simpa only [hy0] using he.symm
  · intro he
    refine ⟨?_, fun t ht => ?_⟩
    · simpa only [ODE.picard_apply₀] using he 0 h0
    · exact (ODE.hasDerivWithinAt_picard_Icc h0 hf hy hm 0 ht).congr_of_mem
        (fun s hs => (he s hs)) ht
abbrev OdeIntegralEquivalence := odeIntegralEquivalence

theorem picardContraction (f : ℝ → ℝ → ℝ) (A B : ℝ) (L : ℝ≥0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAL : A*L < 1)
    (hf : ContinuousOn (Function.uncurry f) (Icc (-A) A ×ˢ Icc (-B) B))
    (hL : ∀ t ∈ Icc (-A) A, LipschitzOnWith L (f t) (Icc (-B) B))
    (T : odeFunctionSpace A B → odeFunctionSpace A B)
    (hT : ∀ φ, ∀ t : Icc (-A) A, (T φ).val t =
      ODE.picard f 0 0 (φ.val.IccExtend (by linarith)) t) :
    ContractingWith ⟨A*L, mul_nonneg hA L.coe_nonneg⟩ T := by
  have hI : -A ≤ A := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith,hA⟩
  have hm (φ : odeFunctionSpace A B) :
      MapsTo (φ.val.IccExtend hI) (Icc (-A) A) (Icc (-B) B) := by
    intro t ht
    have hb := (odeFunctionSpaceComplete A B hB).2.2 φ.val |>.mp φ.property
    rw [mem_Icc, ← abs_le]
    simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht] using hb ⟨t,ht⟩
  refine ⟨hAL, LipschitzWith.of_dist_le_mul ?_⟩
  intro φ ψ
  change dist (T φ).val (T ψ).val ≤ (A*L) * dist φ.val ψ.val
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [hT,hT]
  let g : ℝ → ℝ := φ.val.IccExtend hI
  let h : ℝ → ℝ := ψ.val.IccExtend hI
  have hi (χ : odeFunctionSpace A B) :
      IntervalIntegrable (fun s => f s (χ.val.IccExtend hI s)) MeasureTheory.volume 0 t :=
    ((ODE.continuousOn_comp hf (χ.val.IccExtend hI).continuous.continuousOn (hm χ)).mono
      (uIcc_subset_Icc h0 t.property)).intervalIntegrable
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
    (f := fun s => f s (g s) - f s (h s)) (C := (L : ℝ)*dist φ.val ψ.val) (fun s hs => by
      have hsI := uIcc_subset_Icc h0 t.property (uIoc_subset_uIcc hs)
      have hd : dist (g s) (h s) ≤ dist φ.val ψ.val := by
        simpa only [g,h,ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hsI] using
          (ContinuousMap.dist_apply_le_dist (f := φ.val) (g := ψ.val) ⟨s,hsI⟩)
      have hl := (lipschitzOnWith_iff_dist_le_mul.mp (hL s hsI)) (g s) (hm φ hsI) (h s) (hm ψ hsI)
      simpa only [Real.dist_eq, Real.norm_eq_abs] using
        (hl.trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)))
  change dist (ODE.picard f 0 0 g t) (ODE.picard f 0 0 h t) ≤ _
  simp only [ODE.picard_apply, zero_add, Real.dist_eq]
  rw [← intervalIntegral.integral_sub (hi φ) (hi ψ)]
  have hbound : (L : ℝ)*dist φ.val ψ.val * |(t : ℝ)| ≤ (A*L)*dist φ.val ψ.val := by
    have := mul_le_mul_of_nonneg_left (abs_le.mpr t.property)
      (mul_nonneg L.coe_nonneg (dist_nonneg (x := φ.val) (y := ψ.val)))
    nlinarith
  have he' : |∫ s in 0..(t : ℝ), f s (g s) - f s (h s)| ≤ (L : ℝ)*dist φ.val ψ.val * |(t : ℝ)| := by
    simpa only [Real.norm_eq_abs, sub_zero] using he
  exact he'.trans hbound
abbrev PicardContraction := picardContraction

theorem picardUniqueSolution (f : ℝ → ℝ → ℝ) (A B K : ℝ) (L : ℝ≥0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hAK : A*K ≤ B) (hAL : A*L < 1)
    (hf : ContinuousOn (Function.uncurry f) (Icc (-A) A ×ˢ Icc (-B) B))
    (hbound : ∀ t ∈ Icc (-A) A, ∀ y ∈ Icc (-B) B, |f t y| ≤ K)
    (hL : ∀ t ∈ Icc (-A) A, LipschitzOnWith L (f t) (Icc (-B) B)) :
    ∃! φ : odeFunctionSpace A B, ∀ t : Icc (-A) A, φ.val t =
      ODE.picard f 0 0 (φ.val.IccExtend (by linarith)) t := by
  obtain ⟨T,hT⟩ := picardSelfMap f A B K hA hB hK hAK hf hbound
  have hc := picardContraction f A B L hA hB hAL hf hL T (fun φ => (hT φ).1)
  letI := (odeFunctionSpaceComplete A B hB).1
  letI := (odeFunctionSpaceComplete A B hB).2.1
  refine ⟨hc.fixedPoint T, ?_, ?_⟩
  · intro t
    rw [← (hT (hc.fixedPoint T)).1 t, hc.fixedPoint_isFixedPt.eq]
  · intro φ hφ
    apply hc.fixedPoint_unique
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact ((hT φ).1 t).trans (hφ t).symm
abbrev PicardUniqueSolution := picardUniqueSolution

theorem localODEExistenceUniqueness (f : ℝ → ℝ → ℝ) (A B K : ℝ) (L : ℝ≥0)
    (hA : 0 < A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hAK : A*K ≤ B) (hAL : A*L < 1)
    (hf : ContinuousOn (Function.uncurry f) (Icc (-A) A ×ˢ Icc (-B) B))
    (hbound : ∀ t ∈ Icc (-A) A, ∀ y ∈ Icc (-B) B, |f t y| ≤ K)
    (hL : ∀ t ∈ Icc (-A) A, LipschitzOnWith L (f t) (Icc (-B) B)) :
    ∃! φ : odeFunctionSpace A B,
      let y := φ.val.IccExtend (show -A ≤ A by linarith)
      y 0 = 0 ∧ ∀ t ∈ Icc (-A) A, HasDerivWithinAt y (f t (y t)) (Icc (-A) A) t := by
  have hI : -A ≤ A := by linarith
  have he (φ : odeFunctionSpace A B) :
      ((φ.val.IccExtend hI) 0 = 0 ∧ ∀ t ∈ Icc (-A) A,
        HasDerivWithinAt (φ.val.IccExtend hI) (f t (φ.val.IccExtend hI t)) (Icc (-A) A) t) ↔
      ∀ t : Icc (-A) A, φ.val t = ODE.picard f 0 0 (φ.val.IccExtend hI) t := by
    have hm : MapsTo (φ.val.IccExtend hI) (Icc (-A) A) (Icc (-B) B) := by
      intro t ht
      rw [mem_Icc, ← abs_le]
      have hb := (odeFunctionSpaceComplete A B hB).2.2 φ.val |>.mp φ.property
      simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht] using hb ⟨t,ht⟩
    rw [odeIntegralEquivalence f A B hA.le hf _ (φ.val.IccExtend hI).continuous.continuousOn hm]
    constructor
    · intro h t
      simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ t.property] using h t t.property
    · intro h t ht
      simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht] using h ⟨t,ht⟩
  obtain ⟨φ,hφ,hu⟩ := picardUniqueSolution f A B K L hA.le hB hK hAK hAL hf hbound hL
  exact ⟨φ,(he φ).mpr hφ,fun ψ hψ => hu ψ ((he ψ).mp hψ)⟩
abbrev LocalODEExistenceUniqueness := localODEExistenceUniqueness
end Kaplansky.SetTheoryAndMetricSpaces.Section6_2





