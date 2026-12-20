import Lebl.BasicAnalysis2.Chapter10.OpenChange
import Lebl.BasicAnalysis2.Chapter10.BlockBounds
import Lebl.BasicAnalysis2.Chapter08.Norms
import Lebl.BasicAnalysis1.Chapter05.Fundamental
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Filter MeasureTheory Function Lebl.BasicAnalysis1.Chapter05
open scoped Topology Classical ENNReal

abbrev p134_l06 := @theorem_5_3_5
abbrev SignedSubstitution := @p134_l06 -- 134:6-15 The oriented one-variable rule retains the derivative sign and the ordered image endpoints.

theorem p134_l23 {a b : ℝ} (e : a ≤ b) {g d f : ℝ → ℝ}
    (d₁ : COne g d a b) (i : InjOn g (Icc a b)) (c : ContinuousOn f (g '' Icc a b)) :
    ∃ l r, l ≤ r ∧ g '' Icc a b = Icc l r ∧ RI f l r ∧
      Has (fun t => f (g t)*|d t|) a b (area f l r) := by
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr e) d₁.cont
  obtain ⟨y,hy,M⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e) d₁.cont
  have u : g '' Icc a b = Icc (g x) (g y) := by
    refine Subset.antisymm ?_ (isPreconnected_Icc.intermediate_value hx hy d₁.cont)
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨m ht,M ht⟩
  have k : ContinuousOn (fun t => f (g t)*|d t|) (Icc a b) :=
    (c.comp d₁.cont (mapsTo_image g _)).mul d₁.2.abs
  rw [u] at c
  refine ⟨g x,g y,m hy,u,lemma_5_2_7 (m hy) c,lemma_5_2_7 e k,?_⟩
  rw [continuousBridge e k,continuousBridge (m hy) c,intervalIntegral.integral_of_le e,
    intervalIntegral.integral_of_le (m hy),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← u,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc d₁.1 i f]
  simp only [smul_eq_mul,mul_comm]
abbrev UnsignedSubstitution := @p134_l23 -- 134:16-35 On an injective C¹ interval map, sorting the image endpoints goes with an absolute derivative. Both integrals are proper.

theorem p134_l50 {a b : ℝ} (h : a ≤ b) (L : ℝ) :
    (fun t => L*t) '' Icc a b = uIcc (L*a) (L*b) ∧
    volume.real ((fun t => L*t) '' Icc a b) = |L| * (b-a) := by
  have c : ContinuousOn (fun t => L*t) (Icc a b) := by fun_prop
  have z : (fun t => L*t) '' Icc a b = uIcc (L*a) (L*b) := by
    rcases le_total 0 L with k|k
    · rw [uIcc_of_le (mul_le_mul_of_nonneg_left h k)]
      exact c.image_Icc_of_monotoneOn h fun _ _ _ _ r => mul_le_mul_of_nonneg_left r k
    rw [uIcc_of_ge (mul_le_mul_of_nonpos_left h k)]
    exact c.image_Icc_of_antitoneOn h fun _ _ _ _ r => mul_le_mul_of_nonpos_left r k
  refine ⟨z,?_⟩
  rw [z]
  rcases le_total 0 L with k|k
  · rw [uIcc_of_le (mul_le_mul_of_nonneg_left h k),
      Real.volume_real_Icc_of_le (mul_le_mul_of_nonneg_left h k),abs_of_nonneg k,mul_sub]
  rw [uIcc_of_ge (mul_le_mul_of_nonpos_left h k),
    Real.volume_real_Icc_of_le (mul_le_mul_of_nonpos_left h k),abs_of_nonpos k]
  ring
abbrev LinearLength := @p134_l50 -- 134:42-53 Multiplication by a real scalar sends the interval to the unordered interval of its endpoint images and scales length by its modulus.

variable {ι : Type} [Fintype ι] {s u : Set (X ι)} {g : X ι → X ι} {f : X ι → ℝ}

theorem p135_l03 (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (d : ContDiffOn ℝ 1 g u)
    (z : ∀ x ∈ s, Jac g x ≠ 0) :
    ∃ F : Finset (Set (X ι)), s ⊆ ⋃ t ∈ F, t ∧
      (∀ t ∈ F, ClosedRectangle t ∧ t ⊆ u ∧ ∀ x ∈ t, Jac g x ≠ 0) ∧
      ∀ t ∈ F, ∀ v ∈ F, t ≠ v → Disjoint (interior t) (interior v) := by
  have h : IsOpen {x ∈ u | Jac g x ≠ 0} :=
    (jacCont o d).isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  obtain ⟨F,p,q,r⟩ := exercise_10_7_2 c h (fun x hx => ⟨k hx,z x hx⟩)
  refine ⟨F,p,fun t ht => ?_,r⟩
  obtain ⟨a,b⟩ := q t ht
  exact ⟨a,fun _ hx => (b hx).1,fun _ hx => (b hx).2⟩
abbrev NonsingularBoxCover := @p135_l03 -- 135:3-9 Choose the finite cover inside the open nonzero locus of the Jacobian, not just inside the given neighborhood.

theorem p135_l05 {t : Set (X ι)} (j : Jordan s) (y : Jordan t) (l : s ⊆ t)
    (r : OnRegion s f) : OnRegion t (s.indicator f) ∧ RegionInt t (s.indicator f) = RegionInt s f := by
  have e : t.indicator (s.indicator f) = s.indicator f := by
    funext x
    by_cases h : x ∈ s
    · exact indicator_of_mem (l h) _
    by_cases u : x ∈ t <;> simp [u,h]
  obtain ⟨a,b,k⟩ := enclose (boundedJordan y)
  exact ⟨⟨a,b,k,by rw [e]; exact (p125_l10 r (l.trans k)).1⟩,
    by rw [RegionInt,p125_l03,e]; rfl⟩
abbrev ZeroExtensionToLargerRegion := @p135_l05 -- 135:5-8 Zero extension to a larger Jordan domain preserves proper integrability and the value.

lemma derivativeEquiv {x : X ι} (z : Jac g x ≠ 0) :
    ∃ A : X ι ≃L[ℝ] X ι, A.toContinuousLinearMap = fderiv ℝ g x := by
  have k : IsUnit (fderiv ℝ g x).toLinearMap.det := isUnit_iff_ne_zero.mpr z
  refine ⟨(LinearMap.equivOfIsUnitDet k).toContinuousLinearEquiv,?_⟩
  ext t : 1
  exact LinearMap.equivOfIsUnitDet_apply k t

theorem p135_l09 (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (d : ContDiffOn ℝ 1 g u)
    (z : ∀ x ∈ s, Jac g x ≠ 0) :
    (∀ x ∈ s, IsUnit (fderiv ℝ g x)) ∧
    ContinuousOn (fun x => Ring.inverse (fderiv ℝ g x)) s ∧
    ∃ M : ℝ, 1 < M ∧ ∀ x ∈ s, ‖Ring.inverse (fderiv ℝ g x)‖ ≤ M := by
  have w (x) (hx : x ∈ s) : IsUnit (fderiv ℝ g x) := by
    obtain ⟨A,e⟩ := derivativeEquiv (z x hx)
    rw [← e]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr A.bijective
  have q : ContinuousOn (fun x => Ring.inverse (fderiv ℝ g x)) s :=
    Chapter08.proposition_8_2_6_ii.comp ((d.continuousOn_fderiv_of_isOpen o le_rfl).mono k) w
  obtain ⟨B,h⟩ := c.exists_bound_of_continuousOn q
  exact ⟨w,q,|B|+2,by linarith [abs_nonneg B],fun x hx => by linarith [h x hx,le_abs_self B]⟩
abbrev InverseDerivativeBound := @p135_l09 -- 135:9-21 The inverse differentials vary continuously on the compact set and have a common norm bound greater than one.

theorem p135_l22 (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (d : ContDiffOn ℝ 1 g u)
    {ε M : ℝ} (e : 0 < ε) (m : 0 < M) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → ‖fderiv ℝ g x - fderiv ℝ g y‖ < ε/M := by
  obtain ⟨δ,p,h⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous ((d.continuousOn_fderiv_of_isOpen o le_rfl).mono k))
    _ (div_pos e m)
  exact ⟨δ,p,fun _ a _ b q => by rw [← dist_eq_norm]; exact h _ a _ b q⟩
abbrev SmallDerivativeVariation := @p135_l22 -- 135:22-49 On the compact set a single distance cutoff controls the variation of every pair of derivatives.

theorem p135_l55 {a b : X ι} (o : IsOpen u) (k : Icc a b ⊆ u)
    (d : ContDiffOn ℝ 1 g u) (i : InjOn g u) (z : ∀ x ∈ Icc a b, Jac g x ≠ 0)
    (r : OnRegion (g '' Icc a b) f) {ε : ℝ} (e : 0 < ε) :
    let F := fun x => f (g x) * |Jac g x|
    ∃ P, U (Icc a b) F P < RInt (Icc a b) F + ε := by
  have j := exercise_10_5_2 isCompact_Icc.isBounded (convex_Icc a b)
  have h := (theorem_10_7_2 o k isCompact_Icc j d i z r).2.1
  obtain ⟨P,p,_⟩ := p124_l06 ((compactChar j isCompact_Icc).mp h) e
  exact ⟨P,p⟩
abbrev WeightedUpperApproximation := @p135_l55 -- 135:50-58 The Jacobian-weighted integrand admits a grid whose upper sum is within any given positive tolerance of its proper integral.

theorem p135_l65 (o : IsOpen u) (k : s ⊆ u) (c : IsCompact s) (d : ContDiffOn ℝ 1 g u)
    (n : s.Nonempty) : ∃ x ∈ s, ∀ y ∈ s, |Jac g x| ≤ |Jac g y| :=
  by
    obtain ⟨x,hx,p⟩ := c.exists_isMinOn n ((jacCont o d).abs.mono k)
    exact ⟨x,hx,fun _ hy => p hy⟩
abbrev MinimumJacobian := @p135_l65 -- 135:65-66 The absolute Jacobian attains its minimum on each nonempty compact cell.

theorem p135_l67 {x y : X ι} {ε δ : ℝ} (e : 0 ≤ ε) (v : Convex ℝ s)
    (d : ∀ t ∈ s, DifferentiableAt ℝ g t) (a : x ∈ s) (b : y ∈ s)
    (w : ‖y-x‖ ≤ δ) (h : ∀ t ∈ s, ‖fderiv ℝ g t - ContinuousLinearMap.id ℝ (X ι)‖ ≤ ε) :
    ‖g y-g x-(y-x)‖ ≤ δ*ε := by
  exact (v.norm_image_sub_le_of_norm_fderiv_le' d h a b).trans
    ((mul_le_mul_of_nonneg_left w e).trans_eq (mul_comm _ _))
abbrev NearIdentityDisplacement := @p135_l67 -- 135:67-119 On a convex cell the deviation of the image displacement from the original displacement is at most diameter times derivative error.

theorem p136_l22 (A : X ι ≃L[ℝ] X ι) (B : X ι →L[ℝ] X ι) {M ε : ℝ}
    (m : 0 < M) (b : ‖A.symm.toContinuousLinearMap‖ ≤ M)
    (p : ‖B-A.toContinuousLinearMap‖ < ε/M) :
    ‖A.symm.toContinuousLinearMap.comp B - ContinuousLinearMap.id ℝ (X ι)‖ < ε := by
  have w : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (X ι) := by ext x : 1; exact A.symm_apply_apply x
  rw [← w,← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
  exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ m).mp p)
abbrev NormalizeDerivative := @p136_l22 -- 136:22-54 Composing with the inverse of the selected derivative turns the nearby differentials into perturbations of the identity.

theorem p136_l86 {a b x : X ι} {δ ε M : ℝ} (d : 0 ≤ δ) (e : 0 ≤ ε) (m : 0 < M)
    (A : X ι ≃L[ℝ] X ι) (l : ‖A.symm.toContinuousLinearMap‖ ≤ M)
    (hx : x ∈ Icc a b) (h : ∀ y ∈ Icc a b, ‖y-x‖ ≤ δ)
    (c : ∀ i, δ ≤ 2*Real.sqrt (Fintype.card ι)*(b i-a i))
    (v : ∀ y ∈ Icc a b, DifferentiableAt ℝ g y)
    (q : ∀ y ∈ Icc a b, ‖fderiv ℝ g y - A.toContinuousLinearMap‖ < ε/M) :
    volume (g '' Icc a b) ≤ ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det| *
      ENNReal.ofReal (BoxVolume a b * (1+4*Real.sqrt (Fintype.card ι)*ε)^Fintype.card ι) := by
  let F := A.symm ∘ g
  have r (t) (ht : t ∈ Icc a b) :
      HasFDerivAt F (A.symm.toContinuousLinearMap.comp (fderiv ℝ g t)) t :=
    A.symm.toContinuousLinearMap.hasFDerivAt.comp t (v t ht).hasFDerivAt
  let a' := fun i => a i-δ*ε
  let b' := fun i => b i+δ*ε
  let B := Icc a' b'
  have u : g '' Icc a b ⊆ (fun t => (A x - g x) + t) ⁻¹' (A.toLinearEquiv.toLinearMap '' B) := by
    rintro _ ⟨y,hy,rfl⟩
    have t := p135_l67 (g := F) e (convex_Icc a b) (fun p hp => (r p hp).differentiableAt)
      hx hy (h y hy) (fun z hz => by rw [(r z hz).fderiv]; exact (p136_l22 A _ m l (q z hz)).le)
    have coord (i) : |F y i-F x i-(y i-x i)| ≤ δ*ε := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (F y-F x-(y-x)) i).trans t
    refine ⟨x+(F y-F x),⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · change a i-δ*ε ≤ x i+(F y i-F x i)
      linarith [(abs_le.mp (coord i)).1,hy.1 i]
    · change x i+(F y i-F x i) ≤ b i+δ*ε
      linarith [(abs_le.mp (coord i)).2,hy.2 i]
    change A (x+(A.symm (g y)-A.symm (g x))) = _
    rw [map_add,map_sub,A.apply_symm_apply,A.apply_symm_apply]
    abel
  have ab : a ≤ b := hx.1.trans hx.2
  have p : a' ≤ b' := fun i => by unfold a' b'; linarith [ab i,mul_nonneg d e]
  refine (measure_mono u).trans ?_
  rw [measure_preimage_add,Measure.addHaar_image_linearMap]
  apply mul_le_mul_right
  have w := p135_l122 a b ab e d c
  have k : BoxVolume a' b' = ∏ i, (b i-a i+2*δ*ε) := by
    apply Finset.prod_congr rfl
    intro i _; unfold a' b'; ring
  have z : volume B = ENNReal.ofReal (BoxVolume a' b') := by
    rw [← (volumes p).1,measureReal_def,ENNReal.ofReal_toReal (measure_Icc_lt_top.ne)]
  rw [z,k]
  exact ENNReal.ofReal_le_ofReal w
abbrev LocalVolumeDistortion := @p136_l86 -- 136:54-97 Translate each image displacement, undo the selected linear map and fit the result inside the padded cell. Haar scaling yields the determinant-weighted upper bound.

theorem p136_l98 (r : OnRegion s f) :
    OnRegion s (fun x => max (f x) 0) ∧ OnRegion s (fun x => max (-f x) 0) ∧
    (∀ x, f x = max (f x) 0 - max (-f x) 0) := by
  obtain ⟨a,b,k,h⟩ := r
  obtain ⟨p,q,_,_⟩ := p122_l04 h
  refine ⟨⟨a,b,k,?_⟩,⟨a,b,k,?_⟩,?_⟩
  · have e : s.indicator (fun x => max (f x) 0) = fun x => max (s.indicator f x) 0 := by
      funext x; by_cases hx : x ∈ s <;> simp [hx]
    rwa [e]
  · have e : s.indicator (fun x => max (-f x) 0) = fun x => max (-s.indicator f x) 0 := by
      funext x; by_cases hx : x ∈ s <;> simp [hx]
    rwa [e]
  intro x
  rcases le_total (f x) 0 with u|u
  · rw [max_eq_right u,max_eq_left (neg_nonneg.mpr u),zero_sub,neg_neg]
  rw [max_eq_left u,max_eq_right (neg_nonpos.mpr u),sub_zero]
abbrev SignedRegionParts := @p136_l98 -- 136:98-137:4 The two nonnegative parts of a proper region integrand remain properly integrable and their difference recovers it.

theorem p137_l05 {x : X ι} (hx : x ∈ s) (q : IsCompact (g '' s))
    (j : Jordan (g '' s)) (r : OnRegion (g '' s) f) (n : ∀ y ∈ g '' s, 0 ≤ f y)
    (m : ∀ y ∈ s, |Jac g x| ≤ |Jac g y|)
    (b : Limited s (fun y => f (g y) * |Jac g y|)) {C : ℝ} (p : 0 ≤ C)
    (v : volume.real (g '' s) ≤ C * (|Jac g x| * volume.real s)) :
    RegionInt (g '' s) f ≤ C * (sSup ((fun y => f (g y) * |Jac g y|) '' s) * volume.real s) := by
  let F := fun y => f (g y) * |Jac g y|
  let M := sSup (f '' (g '' s))
  have a := (compactChar j q).mp r
  have t (y) (hy : y ∈ g '' s) : f y ≤ M :=
    le_csSup (bounds a.2.1 Subset.rfl).2 (mem_image_of_mem f hy)
  have h := mem_image_of_mem g hx
  have w : 0 ≤ M := (n _ h).trans (t _ h)
  have k : M * |Jac g x| ≤ sSup (F '' s) := by
    by_cases z : |Jac g x| = 0
    · rw [z,mul_zero]
      exact (mul_nonneg (n _ h) (abs_nonneg _)).trans
        (le_csSup (bounds b Subset.rfl).2 (mem_image_of_mem F hx))
    have d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm z)
    apply (le_div_iff₀ d).mp
    apply csSup_le ⟨_,mem_image_of_mem f h⟩
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact (le_div_iff₀ d).mpr ((mul_le_mul_of_nonneg_left (m y hy)
      (n _ (mem_image_of_mem g hy))).trans
        (le_csSup (bounds b Subset.rfl).2 (mem_image_of_mem F hy)))
  rw [regionBridge j r,← bridge a]
  calc
    _ ≤ M * volume.real (g '' s) := (proposition_10_1_8 a (fun y hy => ⟨n y hy,t y hy⟩)).2
    _ ≤ M * (C * (|Jac g x| * volume.real s)) := mul_le_mul_of_nonneg_left v w
    _ = C * ((M * |Jac g x|) * volume.real s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k measureReal_nonneg) p
abbrev WeightedCellComparison := @p137_l05 -- 137:5-65 For nonnegative data, a cell's volume distortion at a minimizing point bounds its image integral by the same factor times the weighted upper summand.

theorem p137_l66 {α : Type} {T : α → Set (X ι)} (F : Finset α)
    (q : ∀ i, IsCompact (T i)) (j : ∀ i, Jordan (T i))
    (e : ∀ i k, i ≠ k → volume (T i ∩ T k) = 0)
    (r : OnRegion (⋃ i ∈ F, T i) f) :
    RegionInt (⋃ i ∈ F, T i) f = ∑ i ∈ F, RegionInt (T i) f := by
  have c := F.isCompact_biUnion (fun i _ => q i)
  have y := finiteJordan F T j
  have a := (compactChar y c).mp r
  have b (i) (hi : i ∈ F) : Riemann (T i) f :=
    proposition_10_1_13 a (q i) (fun _ hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩)
  have aux (D : Finset α) (h : ∀ i ∈ D, IntegrableOn f (T i)) :
      (∫ x in ⋃ i ∈ D, T i, f x) = ∑ i ∈ D, ∫ x in T i, f x := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      have hd (k) (hk : k ∈ D) := h k (Finset.mem_insert_of_mem hk)
      have z : AEDisjoint volume (T i) (⋃ k ∈ D, T k) := by
        change volume (T i ∩ ⋃ k ∈ D, T k) = 0
        rw [inter_iUnion₂]
        exact (measure_biUnion_null_iff D.countable_toSet).2 fun k hk => e i k (fun u => hi (u.symm ▸ hk))
      rw [Finset.set_biUnion_insert,Finset.sum_insert hi,
        setIntegral_union₀ z (D.measurableSet_biUnion
          (fun k _ => (q k).measurableSet)).nullMeasurableSet
          (h _ (Finset.mem_insert_self _ _)) (integrableOn_finset_iUnion.mpr hd),ih hd]
  rw [regionBridge y r,aux F (fun i hi => integrable (b i hi))]
  exact Finset.sum_congr rfl fun i hi =>
    (regionBridge (j i) ((compactChar (j i) (q i)).mpr (b i hi))).symm
abbrev NullOverlapAdditivity := @p137_l66 -- 137:66-75 Compact Jordan pieces whose pairwise intersections are null add without duplicate contributions to the proper region integral.

theorem p137_l73 {t : Set (X ι)} (k : s ⊆ u) (l : t ⊆ u) (i : InjOn g u)
    (v : DifferentiableOn ℝ g u) (n : volume (s ∩ t) = 0) :
    volume ((g '' s) ∩ (g '' t)) = 0 := by
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (v.mono (inter_subset_left.trans k)) n)
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,e⟩
  exact ⟨x,⟨hx,(i (l hy) (k hx) e) ▸ hy⟩,rfl⟩
abbrev ImageOverlapNull := @p137_l73 -- 137:73-75 Injectivity confines overlaps of images to images of overlaps, and differentiability preserves their nullity.

theorem p137_l75 (n : ℕ) {I J : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → J ≤ (1 + 4 * Real.sqrt n * ε)^n * (I + ε)) : J ≤ I := by
  let H := fun ε : ℝ => (1 + 4 * Real.sqrt n * ε)^n * (I + ε)
  have t := (show ContinuousWithinAt H (Ioi 0) 0 by unfold H; fun_prop).tendsto
  have k : J ≤ H 0 := ge_of_tendsto t (by
    filter_upwards [self_mem_nhdsWithin] with ε p using h ε p)
  simpa [H] using k
abbrev DistortionLimit := @p137_l75 -- 137:74-86 Let the positive tolerance decrease to zero in the finite comparison; the distortion factor tends to one.

theorem p137_l87 (o : IsOpen u) (d : ContDiffOn ℝ 1 g u) (i : InjOn g u)
    {x : X ι} (a : x ∈ u) (z : Jac g x ≠ 0) :
    invFunOn g u (g x) = x ∧ Jac (invFunOn g u) (g x) * Jac g x = 1 := by
  obtain ⟨A,r⟩ := derivativeEquiv z
  have e : HasStrictFDerivAt g A.toContinuousLinearMap x := by
    rw [r]; exact (d.contDiffAt (o.mem_nhds a)).hasStrictFDerivAt one_ne_zero
  have h : ∀ᶠ y in 𝓝 x, invFunOn g u (g y) = y :=
    (eventually_mem_set.mpr (o.mem_nhds a)).mono fun _ hy => i.leftInvOn_invFunOn hy
  have v := (e.to_local_left_inverse h).hasFDerivAt.fderiv
  refine ⟨h.self_of_nhds,?_⟩
  unfold Jac p134_l65
  rw [v,← r]
  change A.symm.toLinearEquiv.toLinearMap.det * A.toLinearEquiv.toLinearMap.det = 1
  rw [← LinearMap.det_comp,show A.symm.toLinearEquiv.toLinearMap.comp A.toLinearEquiv.toLinearMap =
    LinearMap.id from by apply LinearMap.ext; intro t; exact A.symm_apply_apply t,LinearMap.det_id]
abbrev InverseJacobianProduct := @p137_l87 -- 137:87-91 At each nonsingular point the inverse on the image agrees locally with a differentiable inverse, and the two Jacobians multiply to one.

theorem p137_l92 (o : IsOpen u) (k : s ⊆ u) (d : ContDiffOn ℝ 1 g u)
    (i : InjOn g u) (z : ∀ x ∈ s, Jac g x ≠ 0) (f : X ι → ℝ) :
    let v := invFunOn g u
    v '' (g '' s) = s ∧ EqOn (fun y => f (g (v y)) * |Jac g (v y)| * |Jac v y|) f (g '' s) := by
  intro v
  have h (x) (hx : x ∈ s) := p137_l87 o d i (k hx) (z x hx)
  constructor
  · rw [image_image]
    exact Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; change invFunOn g u (g x) ∈ s; rwa [(h x hx).1])
      (fun x hx => ⟨x,hx,(h x hx).1⟩)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,b⟩ := h x hx
  change v (g x) = x at a
  change Jac v (g x) * Jac g x = 1 at b
  dsimp only
  rw [a,mul_assoc,← abs_mul,mul_comm (Jac g x),b,abs_one,mul_one]
abbrev InverseWeightCancellation := @p137_l92 -- 137:87-129 The inverse recovers the original domain, and pulling back the weighted function a second time cancels both absolute determinants pointwise.

theorem p138_l23 (o : IsOpen s) (d : ContDiffOn ℝ 1 g s) (z : ∀ x ∈ s, Jac g x ≠ 0) :
    IsOpen (g '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨A,k⟩ := derivativeEquiv (z x hx)
  have h : HasStrictFDerivAt g A.toContinuousLinearMap x := by
    rw [k]; exact (d.contDiffAt (o.mem_nhds hx)).hasStrictFDerivAt one_ne_zero
  rw [← h.map_nhds_eq_of_equiv]
  exact image_mem_map (o.mem_nhds hx)
abbrev OpenNonsingularImage := @p138_l23 -- 138:22-23 A nonvanishing Jacobian on the open set makes its image open even without global injectivity.

theorem p138_l37 (o : IsOpen s) (j : Jordan s) (r : OnRegion s f)
    {A : ℕ → Set (X ι)} (m : Monotone A) (h : ∀ n, IsCompact (A n) ∧ Jordan (A n))
    (v : s = ⋃ n, A n) :
    (∀ n, OnRegion (A n) f) ∧ Tendsto (fun n => RegionInt (A n) f) atTop (𝓝 (RegionInt s f)) := by
  have k (n) : A n ⊆ s := v.symm ▸ subset_iUnion A n
  obtain ⟨b,c⟩ := (regionChar j).mp r
  have q (n) : OnRegion (A n) f := (regionChar (h n).2).mpr
    ⟨b.mono (k n),c.mono fun _ u hx => (u (k n hx)).mono (k n)⟩
  obtain ⟨a,d,l,t⟩ := r
  have p : IntegrableOn f s := ((integrable t).mono_set l).congr_fun
    (fun _ hx => indicator_of_mem hx _) o.measurableSet
  have R : OnRegion s f := ⟨a,d,l,t⟩
  refine ⟨q,?_⟩
  rw [regionBridge j R]
  simp_rw [fun n => regionBridge (h n).2 (q n)]
  have u := tendsto_setIntegral_of_monotone (fun n => (h n).1.measurableSet) m
    (show IntegrableOn f (⋃ n, A n) by rwa [← v])
  rwa [← v] at u
abbrev ExhaustionLimit := @p138_l37 -- 138:36-37 Proper Riemann integrability on the full Jordan domain lets one pass to the limit through a nested compact Jordan exhaustion.

theorem p138_l36_improper (o : IsOpen s) (y : Jordan (g '' s))
    (d : ContDiffOn ℝ 1 g s) (i : InjOn g s) (z : ∀ x ∈ s, Jac g x ≠ 0)
    (r : OnRegion (g '' s) f) {A : ℕ → Set (X ι)}
    (m : Monotone A) (h : ∀ n, IsCompact (A n) ∧ Jordan (A n)) (v : s = ⋃ n, A n) :
    let F := fun x => f (g x)*|Jac g x|
    (∀ n, OnRegion (A n) F) ∧
      Tendsto (fun n => RegionInt (A n) F) atTop (𝓝 (RegionInt (g '' s) f)) := by
  intro F
  let B := fun n => g '' A n
  have sub (n) : A n ⊆ s := by rw [v]; exact subset_iUnion A n
  have b (n) : IsCompact (B n) ∧ Jordan (B n) :=
    ⟨(h n).1.image_of_continuousOn (d.continuousOn.mono (sub n)),
      (proposition_10_5_9 o (sub n) (h n).1 (h n).2 d (fun x hx => z x (sub n hx))).2⟩
  have e : g '' s = ⋃ n, B n := by rw [v,image_iUnion]
  obtain ⟨q,t⟩ := p138_l37 (p138_l23 o d z) y r (show Monotone B from
    fun _ _ l => image_mono (m l)) b e
  have value (n) : OnRegion (A n) F ∧ RegionInt (A n) F = RegionInt (B n) f :=
    (theorem_10_7_2 o (sub n) (h n).1 (h n).2 d i (fun x hx => z x (sub n hx)) (q n)).2
  exact ⟨fun n => (value n).1,t.congr' (Eventually.of_forall fun n => (value n).2.symm)⟩
abbrev ImproperSubstitution := @p138_l36_improper -- 138:36-37 Without a global bound, the proper integrals on every compact Jordan exhaustion still converge to the target integral, by applying compact substitution before passing to the limit on the image.

end Lebl.BasicAnalysis2.Chapter10
