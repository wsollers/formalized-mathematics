import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Identity
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Complex Function Filter Set Metric
open scoped ComplexConjugate Topology ContDiff
variable {n m q : ℕ} {U : Set (Space n)} {V : Set (Space m)} {x : Space n}
  {f : Space n → ℂ} {F : Space n → Space m} {G : Space m → Space q}

theorem p015_l30 (ho : IsOpen U) : definition_1_1_2 U f ↔
    ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, ∀ i, p015_l06 i f x = 0 := by
  constructor
  · intro hf
    refine ⟨(proposition_1_1_3 ho hf).1.of_le (by simp), fun x hx i => ?_⟩
    have h := hf.2 x hx i
    exact (Chapter00.p008_l40 _ _).mpr (by
      simp [h.hasDerivAt.complexToReal_fderiv.fderiv, mul_comm])
  · rintro ⟨hd, h⟩
    refine ⟨local_of_continuous ho hd.continuousOn, fun z hz i => ?_⟩
    let L := fun t : ℂ => update z i t
    have hl : ContDiff ℝ 1 L := by
      apply contDiff_pi.mpr
      intro j; by_cases e : j = i <;> simp [L, e, update_of_ne] <;> fun_prop
    have hV := ho.preimage hl.continuous
    have he := (Chapter00.p008_l03 hV (hd.comp hl.contDiffOn (mapsTo_preimage _ _))).mpr
      (fun w hw => by simpa [p015_l06, slice, L, comp_def] using! h (L w) hw i)
    exact he.differentiableAt (hV.mem_nhds (by simpa [L]))
abbrev SeveralCauchyRiemann := @p015_l30

def p028_l08 (U : Set (Space n)) (f : Space n → ℂ) :=
  definition_1_1_2 U (fun z => conj (f z))
abbrev Antiholomorphic := @p028_l08

theorem remark_1_3_3 (h : DifferentiableAt ℝ f x) (i : Fin n) :
    p015_l05 i (fun z => conj (f z)) x = conj (p015_l06 i f x) ∧
    p015_l06 i (fun z => conj (f z)) x = conj (p015_l05 i f x) := by
  have hs : DifferentiableAt ℝ (slice f x i) (x i) :=
    (show DifferentiableAt ℝ f (update x i (x i)) by simpa).comp _
      ((update_diff x i _).restrictScalars ℝ)
  have he : slice (fun z => conj (f z)) x i = (conjCLE : ℂ → ℂ) ∘ slice f x i := rfl
  unfold p015_l05 p015_l06 Chapter00.Dz Chapter00.Dbar Chapter00.p007_l49 Chapter00.p007_l61
  rw [he, fderiv_comp _ conjCLE.differentiableAt hs, conjCLE.fderiv]
  norm_num [sub_eq_add_neg,map_ofNat]
abbrev ConjugationExchangesOperators := @remark_1_3_3

theorem p028_l11 (ho : IsOpen U) (hf : definition_1_1_2 U f) (hx : x ∈ U) (i : Fin n) :
    p015_l05 i (fun z => conj (f z)) x = 0 ∧
    p015_l06 i (fun z => conj (f z)) x = conj (p015_l05 i f x) := by
  obtain ⟨e, e'⟩ := remark_1_3_3 ((total ho hf hx).differentiableAt.restrictScalars ℝ) i
  exact ⟨by rw [e, ((p015_l30 ho).mp hf).2 x hx i, map_zero], e'⟩
abbrev ConjugatePartials := @p028_l11

theorem p029_l03 (i : Fin n) (f : Space n → ℂ) (x : Space n) :
    fderiv ℝ (slice f x i) (x i) 1 = p015_l05 i f x + p015_l06 i f x ∧
    fderiv ℝ (slice f x i) (x i) I = I * (p015_l05 i f x - p015_l06 i f x) := by
  unfold p015_l05 p015_l06 Chapter00.Dz Chapter00.Dbar Chapter00.p007_l49 Chapter00.p007_l61
  constructor
  · ring
  · linear_combination (fderiv ℝ (slice f x i) (x i) I) * I_sq
abbrev RecoverRealPartials := @p029_l03

private lemma split_real (h : DifferentiableAt ℝ f x) (v : Space n) :
    fderiv ℝ f x v = ∑ i, (p015_l05 i f x * v i + p015_l06 i f x * conj (v i)) := by
  have part (i : Fin n) : fderiv ℝ (slice f x i) (x i) (v i) =
      fderiv ℝ f x (Pi.single i (v i)) := by
    let L : ℂ →L[ℝ] Space n :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single i 1 : Space n)).restrictScalars ℝ
    have e : (fun t => update x i t) = fun t => L t + update x i 0 := by
      funext t j
      by_cases hj : j = i <;> simp [L, hj, Pi.single_apply, update_of_ne]
    have he : L (v i) = Pi.single i (v i) := by
      funext j; by_cases hj : j = i <;> simp [L, hj, Pi.single_apply]
    have hd : HasFDerivAt (fun t => update x i t) L (x i) := by
      rw [e]; exact L.hasFDerivAt.add_const _
    have h' : DifferentiableAt ℝ f (update x i (x i)) := by simpa
    change fderiv ℝ (f ∘ fun t => update x i t) (x i) (v i) = _
    rw [fderiv_comp _ h' hd.differentiableAt, hd.fderiv, ContinuousLinearMap.comp_apply,
      update_eq_self, he]
  have hv : (∑ i, Pi.single i (v i) : Space n) = v := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← part]
  let D := fderiv ℝ (slice f x i) (x i)
  have e : D (v i) = (v i).re • D 1 + (v i).im • D I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp [Complex.real_smul, re_add_im]
  change D (v i) = _
  rw [e, Complex.real_smul, Complex.real_smul, Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  unfold D
  rw [(p029_l03 i f x).1, (p029_l03 i f x).2]
  field_simp
  <;> ring

theorem proposition_1_3_1 {g : Space m → ℂ}
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ g (F x)) (i : Fin n) :
    p015_l05 i (g ∘ F) x = ∑ j, (p015_l05 j g (F x) * p015_l05 i (fun z => F z j) x +
      p015_l06 j g (F x) * p015_l05 i (fun z => conj (F z j)) x) ∧
    p015_l06 i (g ∘ F) x = ∑ j, (p015_l05 j g (F x) * p015_l06 i (fun z => F z j) x +
      p015_l06 j g (F x) * p015_l06 i (fun z => conj (F z j)) x) := by
  let L := fun t : ℂ => F (update x i t)
  have hl : DifferentiableAt ℝ L (x i) :=
    (show DifferentiableAt ℝ F (update x i (x i)) by rw [update_eq_self]; exact hf).comp _
      ((update_diff x i _).restrictScalars ℝ)
  have hg' : DifferentiableAt ℝ g (L (x i)) := by simpa [L]
  have h (t : ℂ) : fderiv ℝ (slice (g ∘ F) x i) (x i) t =
      ∑ j, (p015_l05 j g (F x) * fderiv ℝ (slice (fun z => F z j) x i) (x i) t +
        p015_l06 j g (F x) * fderiv ℝ (slice (fun z => conj (F z j)) x i) (x i) t) := by
    change fderiv ℝ (g ∘ L) (x i) t = _
    rw [fderiv_comp _ hg' hl, ContinuousLinearMap.comp_apply,
      show L (x i) = F x by simp [L], split_real hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    let P : Space m →L[ℝ] ℂ := ContinuousLinearMap.proj j
    change _ = _ * fderiv ℝ (P ∘ L) (x i) t +
      _ * fderiv ℝ ((conjCLE : ℂ → ℂ) ∘ (P ∘ L)) (x i) t
    rw [fderiv_comp _ conjCLE.differentiableAt (P.differentiableAt.comp _ hl),
      fderiv_comp _ P.differentiableAt hl, P.fderiv, conjCLE.fderiv]
    simp [P]
  constructor
  · unfold p015_l05 Chapter00.Dz Chapter00.p007_l49
    rw [h 1, h I, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      unfold p015_l05 p015_l06 Chapter00.Dz Chapter00.Dbar Chapter00.p007_l49 Chapter00.p007_l61
      ring_nf <;> rw [I_sq] <;> ring
  · unfold p015_l06 Chapter00.Dbar Chapter00.p007_l61
    rw [h 1, h I, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      unfold p015_l05 p015_l06 Chapter00.Dz Chapter00.Dbar Chapter00.p007_l49 Chapter00.p007_l61
      ring_nf <;> rw [I_sq] <;> ring
abbrev WirtingerChainRule := @proposition_1_3_1

def definition_1_3_4 (U : Set (Space n)) (F : Space n → Space m) :=
  ∀ j, definition_1_1_2 U (fun z => F z j)
abbrev HolomorphicMap := @definition_1_3_4

lemma map_iff (ho : IsOpen U) : definition_1_3_4 U F ↔ DifferentiableOn ℂ F U :=
  ⟨fun h => differentiableOn_pi.mpr fun j => joint ho (h j),
    fun h j => of_joint ho (differentiableOn_pi.mp h j)⟩

theorem theorem_1_3_5 (hu : IsOpen U) (hv : IsOpen V) (hf : definition_1_3_4 U F)
    (hg : definition_1_3_4 V G) (hs : MapsTo F U V) : definition_1_3_4 U (G ∘ F) :=
  (map_iff hu).mpr (((map_iff hv).mp hg).comp ((map_iff hu).mp hf) hs)
abbrev HolomorphicComposition := @theorem_1_3_5

theorem p030_l36 {g : Space m → ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (hf : definition_1_3_4 U F) (hg : definition_1_1_2 V g) (hx : x ∈ U) (hy : F x ∈ V)
    (i : Fin n) : p015_l05 i (g ∘ F) x =
      ∑ j, p015_l05 j g (F x) * p015_l05 i (fun z => F z j) x := by
  have h := (((map_iff hu).mp hf).differentiableAt (hu.mem_nhds hx)).restrictScalars ℝ
  rw [(proposition_1_3_1 h ((total hv hg hy).differentiableAt.restrictScalars ℝ) i).1]
  simp [((p015_l30 hv).mp hg).2 _ hy]
abbrev ScalarHolomorphicChain := @p030_l36

theorem exercise_1_3_1 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f)
    (hr : ∀ z ∈ U, conj (f z) = f z) : ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  have hz (x) (hx : x ∈ U) (i) : p015_l05 i f x = 0 := by
    have e : slice (fun z => conj (f z)) x i =ᶠ[𝓝 (x i)] slice f x i := by
      filter_upwards [(hu.1.preimage (update_diff x i).continuous).mem_nhds
        (show x i ∈ (fun t => update x i t) ⁻¹' U by simpa)] with t ht using hr _ ht
    simpa only [p015_l05, Chapter00.Dz, Chapter00.p007_l49, e.fderiv_eq] using
      (p028_l11 hu.1 hf hx i).1
  intro x hx y hy
  apply hu.1.is_const_of_fderiv_eq_zero hu.2.isPreconnected (joint hu.1 hf) _ hx hy
  intro z hz'
  ext v; simp [(total hu.1 hf hz').fderiv, differential, hz z hz']
abbrev RealValuedByWirtinger := @exercise_1_3_1

def p030_l63 (F : Space n → Space m) (x : Space n) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun j i => p015_l05 i (fun z => F z j) x
abbrev Jacobian := @p030_l63

theorem exercise_1_3_4 (hu : IsOpen U) (hv : IsOpen V) (hf : definition_1_3_4 U F)
    (hg : definition_1_3_4 V G) (hs : MapsTo F U V) (hx : x ∈ U) (k : Fin q) (i : Fin n) :
    p030_l63 (G ∘ F) x k i = ∑ j, p030_l63 G (F x) k j * p030_l63 F x j i :=
  p030_l36 hu hv hf (hg k) hx (hs hx) i
abbrev EntrywiseJacobianChain := @exercise_1_3_4

theorem proposition_1_3_6 (hu : IsOpen U) (hv : IsOpen V) (hf : definition_1_3_4 U F)
    (hg : definition_1_3_4 V G) (hs : MapsTo F U V) (hx : x ∈ U) :
    p030_l63 (G ∘ F) x = p030_l63 G (F x) * p030_l63 F x :=
  Matrix.ext fun k i => exercise_1_3_4 hu hv hf hg hs hx k i
abbrev JacobianChain := @proposition_1_3_6

abbrev p031_l10 (F : Space n → Space m) (x : Space n) := fderiv ℝ F x
abbrev RealJacobian := @p031_l10

def p031_l21 (F : Space n → Space n) (x : Space n) := (p030_l63 F x).det
abbrev JacobianDeterminant := @p031_l21

lemma matrix_eq (hu : IsOpen U) (hf : definition_1_3_4 U F) (hx : x ∈ U) :
    p030_l63 F x = LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap := by
  ext j i
  let P : Space m →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hh := (map_iff hu).mp hf |>.differentiableAt (hu.mem_nhds hx)
  have he := (total hu (hf j) hx).unique (P.hasFDerivAt.comp x hh.hasFDerivAt)
  have e := DFunLike.congr_fun he (Pi.single i (1 : ℂ))
  simpa [P, differential, p030_l63, LinearMap.toMatrix'_apply, Pi.single_apply,
    ContinuousLinearMap.sum_apply] using e

theorem proposition_1_3_7 {F : Space n → Space n} (hu : IsOpen U)
    (hf : definition_1_3_4 U F) (hx : x ∈ U) :
    ‖p031_l21 F x‖ ^ 2 = (p031_l10 F x).toLinearMap.det := by
  have h := ((map_iff hu).mp hf).differentiableAt (hu.mem_nhds hx)
  rw [p031_l21, matrix_eq hu hf hx, LinearMap.det_toMatrix', p031_l10,
    h.fderiv_restrictScalars ℝ, sq, Complex.norm_mul_self_eq_normSq]
  exact (Algebra.norm_complex_apply _).symm.trans (LinearMap.det_restrictScalars
    (R := ℝ) (f := (fderiv ℂ F x).toLinearMap)).symm
abbrev RealDeterminantIsModulusSquared := @proposition_1_3_7

theorem p031_l24 {F : Space n → Space n} (hu : IsOpen U)
    (hf : definition_1_3_4 U F) (hx : x ∈ U) :
    0 < (p031_l10 F x).toLinearMap.det ↔ p031_l21 F x ≠ 0 := by
  rw [← proposition_1_3_7 hu hf hx, sq_pos_iff, norm_ne_zero_iff]
abbrev OrientationAtRegularPoints := @p031_l24

theorem exercise_1_3_7_a (hu : Chapter00.p006_l08 U) (hf : definition_1_3_4 U F)
    (hx : x ∈ U) (hm : IsLocalMax (p013_l45 ∘ F) x) : ∀ y ∈ U, F y = F x := by
  let G : Space n → EuclideanSpace ℂ (Fin m) := fun z => WithLp.toLp 2 (F z)
  have hd : DifferentiableOn ℂ G U :=
    (differentiableOn_piLp 2).mpr fun i => joint hu.1 (hf i)
  have hmax : IsLocalMax (norm ∘ G) x := by
    simpa only [comp_def, EuclideanSpace.norm_eq, G, p013_l45] using hm
  have he := Complex.eventually_eq_of_isLocalMax_norm
    ((eventually_mem_set.mpr (hu.1.mem_nhds hx)).mono fun _ hy =>
      hd.differentiableAt (hu.1.mem_nhds hy)) hmax
  intro y hy
  funext j
  exact p025_l23 (g := fun _ => F x j) hu (hf j) (of_joint hu.1 (differentiableOn_const _)) hx
    (he.mono fun z hz => congrArg (fun v : EuclideanSpace ℂ (Fin m) => v j) hz) hy
abbrev EuclideanVectorMaximum := @exercise_1_3_7_a

theorem exercise_1_3_7_b :
    ∃ F : Space 1 → Space 2, definition_1_3_4 univ F ∧ F 0 ≠ F 1 ∧
      p013_l45 (F 0) = 1 ∧ ∀ z, 1 ≤ p013_l45 (F z) := by
  refine ⟨fun z => ![1, z 0], ?_, ?_, by simp [p013_l45, Fin.sum_univ_two], ?_⟩
  · intro i; fin_cases i <;> apply of_joint isOpen_univ <;> simp <;> fun_prop
  · intro e; have := congrFun e 1; simp at this
  · intro z; unfold p013_l45; apply (Real.le_sqrt zero_le_one (by positivity)).mpr; simp [Fin.sum_univ_two]
abbrev NonconstantPositiveVectorMinimum := exercise_1_3_7_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
