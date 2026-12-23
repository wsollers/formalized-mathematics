import Kinsey.TopologyOfSurfaces.Chapter11.Degree
import Kinsey.TopologyOfSurfaces.Chapter11.Smooth
import Mathlib.Topology.TietzeExtension

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 NormedSpace Real Metric
open scoped RealInnerProductSpace
noncomputable section

variable {n : ℕ}

def changeSigns (s : Finset (Fin (n+1))) (x : Sphere n) : Point (n+1) :=
  WithLp.toLp 2 (fun i => if i ∈ s then -x.val i else x.val i)

lemma signs_unit (s : Finset (Fin (n+1))) (x : Sphere n) : ‖changeSigns s x‖ = 1 := by
  rw [← Chapter10.unit x,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [changeSigns,h]

def reflect (s : Finset (Fin (n+1))) : C(Sphere n, Sphere n) :=
  ⟨fun x => ⟨changeSigns s x, by simp [mem_sphere,signs_unit]⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i; by_cases h : i ∈ s <;> simp [h] <;> fun_prop⟩

def antipodal (n : ℕ) : C(Sphere n, Sphere n) :=
  ⟨fun x => ⟨-x.val, by simp [mem_sphere,Chapter10.unit]⟩,continuous_subtype_val.neg.subtype_mk _⟩

theorem p232_l17 (i : Fin (n+1)) (x : Sphere n) (j : Fin (n+1)) :
    (reflect {i} x).val j = if j = i then -x.val j else x.val j := by
  simp [reflect,changeSigns]
abbrev CoordinateReflection := @p232_l17

theorem exercise_11_9_product (e : Coordinate n) (s : Finset (Fin (n+1))) :
    Degree e (reflect s) = ∏ i ∈ s, Degree e (reflect {i}) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,show reflect (∅ : Finset (Fin (n+1))) = ContinuousMap.id _ by
      apply ContinuousMap.ext; intro x; apply Subtype.ext; ext i; simp [reflect,changeSigns],
      exercise_11_6]
  | @insert i s hi ih =>
    have he : reflect (insert i s) = (reflect {i}).comp (reflect s) := by
      apply ContinuousMap.ext; intro x; apply Subtype.ext; ext j
      by_cases h : j = i
      · subst j; simp [reflect,changeSigns,hi]
      · simp [reflect,changeSigns,h]
    rw [he,exercise_11_5,ih,Finset.prod_insert hi]
abbrev CoordinateDegreeProduct := @exercise_11_9_product

theorem exercise_11_9_reduction (e : Coordinate n)
    (hr : ∀ i : Fin (n+1), Degree e (reflect {i}) = -1) :
    Degree e (antipodal n) = (-1)^(n+1) := by
  have he : antipodal n = reflect Finset.univ := by
    apply ContinuousMap.ext; intro x; apply Subtype.ext; ext i
    simp [antipodal,reflect,changeSigns]
  rw [he,exercise_11_9_product]
  simp [hr]
abbrev AntipodalFromReflections := @exercise_11_9_reduction

abbrev Pairs (k : ℕ) := EuclideanSpace ℝ (Fin k ⊕ Fin k)

def rotate {k : ℕ} (x : Pairs k) : Pairs k :=
  WithLp.toLp 2 (Sum.elim (fun i => -x (.inr i)) (fun i => x (.inl i)))

theorem theorem_11_15_odd (k : ℕ) :
    Continuous (rotate (k := k)) ∧ ∀ x : Pairs k, ‖x‖ = 1 →
      ⟪x,rotate x⟫ = 0 ∧ rotate x ≠ 0 := by
  constructor
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; rintro (i|i) <;> simp <;> fun_prop
  · intro x hx
    constructor
    · simp [PiLp.inner_apply,Fintype.sum_sum_type,rotate,RCLike.inner_apply,
        Finset.sum_neg_distrib,mul_comm]
    · intro h
      have e : x = 0 := by
        ext i
        cases i with
        | inl j => simpa [rotate] using congrArg (fun y : Pairs k => y (.inr j)) h
        | inr j => simpa [rotate] using congrArg (fun y : Pairs k => y (.inl j)) h
      simp [e] at hx
abbrev PairedCoordinateField := theorem_11_15_odd

theorem figure_11_21 {x v : Point n} (hx : ‖x‖ = 1) (hv : v ≠ 0) (ht : ⟪x,v⟫ = 0) :
    ‖normalize v‖ = 1 ∧ ⟪x,normalize v⟫ = 0 ∧ ∀ a : ℝ, normalize v ≠ a • x := by
  have h : ⟪x,NormedSpace.normalize v⟫ = 0 := by
    simp [NormedSpace.normalize, real_inner_smul_right, ht]
  refine ⟨norm_normalize hv,h,fun a he => ?_⟩
  rw [he,real_inner_smul_self_right,hx] at h
  have ha : a = 0 := by simpa using h
  simp [ha,hv] at he
abbrev NormalizedTangentNotRadial := @figure_11_21

theorem p241_l24 {x y : Point n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x,y⟫ = 0)
    (t : ℝ) : ‖cos t • x + sin t • y‖ = 1 := by
  have he : ‖cos t • x + sin t • y‖^2 = 1 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,norm_smul,norm_smul,
      hx,hy,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
    simpa using cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (cos t • x + sin t • y)]
abbrev OrthogonalGreatCircle := @p241_l24

theorem p242_l05 (v : C(Sphere n, Point (n+1))) (hv : ∀ x, v x ≠ 0)
    (ht : ∀ x, ⟪x.val,v x⟫ = 0) : (ContinuousMap.id _).Homotopic (antipodal n) := by
  let w := Direction v hv
  let f (p : unitInterval × Sphere n) :=
    cos (π*p.1.val) • p.2.val + sin (π*p.1.val) • (w p.2).val
  have hf : ∀ p, f p ∈ sphere 0 1 := by
    intro p
    rw [mem_sphere,dist_zero_right]
    exact p241_l24 (Chapter10.unit _) (Chapter10.unit _)
      (figure_11_21 (Chapter10.unit _) (hv p.2) (ht p.2)).2.1 _
  refine ⟨⟨⟨fun p => ⟨f p,hf p⟩,(show Continuous f by unfold f; fun_prop).subtype_mk _⟩,
    fun x => Subtype.ext ?_,fun x => Subtype.ext ?_⟩⟩ <;> simp [f,antipodal]
abbrev TangentFieldHomotopy := @p242_l05

theorem p242_l09 (e : Coordinate n) (hn : Even n)
    (ha : Degree e (antipodal n) = (-1)^(n+1))
    (v : C(Sphere n, Point (n+1))) (ht : ∀ x, ⟪x.val,v x⟫ = 0) :
    ∃ x, v x = 0 := by
  by_contra! hv
  have he := exercise_11_4 e (p242_l05 v hv ht)
  rw [exercise_11_6,ha,pow_succ,hn.neg_one_pow] at he
  norm_num at he
abbrev EvenSphereDegreeContradiction := @p242_l09

private lemma extendValues (v : C(Skin 2, Point 2)) :
    ∃ w : C(Solid 2, Point 2), ∀ x, w (includeSkin x) = v x := by
  have h (i : Fin 2) : ∃ g : C(Point 2,ℝ), ∀ x : Skin 2, g x.val = v x i := by
    obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere
      (⟨fun x => v x i,by fun_prop⟩ : C(Skin 2,ℝ))
    exact ⟨g,fun x => DFunLike.congr_fun hg x⟩
  choose g hg using h
  refine ⟨⟨fun x => WithLp.toLp 2 (fun i => g i x.val),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (g i).continuous.comp
      continuous_subtype_val)⟩,?_⟩
  intro x; ext i; exact hg i x

theorem exercise_11_20 (v : C(Skin 2, Point 2)) (hv : ∀ p, v p ≠ 0) :
    ∃ w : C(Solid 2, Point 2), (∀ x, w (includeSkin x) = v x) ∧
      ∀ x, w x = 0 ↔ x.val = 0 := by
  obtain ⟨u,hu⟩ := extendValues v
  let w (x : Solid 2) := ‖x.val‖ • u (clip (normalize x.val))
  have hw : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x.val = 0
    · obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn u.continuous.continuousOn
      rw [ContinuousAt,show w x = 0 by simp [w,h],tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun y : Solid 2 => ‖y.val‖ * B) (fun _ => norm_nonneg _)
        (fun y => ?_) ?_
      · change ‖‖y.val‖ • u (clip (NormedSpace.normalize y.val))‖ ≤ ‖y.val‖ * B
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hB _ trivial) (norm_nonneg _)
      · have continuousBound : Continuous (fun y : Solid 2 => ‖y.val‖ * B) :=
          continuous_subtype_val.norm.mul_const B
        simpa only [h, norm_zero, zero_mul] using continuousBound.tendsto x
    · have hn : ContinuousAt (fun y : Solid 2 => normalize y.val) x :=
        (continuous_subtype_val.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul
          continuous_subtype_val.continuousAt
      exact continuous_subtype_val.norm.continuousAt.smul
        (u.continuous.continuousAt.comp (clip_cont.continuousAt.comp hn))
  refine ⟨⟨w,hw⟩,fun x => ?_,fun x => ?_⟩
  · change ‖x.val‖ • u (clip (normalize x.val)) = v x
    rw [normalize_eq_self_of_norm_eq_one (Chapter10.unit x), Chapter10.unit x, one_smul]
    exact (congrArg u (clip_fixed (includeSkin x))).trans (hu x)
  · change w x = 0 ↔ _
    by_cases h : x.val = 0
    · simp [w,h]
    let s : Skin 2 := ⟨normalize x.val,by simp [mem_sphere,h]⟩
    have e : clip (normalize x.val) = includeSkin s := clip_fixed (includeSkin s)
    simp [w,e,hu,smul_eq_zero,h,hv]
abbrev FillPreservingRimValues := exercise_11_20

theorem lemma_11_16 (v : C(Skin 2, Point 2)) (hv : ∀ p, v p ≠ 0) :
    ∃ w : C(Solid 2, Point 2), (∀ x, w (includeSkin x) = v x) ∧ IsolatedZeros w := by
  obtain ⟨w,h,e⟩ := exercise_11_20 v hv
  refine ⟨w,h,?_⟩
  have hf : {x | Critical w x}.Subsingleton := by
    intro x hx y hy
    exact Subtype.ext (((e x).mp hx).trans ((e y).mp hy).symm)
  exact hf.finite.isDiscrete
abbrev ExtendCircleField := lemma_11_16

end
end Kinsey.TopologyOfSurfaces.Chapter11
