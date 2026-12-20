import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hulls
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Metric Filter
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U K : Set E}

def segmentsInside (U K : Set E) :=
  {z | ∃ x ∈ K, ∃ y ∈ K, segment ℝ x y ⊆ U ∧ z ∈ segment ℝ x y}

def affineTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (E → EReal) :=
  {g | ∃ (L : E →L[ℝ] ℝ) (c : ℝ), g = fun x => ↑(L x + c)}

private lemma affine_bounds {L : E →L[ℝ] ℝ} {b : ℝ} (h : ∀ x ∈ K, L x ≤ b) :
    ∀ x ∈ closure (definition_2_5_1 U (affineTests E) K), L x ≤ b := by
  change closure (definition_2_5_1 U (affineTests E) K) ⊆ {z | L z ≤ b}
  refine closure_minimal ?_ (isClosed_le L.continuous continuous_const)
  intro x hx
  have m : (fun z => (L z : EReal)) ∈ affineTests E := ⟨L,0,by simp⟩
  exact EReal.coe_le_coe_iff.mp (hull_bound hx m (fun y hy => EReal.coe_le_coe (h y hy)))

private lemma affine_of_convex (o : IsOpen U) (c : Convex ℝ U) : p090_l22 U (affineTests E) := by
  refine ⟨o,fun K k => ?_⟩
  obtain ⟨R,b⟩ := k.1.exists_bound_of_continuousOn continuous_id.continuousOn
  constructor
  · refine (isCompact_closedBall (0:E) R).of_isClosed_subset isClosed_closure ?_
    intro x hx
    by_contra hn
    obtain ⟨L,t,u,v⟩ := geometric_hahn_banach_closed_point (convex_closedBall _ _)
      isClosed_closedBall hn
    exact v.not_ge (affine_bounds (L := L) (fun z hz => (u z (by
      rw [mem_closedBall,dist_zero_right]; exact b z (subset_closure hz))).le) x hx)
  · intro x hx
    by_contra hn
    obtain ⟨L,m⟩ := geometric_hahn_banach_open_point c o hn
    by_cases ne : (closure K).Nonempty
    · obtain ⟨w,hw,a⟩ := k.1.exists_isMaxOn ne L.continuous.continuousOn
      exact (m w (k.2 hw)).not_ge (affine_bounds (L := L)
        (fun y hy => a (subset_closure hy)) x hx)
    · exact (lt_irrefl (L x)) ((affine_bounds (L := L) (b := L x - 1)
        (fun y hy => (ne ⟨y,subset_closure hy⟩).elim) x hx).trans_lt (by linarith))

private lemma segments_of_affine (h : p090_l22 U (affineTests E)) (k : p090_l48 K U) :
    p090_l48 (segmentsInside U K) U := by
  apply (h.2 _ k).mono
  rintro z ⟨x,hx,y,hy,s,t⟩
  refine ⟨s t,?_⟩
  rintro _ ⟨L,c,rfl⟩
  let r := max (L x + c) (L y + c)
  have le : (r : EReal) ≤ sSup ((fun w => (↑(L w + c) : EReal)) '' K) := by
    rcases le_total (L x + c) (L y + c) with b|b
    · exact le_sSup ⟨y,hy,by simp [r,max_eq_right b]⟩
    · exact le_sSup ⟨x,hx,by simp [r,max_eq_left b]⟩
  refine le_trans (EReal.coe_le_coe ?_) le
  obtain ⟨a,b,ha,hb,e,rfl⟩ := t
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have p : a * (L x + c) + b * (L y + c) ≤ a*r + b*r :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  nlinarith [congrArg (fun t => t*c) e,congrArg (fun t => t*r) e]

-- For a fixed observer, visibility is open by compactness of [0,1].
-- The segment condition prevents loss of visibility at a limit in U.
private lemma convex_of_segments (d : Chapter00.p006_l08 U)
    (h : ∀ K, p090_l48 K U → p090_l48 (segmentsInside U K) U) : Convex ℝ U := by
  rw [convex_iff_segment_subset]
  intro x hx
  let V := {y | segment ℝ x y ⊆ U}
  let F (q : E × ℝ) := (1 - q.2) • x + q.2 • q.1
  have c : Continuous F := by unfold F; fun_prop
  have o : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have e : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (0:ℝ) 1, F (z,t) ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      apply c.continuousAt.eventually
      apply d.1.mem_nhds
      apply hy
      rw [segment_eq_image]
      exact ⟨t,ht,rfl⟩
    filter_upwards [e] with z hz
    change segment ℝ x z ⊆ U
    rw [segment_eq_image]
    exact image_subset_iff.mpr fun t ht => hz t ht
  have sub : U ⊆ V := by
    have vx : x ∈ V := by simpa [V] using hx
    apply d.2.isPreconnected.subset_of_closure_inter_subset o ⟨x,hx,vx⟩
    rintro y ⟨yc,yu⟩
    obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (d.1.mem_nhds yu)
    let K := insert x (closedBall y r)
    have k : IsCompact K := (isCompact_closedBall _ _).insert _
    have b := h K (by rw [p090_l48,k.isClosed.closure_eq]; exact ⟨k,insert_subset hx s⟩)
    change segment ℝ x y ⊆ U
    rw [segment_eq_image]
    rintro _ ⟨t,ht,rfl⟩
    apply b.2
    haveI := mem_closure_iff_nhdsWithin_neBot.mp yc
    have cont : Continuous (fun z => F (z,t)) := c.comp (continuous_id.prodMk continuous_const)
    have lim : Tendsto (fun z => F (z,t)) (𝓝[V] y) (𝓝 (F (y,t))) :=
      cont.continuousAt.continuousWithinAt
    apply mem_closure_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds y hr)] with z hz zk
    exact ⟨x,mem_insert _ _,z,mem_insert_of_mem _ zk,hz,by rw [segment_eq_image]; exact ⟨t,ht,rfl⟩⟩
  exact fun _ hy => sub hy

theorem exercise_2_5_1_a (d : Chapter00.p006_l08 U) :
    Convex ℝ U ↔ p090_l22 U (affineTests E) :=
  ⟨affine_of_convex d.1,fun h => convex_of_segments d fun _ k => segments_of_affine h k⟩
abbrev AffineHullCriterion := @exercise_2_5_1_a

theorem exercise_2_5_5 (d : Chapter00.p006_l08 U) :
    Convex ℝ U ↔ ∀ K, p090_l48 K U → p090_l48 (segmentsInside U K) U :=
  ⟨fun c _ k => segments_of_affine (affine_of_convex d.1 c) k,convex_of_segments d⟩
abbrev SegmentContinuityPrinciple := @exercise_2_5_5

theorem p082_l25 {I : Set ℝ} {f : ℝ → ℝ} (c : Convex ℝ I) (o : IsOpen I)
    (d : ContDiffOn ℝ 2 f I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, 0 ≤ deriv (deriv f) x := by
  have a := d.differentiableOn (by norm_num)
  have b := (d.deriv_of_isOpen o (m := 1) (by norm_num)).differentiableOn (by simp)
  refine ⟨fun h x hx => ?_,convexOn_of_deriv2_nonneg' c a b⟩
  rw [← derivWithin_of_mem_nhds (o.mem_nhds hx)]
  exact (h.monotoneOn_deriv (fun _ hy => a.differentiableAt (o.mem_nhds hy))).derivWithin_nonneg
abbrev ConvexSecondDerivative := @p082_l25

theorem p084_l12 {f : E → ℝ} (c : Convex ℝ U) :
    ConvexOn ℝ U f ↔ ∀ L : ℝ →ᵃ[ℝ] E, ConvexOn ℝ (L ⁻¹' U) (f ∘ L) := by
  refine ⟨fun h L => h.comp_affineMap L,fun h => ⟨c,?_⟩⟩
  intro x hx y hy a b ha hb hab
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have u : (0 : ℝ) ∈ L ⁻¹' U := by simpa [L] using hx
  have v : (1 : ℝ) ∈ L ⁻¹' U := by simpa [L] using hy
  have t := (h L).2 u v ha hb hab
  rw [Function.comp_apply,Convex.combo_affine_apply hab] at t
  simpa [L] using t
abbrev RealLineConvexity := @p084_l12

private lemma chord_bound {f : E → ℝ} {x y z : E}
    (c : ConvexOn ℝ (Icc (0:ℝ) 1) (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)))
    (hz : z ∈ segment ℝ x y) : f z ≤ max (f x) (f y) := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have h := c.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [Function.comp_apply,smul_eq_mul,mul_zero,mul_one,zero_add,
    AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] at h
  refine h.trans ?_
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left (f x) (f y)) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (le_max_right (f x) (f y)) ht.1)).trans_eq (by ring)

theorem p090_l30 (a b : ℝ) :
    definition_2_5_1 univ {g | ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ t, 0 ≤ deriv (deriv f) t) ∧ g = fun t => ↑(f t)} {a,b} =
        Icc (min a b) (max a b) := by
  ext z
  constructor
  · intro hz
    have bound (f : ℝ → ℝ) (d : ContDiff ℝ ∞ f) (p : ∀ t, 0 ≤ deriv (deriv f) t) :
        f z ≤ max (f a) (f b) := by
      apply EReal.coe_le_coe_iff.mp
      apply hull_bound hz (f := fun t => ↑(f t)) ⟨f,d,p,rfl⟩
      simp [EReal.coe_le_coe_iff]
    have up := bound id contDiff_id (by simp)
    have lo := bound (-id) contDiff_id.neg (by simp)
    exact ⟨by simpa [max_neg_neg] using lo,up⟩
  · intro hz
    rw [← segment_eq_Icc'] at hz
    refine ⟨trivial,?_⟩
    rintro _ ⟨f,d,p,rfl⟩
    have c := (p082_l25 convex_univ isOpen_univ
      ((d.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffOn)).mpr (fun x _ => p x)
    have t := chord_bound ((c.comp_affineMap (AffineMap.lineMap a b)).subset
      (fun _ _ => trivial) (convex_Icc (0:ℝ) 1)) hz
    refine le_trans (EReal.coe_le_coe t) ?_
    rcases le_total (f a) (f b) with h|h
    · rw [max_eq_right h]; exact le_sSup (mem_image_of_mem _ (by simp : b ∈ ({a,b} : Set ℝ)))
    · rw [max_eq_left h]; exact le_sSup (mem_image_of_mem _ (by simp : a ∈ ({a,b} : Set ℝ)))
abbrev TwoPointSmoothHull := p090_l30

def chordTests (U : Set E) : Set (E → EReal) :=
  {g | ∃ f : E → ℝ, g = (fun x => ↑(f x)) ∧ ∀ x y, segment ℝ x y ⊆ U →
    ConvexOn ℝ (Icc (0:ℝ) 1) (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E))}

def smoothTests (U : Set E) : Set (E → EReal) :=
  {g | ∃ f : E → ℝ, g = (fun x => ↑(f x)) ∧ ContDiffOn ℝ ∞ f U ∧
    ∀ p ∈ U, ∀ v, 0 ≤ p058_l58 f p v v}

private lemma affine_smooth : affineTests E ⊆ smoothTests U := by
  rintro _ ⟨L,c,rfl⟩
  refine ⟨fun x => L x + c,rfl,(L.contDiff.add contDiff_const).contDiffOn,fun p _ v => ?_⟩
  have eq : fderiv ℝ (fun x => L x + c) = fun _ => L := by
    funext x; rw [fderiv_add_const,ContinuousLinearMap.fderiv]
  simp [p058_l58,eq]

private lemma smooth_chords (o : IsOpen U) : smoothTests U ⊆ chordTests U := by
  rintro _ ⟨f,rfl,d,p⟩
  refine ⟨f,rfl,fun x y s => ?_⟩
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let v := y - x
  have dl (t : ℝ) : HasDerivAt L v t := by
    simpa [L,v,AffineMap.coe_lineMap] using ((hasDerivAt_id' t).smul_const (y-x)).add_const x
  have m : MapsTo L (Icc (0:ℝ) 1) U := fun t ht => s (lineMap_mem_segment ℝ x y ht)
  have d₁ (t) (ht : L t ∈ U) : HasDerivAt (f ∘ L) (fderiv ℝ f (L t) v) t :=
    ((d.contDiffAt (o.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dl t)
  have d₂ (t) (ht : L t ∈ U) :
      HasDerivAt (deriv (f ∘ L)) (p058_l58 f (L t) v v) t := by
    have a : ContDiffAt ℝ 1 (fderiv ℝ f) (L t) :=
      (d.contDiffAt (o.mem_nhds ht)).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have b := a.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (dl t)
    have k : HasDerivAt (fun u => fderiv ℝ f (L u) v) (p058_l58 f (L t) v v) t := by
      simpa [Function.comp_def,p058_l58] using b.clm_apply (hasDerivAt_const t v)
    apply k.congr_of_eventuallyEq
    filter_upwards [(dl t).continuousAt.preimage_mem_nhds (o.mem_nhds ht)] with u hu
    exact (d₁ u hu).deriv
  exact convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    (fun t ht => (d₁ t (m ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (d₂ t (m ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (p (L t) (m ht) v).trans_eq (d₂ t (m ht)).deriv.symm)

private lemma test_sandwich (d : Chapter00.p006_l08 U) {A : Set (E → EReal)}
    (a : affineTests E ⊆ A) (b : A ⊆ chordTests U) :
    Convex ℝ U ↔ p090_l22 U A := by
  refine ⟨fun c => ⟨d.1,fun _ k => ((affine_of_convex d.1 c).2 _ k).mono (p090_l26 a)⟩,
    fun h => convex_of_segments d fun K k => (h.2 K k).mono ?_⟩
  rintro z ⟨x,hx,y,hy,s,t⟩
  refine ⟨s t,fun g hg => ?_⟩
  obtain ⟨f,rfl,c⟩ := b hg
  refine le_trans (EReal.coe_le_coe (chord_bound (c x y s) t)) ?_
  rcases le_total (f x) (f y) with l|l
  · rw [max_eq_right l]; exact le_sSup (mem_image_of_mem _ hy)
  · rw [max_eq_left l]; exact le_sSup (mem_image_of_mem _ hx)

theorem p090_l33 (d : Chapter00.p006_l08 U) : Convex ℝ U ↔ p090_l22 U (chordTests U) :=
  test_sandwich d (affine_smooth.trans (smooth_chords d.1)) Subset.rfl
abbrev ChordHullCriterion := @p090_l33

theorem exercise_2_5_1_b (d : Chapter00.p006_l08 U) :
    Convex ℝ U ↔ p090_l22 U (smoothTests U) :=
  test_sandwich d affine_smooth (smooth_chords d.1)
abbrev SmoothHessianHullCriterion := @exercise_2_5_1_b

open MvPolynomial in
theorem exercise_2_5_2 {n : ℕ} {D : Set (Fin n → ℝ)} (o : IsOpen D) :
    p090_l22 D {g | ∃ p : MvPolynomial (Fin n) ℝ, g = fun x => ((eval x p : ℝ) : EReal)} := by
  refine ⟨o,fun K k => ?_⟩
  have ck : p090_l48 (closure K) D := by simpa only [p090_l48,closure_closure] using k
  apply ck.mono
  intro x hx
  by_contra hn
  let p : MvPolynomial (Fin n) ℝ := -∑ i, (X i - C (x i))^2
  let g (y : Fin n → ℝ) := -∑ i, (y i - x i)^2
  have m : (fun y => (g y : EReal)) ∈
      {f | ∃ p : MvPolynomial (Fin n) ℝ, f = fun y => ((eval y p : ℝ) : EReal)} :=
    ⟨p,by funext y; simp [p,g]⟩
  have lt (y) (hy : y ∈ closure K) : g y < 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show y ≠ x by rintro rfl; contradiction)
    exact neg_neg_of_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩)
  have q : ∃ b : ℝ, b < 0 ∧ ∀ y ∈ K, g y ≤ b := by
    by_cases ne : (closure K).Nonempty
    · obtain ⟨y,hy,b⟩ := k.1.exists_isMaxOn ne (show ContinuousOn g _ by unfold g; fun_prop)
      exact ⟨_,lt y hy,fun z hz => b (subset_closure hz)⟩
    · exact ⟨-1,by norm_num,fun y hy => (ne ⟨y,subset_closure hy⟩).elim⟩
  obtain ⟨b,hb,w⟩ := q
  have bound := EReal.coe_le_coe_iff.mp (hull_bound hx m (fun y hy => EReal.coe_le_coe (w y hy)))
  exact hb.not_ge (by simpa [g] using bound)
abbrev RealPolynomialHull := @exercise_2_5_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
