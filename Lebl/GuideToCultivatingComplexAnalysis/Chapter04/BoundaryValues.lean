import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.GreenConsequences
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Set Complex Metric MeasureTheory Filter Chapter02 Chapter03
open scoped Real Topology Classical
namespace Collar
variable {U S T : Set ℂ} {f g : ℂ → ℂ} {a b : ℝ} {γ : ℝ → ℂ}

lemma formula {z : ℂ} {L : ℂ →L[ℝ] ℂ} (d : HasFDerivAt f L z) :
    Dbar f z = (L 1 + I * L I)/2 := by
  simp only [Dbar,p032_l18,X,Y,(d.hasLineDerivAt 1).lineDeriv,(d.hasLineDerivAt I).lineDeriv]

lemma product {z : ℂ} (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z) :
    Dbar (fun w => f w * g w) z = Dbar f z * g z + f z * Dbar g z := by
  change Dbar (f * g) z = _
  rw [formula (df.hasFDerivAt.mul dg.hasFDerivAt),formula df.hasFDerivAt,formula dg.hasFDerivAt]
  simp
  ring

lemma difference {z : ℂ} (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z) :
    Dbar (fun w => f w - g w) z = Dbar f z - Dbar g z := by
  change Dbar (f - g) z = _
  rw [formula (df.hasFDerivAt.sub dg.hasFDerivAt),formula df.hasFDerivAt,formula dg.hasFDerivAt]
  simp
  ring

lemma dbContinuous (d : ContDiff ℝ 1 f) : Continuous (Dbar f) :=
  continuousOn_univ.mp (partialContinuous isOpen_univ d.contDiffOn).2

lemma dbIntegrable (bounded : Bornology.IsBounded U) (d : ContDiff ℝ 1 f) :
    IntegrableOn (Dbar f) U :=
  ((dbContinuous d).continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set subset_closure

structure Cut (U : Set ℂ) (r cost : ℝ) (S : Set ℂ) (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 f
  small : ∀ z, ‖f z‖ ≤ 1
  zero : ∀ z ∈ S, ∀ᶠ w in 𝓝 z, f w = 0
  one : ∀ z, (∀ w ∈ S, r ≤ dist z w) → f z = 1
  bound : (∫ z in U, ‖Dbar f z‖) ≤ cost

variable {r C D : ℝ}

lemma combine (bounded : Bornology.IsBounded U) (p : Cut U r C S f) (q : Cut U r D T g) :
    Cut U r (C+D) (S ∪ T) (fun z => f z * g z) := by
  refine ⟨p.smooth.mul q.smooth,fun z => ?_,?_,?_,?_⟩
  · rw [norm_mul]; exact mul_le_one₀ (p.small _) (norm_nonneg _) (q.small _)
  · rintro z (h|h)
    · filter_upwards [p.zero z h] with w hw; rw [hw,zero_mul]
    filter_upwards [q.zero z h] with w hw; rw [hw,mul_zero]
  · intro z h
    rw [p.one z (fun w hw => h w (.inl hw)),q.one z (fun w hw => h w (.inr hw)),one_mul]
  refine le_trans ?_ (add_le_add p.bound q.bound)
  rw [← integral_add (dbIntegrable bounded p.smooth).norm (dbIntegrable bounded q.smooth).norm]
  apply integral_mono (dbIntegrable bounded (p.smooth.mul q.smooth)).norm
    ((dbIntegrable bounded p.smooth).norm.add (dbIntegrable bounded q.smooth).norm)
  intro z
  simp only [Pi.add_apply]
  rw [product (p.smooth.differentiable one_ne_zero z) (q.smooth.differentiable one_ne_zero z)]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (q.small _))
    (mul_le_of_le_one_left (norm_nonneg _) (p.small _))

def bump : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
def model (z : ℂ) : ℂ := 1 - bump z

lemma smoothModel : ContDiff ℝ 1 model := by
  exact contDiff_const.sub (ofRealCLM.contDiff.comp (bump.contDiff (n := 1)))

def rescale (p : ℂ) (r : ℝ) (z : ℂ) := r⁻¹ • (z - p)
def localCut (p : ℂ) (r : ℝ) := model ∘ rescale p r

lemma smoothLocal (p : ℂ) (r : ℝ) : ContDiff ℝ 1 (localCut p r) :=
  smoothModel.comp (show ContDiff ℝ 1 (rescale p r) by unfold rescale; fun_prop)

lemma localDerivative (p z : ℂ) (r : ℝ) :
    Dbar (localCut p r) z = r⁻¹ • Dbar model (rescale p r z) := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const p).const_smul r⁻¹
  have k := (smoothModel.differentiable one_ne_zero (rescale p r z)).hasFDerivAt
  unfold localCut
  rw [formula (k.comp z h),formula k]
  simp [Complex.real_smul]
  ring

lemma scaledNorm (p z : ℂ) (pos : 0 < r) :
    dist (rescale p r z) 0 = dist z p / r := by
  rw [dist_zero_right,rescale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),dist_eq_norm,
    div_eq_inv_mul]

lemma outside (p z : ℂ) (pos : 0 < r) (far : 2*r ≤ dist z p) : localCut p r z = 1 := by
  have h : bump.rOut ≤ dist (rescale p r z) 0 := by
    rw [scaledNorm _ _ pos]; exact (le_div_iff₀ pos).mpr far
  simp [localCut,model,bump.zero_of_le_dist h]

lemma single (p : ℂ) (pos : 0 < r)
    (center : p ∈ S) (inside : S ⊆ ball p r) (size : 2*r ≤ D)
    (estimate : ∀ z ∈ closedBall (0 : ℂ) 2, ‖Dbar model z‖ ≤ C) :
    Cut U D (4*π*C*r) S (localCut p r) := by
  refine ⟨smoothLocal p r,?_,?_,fun z far => outside _ _ pos (size.trans (far p center)),?_⟩
  · intro z
    change ‖(1 : ℂ) - (bump (rescale p r z) : ℂ)‖ ≤ 1
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr bump.le_one)]
    exact sub_le_self _ bump.nonneg
  · intro z hz
    filter_upwards [isOpen_ball.mem_nhds (inside hz)] with w hw
    have h : rescale p r w ∈ closedBall (0 : ℂ) bump.rIn := by
      rw [mem_closedBall,scaledNorm _ _ pos]
      exact (div_le_one pos).mpr (mem_ball.mp hw).le
    simp [localCut,model,bump.one_of_mem_closedBall h]
  let B := closedBall p (2*r)
  let d := fun z => ‖Dbar (localCut p r) z‖
  have off (z : ℂ) (hz : z ∉ B) : d z = 0 := by
    have same : localCut p r =ᶠ[𝓝 z] fun _ => 1 := by
      have far : 2*r < dist z p := lt_of_not_ge (mt mem_closedBall.mpr hz)
      filter_upwards [((continuous_id.dist (continuous_const (y := p))).continuousAt
        (x := z)).eventually (lt_mem_nhds far)] with w hw
      exact outside p w pos (le_of_lt hw)
    have flat : HasFDerivAt (localCut p r) (0 : ℂ →L[ℝ] ℂ) z :=
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) z).congr_of_eventuallyEq same
    simp [d,formula flat]
  have restrict : ∫ z in U ∩ B, d z = ∫ z in U, d z := by
    rw [inter_comm,← Measure.restrict_restrict (show MeasurableSet B from measurableSet_closedBall)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero off
  have fin : IntegrableOn d B := ((dbContinuous (smoothLocal p r)).norm.continuousOn.integrableOn_compact
    (isCompact_closedBall p (2*r)))
  have limit (z) (hz : z ∈ B) : ‖d z‖ ≤ r⁻¹*C := by
    have h : rescale p r z ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall,scaledNorm _ _ pos]; exact (div_le_iff₀ pos).mpr (mem_closedBall.mp hz)
    dsimp only [d]
    rw [norm_norm,localDerivative,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
    exact mul_le_mul_of_nonneg_left (estimate _ h) (inv_nonneg.mpr pos.le)
  change (∫ z in U, d z) ≤ _
  rw [← restrict]
  refine (setIntegral_mono_set fin (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => h.2)).trans ?_
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall p (2*r)).measure_lt_top limit).trans ?_)
  rw [Measure.real,volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),ENNReal.coe_toReal]
  change r⁻¹ * C * ((2*r)^2 * π) ≤ _
  exact le_of_eq (by field_simp; ring)

/-- The integral bound scales with the length of the parameter interval.
Bisecting an arc therefore does not increase the bound. -/
lemma bisect (bounded : Bornology.IsBounded U) {L : ℝ} (lip : 0 < L)
    (bound : ∀ z ∈ closedBall (0 : ℂ) 2, ‖Dbar model z‖ ≤ C)
    (n : ℕ) (lt : a < b)
    (speed : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (γ x) (γ y) ≤ L * |x-y|)
    (size : 4*L*(b-a)*(1/2:ℝ)^n ≤ r) :
    ∃ f, Cut U r (4*π*C*(2*L*(b-a))) (γ '' Icc a b) f := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero,mul_one] at size
    have pos := sub_pos.mpr lt
    refine ⟨_,single (γ a) (by positivity) (mem_image_of_mem _ (left_mem_Icc.mpr lt.le))
      ?_ (by linarith) bound⟩
    rintro _ ⟨x,hx,rfl⟩
    apply lt_of_le_of_lt (speed x hx a (left_mem_Icc.mpr lt.le))
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    nlinarith [hx.2,mul_pos lip pos]
  | succ n ih =>
    let m := (a+b)/2
    have left : a < m := by unfold m; linarith
    have right : m < b := by unfold m; linarith
    have first := Icc_subset_Icc (le_refl a) right.le
    have last := Icc_subset_Icc left.le (le_refl b)
    rw [pow_succ] at size
    obtain ⟨f,p⟩ := ih left (fun x hx y hy => speed x (first hx) y (first hy))
      (by unfold m; linarith)
    obtain ⟨g,q⟩ := ih right (fun x hx y hy => speed x (last hx) y (last hy))
      (by unfold m; linarith)
    have combined := combine bounded p q
    rw [← image_union,Icc_union_Icc_eq_Icc left.le right.le,
      show 4*π*C*(2*L*(m-a)) + 4*π*C*(2*L*(b-m)) = 4*π*C*(2*L*(b-a)) by ring] at combined
    exact ⟨_,combined⟩

def Covers (U S : Set ℂ) :=
  ∃ cost : ℝ, ∀ δ : ℝ, 0 < δ → ∃ f, Cut U δ cost S f

lemma join (bounded : Bornology.IsBounded U) (p : Covers U S) (q : Covers U T) :
    Covers U (S ∪ T) := by
  obtain ⟨c,first⟩ := p
  obtain ⟨d,last⟩ := q
  refine ⟨c+d,fun δ pos => ?_⟩
  obtain ⟨_,f⟩ := first δ pos
  obtain ⟨_,g⟩ := last δ pos
  exact ⟨_,combine bounded f g⟩

lemma coverPath (bounded : Bornology.IsBounded U) (path : RegularPath γ a b) :
    Covers U (γ '' Icc a b) := by
  unfold RegularPath definition_3_1_1 at path
  induction path with
  | @arc a b lt v c cv d nz =>
    obtain ⟨M,limit⟩ := isCompact_Icc.exists_bound_of_continuousOn cv
    obtain ⟨C,estimate⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn
      (dbContinuous smoothModel).continuousOn
    let L := |M|+1
    have pos : 0 < L := by unfold L; positivity
    have speed (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) :
        dist (γ x) (γ y) ≤ L * |x-y| := by
      rw [dist_eq_norm,← Real.norm_eq_abs]
      exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (p052_l25 lt c cv d)
        (fun t ht => (limit t ht).trans ((le_abs_self M).trans (by unfold L; linarith))) hy hx
    refine ⟨4*π*C*(2*L*(b-a)),fun δ hδ => ?_⟩
    have width : 0 < 4*L*(b-a) := by have := sub_pos.mpr lt; positivity
    obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one (div_pos hδ width) (by norm_num : (1/2:ℝ) < 1)
    exact bisect bounded pos estimate n lt speed (by rw [mul_comm]; exact ((lt_div_iff₀ width).mp small).le)
  | join p q left right =>
    rw [← Icc_union_Icc_eq_Icc p.lt.le q.lt.le,image_union]
    exact join bounded left right

lemma coverTrace (bounded : Bornology.IsBounded U) (A : List (ℤ × Track univ)) :
    Covers U (trace A) := by
  induction A with
  | nil =>
    refine ⟨0,fun δ _ => ⟨fun _ => 1,contDiff_const,by simp,by simp [trace],by simp,?_⟩⟩
    simp [formula (hasFDerivAt_const (𝕜 := ℝ) (1:ℂ) _)]
  | cons w A ih =>
    have split : trace (w::A) = w.2.curve '' Icc w.2.start w.2.stop ∪ trace A := by
      ext z
      simp only [trace,mem_iUnion,List.mem_cons,mem_union]
      constructor
      · rintro ⟨t,rfl|h,hz⟩
        · exact Or.inl hz
        exact Or.inr ⟨t,h,hz⟩
      rintro (hz|⟨t,h,hz⟩)
      · exact ⟨_,Or.inl rfl,hz⟩
      exact ⟨_,Or.inr h,hz⟩
    rw [split]
    exact join bounded (coverPath bounded w.2.path) ih

variable {A : List (ℤ × Track univ)} {ε : ℝ}

/-- Apply the neighborhood theorem to a function vanishing near the frontier. -/
lemma away (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : OrientedBoundary U A) (d : ContDiffOn ℝ 1 f U) (c : Continuous f)
    (integrable : IntegrableOn (Dbar f) U) (nonneg : 0 ≤ ε) (bound : ∀ z ∈ U, ‖f z‖ ≤ ε)
    (cut : Cut U r C (trace A) g) :
    ‖∫ z in U, g z * Dbar f z‖ ≤ C * ε := by
  let Z := interior {z | g z = 0}
  have covers : frontier U ⊆ Z := by
    rw [← boundary.2.1]
    exact fun z hz => mem_interior_iff_mem_nhds.mpr (cut.zero z hz)
  have neighborhood : closure U ⊆ U ∪ Z := by
    intro z hz
    by_cases inside : z ∈ U
    · exact Or.inl inside
    exact Or.inr (covers ⟨hz,fun h => inside (interior_subset h)⟩)
  have smooth : ContDiffOn ℝ 1 (fun z => g z * f z) (U ∪ Z) := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    rcases hz with u|near
    · exact (cut.smooth.contDiffAt).mul (d.contDiffAt (opened.mem_nhds u))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds near] with w hw
    rw [show g w = 0 from @interior_subset _ _ {z | g z = 0} w hw,zero_mul]
  have vanish : Along A (fun z => g z * f z) = 0 := by
    rw [alongCongr (f := fun _ => 0) (fun z hz => by rw [(cut.zero z hz).self_of_nhds,zero_mul])]
    simp [Along,p058_l90,Track.run,Line,definition_3_1_3]
  have green := theorem_4_7_5 opened boundary (opened.union isOpen_interior) neighborhood smooth
  have cancel : ∫ z in U, Dbar (fun w => g w * f w) z = 0 := by
    rw [vanish] at green
    exact (mul_eq_zero.mp green.symm).resolve_left (by simp)
  have first := (dbIntegrable bounded cut.smooth).mul_bdd c.aestronglyMeasurable
    ((ae_restrict_mem opened.measurableSet).mono bound)
  have second := integrable.bdd_mul cut.smooth.continuous.aestronglyMeasurable
    (Eventually.of_forall cut.small)
  have sum : (∫ z in U, Dbar g z * f z) + (∫ z in U, g z * Dbar f z) = 0 := by
    rw [← integral_add first second,← cancel]
    apply setIntegral_congr_fun opened.measurableSet
    intro z hz
    exact (product (cut.smooth.differentiable one_ne_zero z)
      ((d.contDiffAt (opened.mem_nhds hz)).differentiableAt one_ne_zero)).symm
  rw [show (∫ z in U, g z * Dbar f z) = -∫ z in U, Dbar g z * f z from
    eq_neg_of_add_eq_zero_right sum,norm_neg]
  by_cases empty : U = ∅
  · have h := cut.bound
    simp [empty] at h ⊢
    exact mul_nonneg h nonneg
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right cut.bound ((norm_nonneg _).trans (bound w hw))))
  rw [← integral_mul_const]
  apply integral_mono_ae first.norm ((dbIntegrable bounded cut.smooth).norm.mul_const ε)
  filter_upwards [ae_restrict_mem opened.measurableSet] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bound z hz) (norm_nonneg _)

/-- Shrink the collar. Each interior point eventually sees a constant cutoff of one. -/
lemma areaBound (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : OrientedBoundary U A) (d : ContDiffOn ℝ 1 f U) (c : Continuous f)
    (integrable : IntegrableOn (Dbar f) U) (bound : ∀ z ∈ U, ‖f z‖ ≤ ε)
    (nonneg : 0 ≤ ε) (family : ∀ δ : ℝ, 0 < δ → ∃ g, Cut U δ C (trace A) g) :
    ‖∫ z in U, Dbar f z‖ ≤ C * ε := by
  let radius (n : ℕ) := (1/2:ℝ)^n
  choose χ cut using fun n => family (radius n) (by unfold radius; positivity)
  have convergence : Tendsto (fun n => ∫ z in U, χ n z * Dbar f z) atTop
      (𝓝 (∫ z in U, Dbar f z)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n z => χ n z * Dbar f z)
      (fun z => ‖Dbar f z‖) ?_ integrable.norm ?_ ?_
    rotate_left 2
    · filter_upwards [ae_restrict_mem opened.measurableSet] with z hz
      obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp opened z hz
      apply tendsto_const_nhds.congr'
      have limit : Tendsto radius atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      filter_upwards [limit.eventually (gt_mem_nhds hδ)] with n hn
      have far : ∀ w ∈ trace A, radius n ≤ dist z w := by
        rw [boundary.2.1]
        intro w hw
        exact hn.le.trans (le_of_not_gt fun h => hw.2
          (opened.interior_eq.symm ▸ ball (mem_ball'.mpr h)))
      rw [(cut n).one z far,one_mul]
    · exact fun n => (cut n).smooth.continuous.aestronglyMeasurable.mul integrable.aestronglyMeasurable
    exact fun n => Eventually.of_forall fun z => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ((cut n).small z)
  exact le_of_tendsto convergence.norm (Eventually.of_forall fun n =>
    away opened bounded boundary d c integrable nonneg bound (cut n))

lemma alongBound (A : List (ℤ × Track univ)) :
    ∃ L : ℝ, ∀ (h : ℂ → ℂ), Continuous h → ∀ ε, (∀ z ∈ trace A, ‖h z‖ ≤ ε) →
      ‖Along A h‖ ≤ L * ε := by
  induction A with
  | nil => exact ⟨0,by simp [Along,p058_l90]⟩
  | cons w A ih =>
    obtain ⟨L,bound⟩ := ih
    refine ⟨‖(w.1:ℂ)‖ * Length w.2.curve w.2.start w.2.stop + L,?_⟩
    intro h c ε small
    have first := (proposition_3_1_8 w.2.path c.continuousOn).2 ε
      (fun z hz => small z (mem_iUnion₂.mpr ⟨w,List.mem_cons_self,hz⟩))
    have rest := bound h c ε (fun z hz => small z (by
      obtain ⟨v,member,hit⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨v,List.mem_cons_of_mem w member,hit⟩))
    change ‖(w.1:ℂ) * w.2.run h + Along A h‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,add_mul,mul_assoc,mul_comm (Length _ _ _)]
    exact add_le_add (mul_le_mul_of_nonneg_left first (norm_nonneg _)) rest

lemma approximate (bounded : Bornology.IsBounded U) (c : Continuous f) (pos : 0 < ε) :
    ∃ g : ℂ → ℂ, ContDiff ℝ 1 g ∧ ∀ z ∈ closure U, ‖f z - g z‖ ≤ ε := by
  obtain ⟨δ,positive,uniform⟩ := Metric.mem_uniformity_dist.mp
    (bounded.isCompact_closure.uniformContinuousAt_of_continuousAt f
      (fun _ _ => c.continuousAt) (Metric.uniformity_basis_dist.mem_of_mem pos))
  obtain ⟨g,d,close⟩ := c.exists_contDiff_dist_le_of_forall_mem_ball_dist_le positive
  refine ⟨g,d.of_le (by simp),fun z hz => ?_⟩
  rw [← dist_eq_norm,dist_comm]
  apply close z
  intro w hw
  rw [dist_comm]
  exact le_of_lt (uniform (mem_ball'.mp hw) hz)

lemma continuousGreen (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (boundary : OrientedBoundary U A) (d : ContDiffOn ℝ 1 f U) (c : Continuous f)
    (integrable : IntegrableOn (Dbar f) U) :
    Along A f = 2 * I * ∫ z in U, Dbar f z := by
  obtain ⟨C,family⟩ := coverTrace bounded A
  obtain ⟨L,length⟩ := alongBound A
  let error := Along A f - 2*I * ∫ z in U, Dbar f z
  have estimate (ε : ℝ) (pos : 0 < ε) : ‖error‖ ≤ (L+2*C)*ε := by
    obtain ⟨g,dg,close⟩ := approximate bounded c pos
    let h := fun z => f z - g z
    have ch : Continuous h := c.sub dg.continuous
    have dh : ContDiffOn ℝ 1 h U := d.sub dg.contDiffOn
    have linear : EqOn (Dbar h) (fun z => Dbar f z - Dbar g z) U :=
      fun z hz => difference ((d.contDiffAt (opened.mem_nhds hz)).differentiableAt one_ne_zero)
        (dg.differentiable one_ne_zero z)
    have gi := dbIntegrable bounded dg
    have hi : IntegrableOn (Dbar h) U :=
      (integrable.sub gi).congr_fun linear.symm opened.measurableSet
    have area := areaBound opened bounded boundary dh ch hi
      (fun z hz => close z (subset_closure hz)) pos.le family
    have line := length h ch ε (fun z hz =>
      close z (frontier_subset_closure (boundary.2.1.subset hz)))
    have green := theorem_4_7_5 opened boundary isOpen_univ (subset_univ _) dg.contDiffOn
    have split : error = Along A h - 2 * I * ∫ z in U, Dbar h z := by
      rw [setIntegral_congr_fun opened.measurableSet linear,integral_sub integrable gi,
        show Along A h = Along A f - Along A g from alongSub A c.continuousOn dg.continuous.continuousOn,
        green]
      unfold error; ring
    rw [split]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_ofNat,add_mul,mul_assoc]
    exact add_le_add line (mul_le_mul_of_nonneg_left area (by norm_num))
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  by_contra ne
  have pos := lt_of_le_of_ne (norm_nonneg error) (Ne.symm ne)
  have bound := estimate (‖error‖ / (|L+2*C|+1)) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at bound
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (L+2*C)) pos.le]

end Collar

/-- 121:30–33. Green's formula with interior C¹ regularity and continuous
boundary values. Bounded partials supply the required area integrability. -/
theorem exercise_4_7_5 {U : Set ℂ} {A : List (ℤ × Track univ)} {f : ℂ → ℂ}
    (bounded : Bornology.IsBounded U) (opened : IsOpen U) (boundary : OrientedBoundary U A)
    (continuous : ContinuousOn f (closure U)) (smooth : ContDiffOn ℝ 1 f U)
    {M N : ℝ} (x : ∀ z ∈ U, ‖X f z‖ ≤ M) (y : ∀ z ∈ U, ‖Y f z‖ ≤ N) :
    Along A f = 2 * I * ∫ z in U, Dbar f z := by
  obtain ⟨g,c,agree⟩ := p059_l15 _ isClosed_closure continuous
  have equal : EqOn (Dbar f) (Dbar g) U := by
    intro z hz
    have near : f =ᶠ[𝓝 z] g :=
      (opened.eventually_mem hz).mono fun w hw => (agree (subset_closure hw)).symm
    have d := ((smooth.contDiffAt (opened.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    exact (Collar.formula d).trans (Collar.formula (d.congr_of_eventuallyEq near.symm)).symm
  have integral := p121_l26 bounded opened smooth x y
  rw [← alongCongr (agree.mono (boundary.2.1.subset.trans frontier_subset_closure)),
    setIntegral_congr_fun opened.measurableSet equal]
  exact Collar.continuousGreen opened bounded boundary
    (smooth.congr (agree.mono subset_closure)) c (integral.congr_fun equal opened.measurableSet)

abbrev GreenWithContinuousBoundaryValues := @exercise_4_7_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
