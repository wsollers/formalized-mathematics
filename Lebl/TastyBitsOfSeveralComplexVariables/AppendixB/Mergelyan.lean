import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.MergelyanKernel
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.MergelyanSmoothing
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Transform
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Runge
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Mergelyan's theorem

Theorem B.31 on p. 213 is stated without proof. We supply a proof from
the conjugate derivative formula on p. 133 and Runge's theorem B.30,
using the kernel and smoothing estimates proved in the two companion
modules. The integral step is what allows f to be merely continuous
at boundary points, even if the interior of K is empty.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Chapter00 Set Filter Metric Function MeasureTheory Complex
open scoped Topology Real
namespace Mergelyan
variable {K S : Set ℂ} {h : ℂ → ℂ} {a z : ℂ} {r ε : ℝ}

section Integral
open scoped ContDiff

-- In units of the smoothing scale r the near region has radius 8.
-- A simple pole is locally integrable in the plane. Beyond this region
-- we use the inverse cube decay of the error. The constant also covers
-- the bounded part of the estimate up through radius 8.
def profile (u : ℂ) : ℝ :=
  (ball (0:ℂ) 9).indicator (fun x => ‖x‖⁻¹) u + 2000000 / (1+‖u‖)^3

lemma profile_nonneg (u : ℂ) : 0 ≤ profile u :=
  add_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (by positivity)

lemma profile_near {u : ℂ} (near : ‖u‖ ≤ 8) : ‖u‖⁻¹ + 2000 ≤ profile u := by
  have member : u ∈ ball (0:ℂ) 9 := mem_ball_zero_iff.mpr (by linarith)
  rw [profile,indicator_of_mem member]
  apply add_le_add le_rfl
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2000*(1+8:ℝ)^3 := by gcongr
    _ ≤ _ := by norm_num

lemma profile_far {u : ℂ} (far : 8 < ‖u‖) : 24000 ≤ profile u * ‖u‖^3 := by
  have lower : 2000000 / (1+‖u‖)^3 ≤ profile u :=
    le_add_of_nonneg_left (indicator_nonneg (fun _ _ => by positivity) _)
  apply le_trans _ (mul_le_mul_of_nonneg_right lower (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 24000 * (2*‖u‖)^3 := by gcongr; linarith
    _ ≤ _ := by nlinarith [pow_nonneg (norm_nonneg u) 3]

lemma profile_integrable : Integrable profile volume := by
  have tail : Integrable (fun u : ℂ => (1+‖u‖)^(-(3:ℝ))) volume :=
    integrable_one_add_norm (by norm_num)
  have cube : Integrable (fun u : ℂ => 2000000 / (1+‖u‖)^3) volume := by
    refine (tail.const_mul 2000000).congr (Eventually.of_forall (fun u => ?_))
    simp only [Real.rpow_neg (by positivity : 0 ≤ 1+‖u‖),Real.rpow_ofNat,div_eq_mul_inv]
  exact (Chapter04.inverse_weight 9).add cube

-- The derivative of the smoothed data costs ε/r and the kernel
-- costs 1/r. Plane area contributes exactly the compensating r².
def majorant (ε r : ℝ) (z w : ℂ) := (ε/r^2) * profile (r⁻¹ • (w-z))

lemma majorant_integrable (positive : 0 < r) (ε : ℝ) (z : ℂ) :
    Integrable (majorant ε r z) volume :=
  ((profile_integrable.comp_smul (inv_ne_zero positive.ne')).comp_sub_right z).const_mul _

lemma majorant_mass (positive : 0 < r) (ε : ℝ) (z : ℂ) :
    (∫ w, majorant ε r z w) = ε * ∫ u, profile u := by
  unfold majorant
  rw [integral_const_mul,integral_sub_right_eq_self (fun u => profile (r⁻¹ • u)),
    Measure.integral_comp_inv_smul_of_nonneg volume profile positive.le,
    Complex.finrank_real_complex,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma kernel_error {w k : ℂ} (positive : 0 < r)
    (size : ‖k‖*(2*r) ≤ 4000)
    (far : 4*(2*r) < ‖z-w‖ → ‖(z-w)⁻¹-k‖*‖z-w‖^3 ≤ 6000*(2*r)^2) :
    ‖(z-w)⁻¹-k‖*r ≤ profile (r⁻¹ • (w-z)) := by
  let u := r⁻¹ • (w-z)
  have scale : ‖u‖ = ‖z-w‖ / r := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),
      norm_sub_rev,div_eq_inv_mul]
  by_cases small : ‖u‖ ≤ 8
  · apply le_trans _ (profile_near small)
    rw [scale,inv_div,div_eq_mul_inv]
    have triangle := norm_sub_le (z-w)⁻¹ k
    rw [norm_inv] at triangle
    linarith [mul_le_mul_of_nonneg_right triangle positive.le]
  have large := lt_of_not_ge small
  have lower : 4*(2*r) < ‖z-w‖ := by
    rw [scale,lt_div_iff₀ positive] at large
    linarith
  have nonzero : 0 < ‖u‖ := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < ‖u‖^3 by positivity)
  apply le_trans _ (profile_far large)
  rw [scale,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (far lower) positive.le]

lemma pole_integrable (cont : Continuous h) (supported : HasCompactSupport h) (z : ℂ) :
    Integrable (fun w => h w * (z-w)⁻¹) volume := by
  have shifted := Chapter04.shifted_integrable (L := ContinuousLinearMap.id ℝ ℂ)
    (fun _ => rfl) cont supported z
  refine (shifted.neg.comp_sub_right z).congr (Eventually.of_forall (fun w => ?_))
  simp only [Pi.neg_apply,ContinuousLinearMap.id_apply,show z + (w-z) = w by ring,smul_eq_mul]
  rw [← neg_sub w z,inv_neg]
  ring

lemma weighted_error {w k : ℂ} (positive : 0 < r) (size : ‖h w‖*r ≤ ε)
    (bound : ‖(z-w)⁻¹ - k‖ * r ≤ profile (r⁻¹ • (w-z))) :
    ‖h w * (z-w)⁻¹ - h w*k‖ ≤ majorant ε r z w := by
  unfold majorant
  rw [← mul_sub,norm_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have nonnegative : 0 ≤ ε := (by positivity : 0 ≤ ‖h w‖*r).trans size
  calc
    _ = (‖h w‖*r)*(‖(z-w)⁻¹-k‖*r) := by ring
    _ ≤ _ := mul_le_mul size bound (by positivity) nonnegative

def Approximates (K : Set ℂ) (h : ℂ → ℂ) (ε r : ℝ) (S : Set ℂ) :=
  ∃ (V : Set ℂ) (H : ℂ → ℂ), IsOpen V ∧ K ⊆ V ∧ DifferentiableOn ℂ H V ∧
    ∀ z ∈ K, ‖(∫ w in S, h w * (z-w)⁻¹) - H z‖ ≤ ∫ w in S, majorant ε r z w

/-- For one piece of the cover, only the mass and the first moment
of the density enter the holomorphic approximant. -/
lemma oneDisc (compact : IsCompact K) (connected : IsConnected Kᶜ)
    (cont : Continuous h) (supported : HasCompactSupport h)
    (positive : 0 < r) (size : ∀ w, ‖h w‖*r ≤ ε)
    (outside : a ∉ K) (measurable : MeasurableSet S) (inside : S ⊆ ball a (2*r)) :
    Approximates K h ε r S := by
  obtain ⟨m,V,F,_,openSet,contains,holomorphic,estimate⟩ :=
    theorem_B_31_kernel compact connected outside (show 0 < 2*r by positivity)
  let moment (w : ℂ) := h w * (w-m)
  have massInt : IntegrableOn h S := (cont.integrable_of_hasCompactSupport supported).integrableOn
  have momentInt : IntegrableOn moment S :=
    ((cont.mul (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (supported.mul_right (f' := fun w => w-m))).integrableOn
  let H (z : ℂ) := (∫ w in S, h w)*F z + (∫ w in S, moment w)*F z^2
  refine ⟨V,H,openSet,contains,(holomorphic.const_mul _).add
    ((holomorphic.pow 2).const_mul _),?_⟩
  intro z hz
  let model (w : ℂ) := h w * (F z + (w-m)*F z^2)
  have identity : model = fun w => h w * F z + moment w * F z^2 := by
    funext w
    unfold model moment
    ring
  have modelInt : IntegrableOn model S := by
    rw [identity]
    exact (massInt.mul_const _).add (momentInt.mul_const _)
  have integral : H z = ∫ w in S, model w := by
    rw [identity,integral_add (massInt.mul_const _) (momentInt.mul_const _),
      integral_mul_const,integral_mul_const]
  rw [integral,← integral_sub (pole_integrable cont supported z).integrableOn modelInt]
  apply norm_integral_le_of_norm_le (majorant_integrable positive ε z).integrableOn
  filter_upwards [ae_restrict_mem measurable] with w hw
  obtain ⟨uniform,far⟩ := estimate w (ball_subset_closedBall (inside hw)) z hz
  exact weighted_error positive (size w) (kernel_error positive uniform far)

lemma Approximates.union {T : Set ℂ} (left : Approximates K h ε r S)
    (right : Approximates K h ε r T) (cont : Continuous h)
    (supported : HasCompactSupport h) (positive : 0 < r)
    (separate : Disjoint S T) (measurable : MeasurableSet T) :
    Approximates K h ε r (S ∪ T) := by
  obtain ⟨U,F,openU,containsU,holF,estimateF⟩ := left
  obtain ⟨V,G,openV,containsV,holG,estimateG⟩ := right
  refine ⟨U ∩ V,fun z => F z + G z,openU.inter openV,subset_inter containsU containsV,
    (holF.mono inter_subset_left).add (holG.mono inter_subset_right),?_⟩
  intro z hz
  have pole := pole_integrable cont supported z
  have bound := majorant_integrable positive ε z
  rw [setIntegral_union separate measurable pole.integrableOn pole.integrableOn,
    setIntegral_union separate measurable bound.integrableOn bound.integrableOn,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (estimateF z hz) (estimateG z hz))

-- Subtract the first disc before applying induction, so overlapping
-- parts contribute to the integral exactly once.
lemma finiteDiscs (compact : IsCompact K) (connected : IsConnected Kᶜ)
    (cont : Continuous h) (supported : HasCompactSupport h)
    (positive : 0 < r) (size : ∀ w, ‖h w‖*r ≤ ε)
    (centers : Finset ↥(Kᶜ)) (measurable : MeasurableSet S)
    (inside : S ⊆ ⋃ a ∈ centers, ball a.val (2*r)) :
    Approximates K h ε r S := by
  classical
  induction centers using Finset.induction_on generalizing S with
  | empty =>
    have empty : S = ∅ := by simpa using inside
    subst S
    exact ⟨univ,fun _ => 0,isOpen_univ,subset_univ _,differentiableOn_const _,by simp⟩
  | @insert a centers _ induction =>
    let B := ball a.val (2*r)
    have remainder : S \ B ⊆ ⋃ b ∈ centers, ball b.val (2*r) := by
      intro w hw
      obtain ⟨b,membership⟩ := mem_iUnion.mp (inside hw.1)
      obtain ⟨member,within⟩ := mem_iUnion.mp membership
      rcases Finset.mem_insert.mp member with equal|rest
      · subst b
        exact (hw.2 within).elim
      exact mem_iUnion₂.mpr ⟨b,rest,within⟩
    have first := oneDisc compact connected cont supported positive size a.property
      (measurable.inter (show MeasurableSet B from measurableSet_ball)) inter_subset_right
    have remaining := induction (measurable.diff measurableSet_ball) remainder
    have split : S ∩ B ∪ S \ B = S := by grind
    rw [← split]
    exact first.union remaining cont supported positive
      (disjoint_left.mpr (fun _ i j => j.2 i.2)) (measurable.diff measurableSet_ball)

lemma approximateIntegral (compact : IsCompact K) (connected : IsConnected Kᶜ)
    (cont : Continuous h) (supported : HasCompactSupport h)
    (positive : 0 < r) (size : ∀ w, ‖h w‖*r ≤ ε)
    (near : ∀ w, h w ≠ 0 → ∃ a ∉ K, ‖w-a‖ < r) :
    ∃ (V : Set ℂ) (H : ℂ → ℂ), IsOpen V ∧ K ⊆ V ∧ DifferentiableOn ℂ H V ∧
      ∀ z ∈ K, ‖(∫ w, h w * (z-w)⁻¹) - H z‖ ≤ ε * ∫ u, profile u := by
  -- Double the radius to cover the closure of the nonzero locus.
  have cover : tsupport h ⊆ ⋃ a : ↥(Kᶜ), ball a.val (2*r) := by
    intro w hw
    obtain ⟨y,hy,close⟩ := Metric.mem_closure_iff.mp hw r positive
    obtain ⟨a,outside,nearby⟩ := near y hy
    refine mem_iUnion.mpr ⟨⟨a,outside⟩,mem_ball.mpr ?_⟩
    rw [← dist_eq_norm] at nearby
    change dist w a < 2*r
    linarith [dist_triangle w y a]
  obtain ⟨centers,finiteCover⟩ := (show IsCompact (tsupport h) from supported).elim_finite_subcover
    _ (fun _ => isOpen_ball) cover
  obtain ⟨V,H,openSet,contains,holomorphic,estimate⟩ := finiteDiscs compact connected cont
    supported positive size centers (isClosed_tsupport h).measurableSet finiteCover
  refine ⟨V,H,openSet,contains,holomorphic,?_⟩
  intro z hz
  have equality : (∫ w in tsupport h, h w * (z-w)⁻¹) = ∫ w, h w * (z-w)⁻¹ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
  rw [← equality,← majorant_mass positive ε z]
  refine (estimate z hz).trans (setIntegral_le_integral (majorant_integrable positive ε z) ?_)
  have tolerance : 0 ≤ ε := (by positivity : 0 ≤ ‖h 0‖*r).trans (size 0)
  exact Eventually.of_forall (fun w => mul_nonneg (by positivity) (profile_nonneg _))

-- Translate the identity from p. 133 and absorb its minus sign
-- by writing z−w in the denominator.
lemma reproduce {g : ℂ → ℂ} (regular : ContDiff ℝ ∞ g) (supported : HasCompactSupport g) (z : ℂ) :
    g z = (π:ℂ)⁻¹ * ∫ w, Dbar g w * (z-w)⁻¹ := by
  have identity := Chapter04.p133_l63 (L := ContinuousLinearMap.id ℝ ℂ)
    (fun _ => rfl) (regular.of_le (by simp)) supported z
  change -(π:ℂ)⁻¹ * (∫ w, w⁻¹ * Dbar g (z+w)) = g z at identity
  rw [← identity,neg_mul,← mul_neg,← integral_neg,
    ← integral_add_left_eq_self (fun w => Dbar g w * (z-w)⁻¹) z]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [show z - (z+w) = -w by ring,inv_neg]
  ring

lemma supportedBar {g : ℂ → ℂ} (supported : HasCompactSupport g) :
    HasCompactSupport (Dbar g) := by
  have derivative := (supported.fderiv_apply ℝ 1).add
    ((supported.fderiv_apply ℝ I).mul_left (f := fun _ => I))
  exact derivative.comp_left (g := fun x => x/2) (by simp)

lemma continuousBar {g : ℂ → ℂ} (regular : ContDiff ℝ ∞ g) : Continuous (Dbar g) := by
  have derivative := regular.continuous_fderiv (by simp)
  exact ((derivative.clm_apply continuous_const).add
    (continuous_const.mul (derivative.clm_apply continuous_const))).div_const 2

/-- Supplied integral step for Theorem B.31 on p. 213. Approximate
the data uniformly by a function holomorphic on a neighborhood of K. -/
lemma holomorphicApproximation {K : Set ℂ} {f : ℂ → ℂ} {ε : ℝ}
    (compact : IsCompact K) (connected : IsConnected Kᶜ) (cont : ContinuousOn f K)
    (holomorphic : DifferentiableOn ℂ f (interior K)) (positive : 0 < ε) :
    ∃ (V : Set ℂ) (H : ℂ → ℂ), IsOpen V ∧ K ⊆ V ∧ DifferentiableOn ℂ H V ∧
      ∀ z ∈ K, ‖H z - f z‖ < ε := by
  let C := 1 + ‖(π:ℂ)⁻¹‖ * ∫ u, profile u
  have nonnegative : 0 ≤ ∫ u, profile u := integral_nonneg profile_nonneg
  have cpos : 0 < C := by unfold C; positivity
  let η := (ε/2)/C
  have small : 0 < η := div_pos (half_pos positive) cpos
  obtain ⟨r,radius,choose⟩ := theorem_B_31_smoothing compact cont holomorphic small
  obtain ⟨g,regular,supported,close,size,near⟩ := choose r radius le_rfl
  obtain ⟨V,H,openSet,contains,holH,estimate⟩ := approximateIntegral compact connected
    (continuousBar regular) (supportedBar supported) radius size near
  refine ⟨V,fun z => (π:ℂ)⁻¹ * H z,openSet,contains,holH.const_mul _,?_⟩
  intro z hz
  have error : ‖g z - (π:ℂ)⁻¹ * H z‖ ≤ ‖(π:ℂ)⁻¹‖ * (η * ∫ u, profile u) := by
    rw [reproduce regular supported z,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (estimate z hz) (norm_nonneg _)
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g z) _).trans_lt ?_
  have approximation := close z hz
  rw [dist_eq_norm,norm_sub_rev] at approximation
  have budget : η*C = ε/2 := div_mul_cancel₀ _ cpos.ne'
  unfold C at budget
  linarith

end Integral

open OnePoint
variable {U : Set ℂ} {R : ℝ}

/-- Join the compact part of the exterior of U to the outside
of a large disc, staying in the connected complement of K. -/
lemma closedExterior (compact : IsCompact K) (connected : IsConnected Kᶜ)
    (openSet : IsOpen U) (contains : K ⊆ U) :
    ∃ (R : ℝ) (S : Set ℂ), 0 < R ∧ IsClosed S ∧ IsPreconnected S ∧
      (ball (0:ℂ) R)ᶜ ⊆ S ∧ Uᶜ ⊆ S ∧ S ⊆ Kᶜ := by
  obtain ⟨R,positive,bound⟩ := compact.isBounded.exists_pos_norm_lt
  let E := (ball (0:ℂ) R)ᶜ
  have exterior := Separation.outsideConnected positive
  obtain ⟨a,ha⟩ := exterior.nonempty
  have outside : E ⊆ Kᶜ := fun x hx hk => hx (mem_ball_zero_iff.mpr (bound x hk))
  let P (T : Set ℂ) := ∃ S, IsClosed S ∧ IsPreconnected S ∧ E ⊆ S ∧ T ⊆ S ∧ S ⊆ Kᶜ
  let T := closedBall (0:ℂ) R ∩ Uᶜ
  have compactPart : IsCompact T := (isCompact_closedBall _ _).inter_right openSet.isClosed_compl
  -- At each point attach a small closed disc and a path back to a.
  -- These additions preserve connectedness under finite unions.
  have cover : P T := by
    refine compactPart.induction_on (p := P)
      ⟨E,isOpen_ball.isClosed_compl,exterior.isPreconnected,Subset.rfl,empty_subset _,outside⟩ ?_ ?_ ?_
    · rintro A B sub ⟨S,closed,joined,large,fit,avoids⟩
      exact ⟨S,closed,joined,large,sub.trans fit,avoids⟩
    · rintro A B ⟨S,closedS,joinedS,largeS,fitS,avoidsS⟩ ⟨W,closedW,joinedW,largeW,fitW,avoidsW⟩
      exact ⟨S ∪ W,closedS.union closedW,joinedS.union a (largeS ha) (largeW ha) joinedW,
        largeS.trans subset_union_left,union_subset_union fitS fitW,union_subset avoidsS avoidsW⟩
    intro x hx
    have out : x ∈ Kᶜ := fun i => hx.2 (contains i)
    have opened := compact.isClosed.isOpen_compl
    obtain ⟨γ,avoids⟩ :=
      (opened.isConnected_iff_isPathConnected.mp connected).joinedIn a (outside ha) x out
    obtain ⟨r,pos,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds out)
    let D := closedBall x r
    have joined : IsPreconnected (E ∪ range γ) :=
      exterior.isPreconnected.union a ha (mem_range.mpr ⟨0,γ.source⟩) (isPreconnected_range γ.continuous)
    refine ⟨D,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ pos),E ∪ range γ ∪ D,
      (isOpen_ball.isClosed_compl.union (isCompact_range γ.continuous).isClosed).union isClosed_closedBall,
      joined.union x (.inr (mem_range.mpr ⟨1,γ.target⟩)) (mem_closedBall_self pos.le)
        (convex_closedBall _ _).isPreconnected,?_,subset_union_right,?_⟩
    · exact subset_union_left.trans subset_union_left
    exact union_subset (union_subset outside (range_subset_iff.mpr avoids)) fit
  obtain ⟨S,closed,joined,large,fit,avoids⟩ := cover
  refine ⟨R,S,positive,closed,joined,large,?_,avoids⟩
  intro z hz
  by_cases near : z ∈ ball (0:ℂ) R
  · exact fit ⟨ball_subset_closedBall near,hz⟩
  exact large near

-- The closure of this exterior in the sphere contains infinity.
lemma onlyInfinity {S : Set ℂ} (closed : IsClosed S) (joined : IsPreconnected S)
    (large : (ball (0:ℂ) R)ᶜ ⊆ S) (p : RiemannSphere)
    (outside : p ∈ ((fun z : ℂ => (z : RiemannSphere)) '' Sᶜ)ᶜ) :
    (connectedComponentIn ((fun z : ℂ => (z : RiemannSphere)) '' Sᶜ)ᶜ p ∩ {∞}).Nonempty := by
  induction p using OnePoint.rec with
  | infty => exact ⟨∞,mem_connectedComponentIn outside,rfl⟩
  | coe x =>
    have inS : x ∈ S := by
      by_contra bad
      exact outside ⟨x,bad,rfl⟩
    let A := (fun z : ℂ => (z : RiemannSphere)) '' S
    have far : (∞ : RiemannSphere) ∈ closure A := by
      apply mem_closure_of_tendsto OnePoint.tendsto_coe_infty
      rw [coclosedCompact_eq_cocompact]
      filter_upwards [(isCompact_closedBall (0:ℂ) R).compl_mem_cocompact] with z hz
      exact ⟨z,large (fun i => hz (ball_subset_closedBall i)),rfl⟩
    have connected : IsPreconnected A := joined.image _ OnePoint.continuous_coe.continuousOn
    refine ⟨∞,connected.closure.subset_connectedComponentIn
      (subset_closure (show (x : RiemannSphere) ∈ A from ⟨x,inS,rfl⟩)) ?_ far,rfl⟩
    refine closure_minimal ?_ (OnePoint.isOpenMap_coe _ closed.isOpen_compl).isClosed_compl
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    exact hw (coe_injective e ▸ hz)

-- With only the pole at infinity, the fraction constructor is impossible.
lemma polynomial {f : ℂ → ℂ} (generated : Runge.RationalWithPoles {∞} f) :
    ∃ P : Polynomial ℂ, ∀ z, P.eval z = f z := by
  induction generated with
  | constant c => exact ⟨Polynomial.C c,fun _ => Polynomial.eval_C⟩
  | variableTerm => exact ⟨Polynomial.X,fun _ => Polynomial.eval_X⟩
  | fraction b bad => exact (OnePoint.coe_ne_infty b bad).elim
  | add _ _ left right =>
    obtain ⟨P,hP⟩ := left
    obtain ⟨Q,hQ⟩ := right
    exact ⟨P+Q,fun z => by rw [Polynomial.eval_add,hP,hQ]⟩
  | mul _ _ left right =>
    obtain ⟨P,hP⟩ := left
    obtain ⟨Q,hQ⟩ := right
    exact ⟨P*Q,fun z => by rw [Polynomial.eval_mul,hP,hQ]⟩

end Mergelyan

open Mergelyan OnePoint

/-- Mergelyan's theorem (B.31, p. 213). Supplied proof. -/
theorem theorem_B_31 {K : Set ℂ} {f : ℂ → ℂ} {ε : ℝ}
    (compact : IsCompact K) (connected : IsConnected Kᶜ) (cont : ContinuousOn f K)
    (holomorphic : DifferentiableOn ℂ f (interior K)) (positive : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ z ∈ K, ‖P.eval z - f z‖ < ε := by
  obtain ⟨U,H,openSet,contains,holH,first⟩ :=
    holomorphicApproximation compact connected cont holomorphic (half_pos positive)
  -- The first approximation is holomorphic on U, whose complement
  -- might have several components. Apply Runge on Sᶜ inside U.
  obtain ⟨_,S,_,closed,joined,large,outside,avoids⟩ :=
    closedExterior compact connected openSet contains
  have smaller : Sᶜ ⊆ U := compl_subset_comm.mp outside
  have inside : K ⊆ Sᶜ := subset_compl_comm.mp avoids
  have allowed : ({∞} : Set RiemannSphere) ⊆ ((fun z : ℂ => (z : RiemannSphere)) '' Sᶜ)ᶜ :=
    singleton_subset_iff.mpr infty_notMem_image_coe
  obtain ⟨G,generated,second⟩ := theorem_B_30 closed.isOpen_compl allowed
    (onlyInfinity closed joined large) (holH.mono smaller) (half_pos positive) compact inside
  obtain ⟨P,values⟩ := polynomial generated
  refine ⟨P,fun z hz => ?_⟩
  rw [values]
  exact (norm_sub_le_norm_sub_add_norm_sub (G z) (H z) (f z)).trans_lt
    ((add_lt_add (second z hz) (first z hz)).trans_eq (add_halves ε))

abbrev MergelyanApproximation := @theorem_B_31

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
