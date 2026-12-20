import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Zeros
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Boundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Complex Set Filter Function Metric
open scoped Topology ComplexConjugate
variable {n : ℕ} {U D : Set (Space n)} {f : Space n → ℂ} {a : Space n}

theorem p024_l18 :
    let A := {p : ℂ × ℂ | Summable fun k : ℕ => ‖p.1 * p.2 ^ k‖}
    interior A = {p | ‖p.2‖ < 1} ∧ ¬ IsOpen A ∧ ¬ IsClosed A ∧
      closure A ≠ closure (interior A) := by
  let S := {p : ℂ × ℂ | ‖p.2‖ < 1}
  let A := {p : ℂ × ℂ | Summable fun k : ℕ => ‖p.1 * p.2 ^ k‖}
  have he (p : ℂ × ℂ) : p ∈ A ↔ ‖p.2‖ < 1 ∨ p.1 = 0 := example_1_2_4 _ _
  have ho : IsOpen S := isOpen_lt continuous_snd.norm continuous_const
  have hs : S ⊆ A := fun p hp => (he p).mpr (.inl hp)
  have hi : interior A = S := by
    refine Subset.antisymm ?_ (interior_maximal hs ho)
    intro p hp
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    rcases (he p).mp (interior_subset hp) with hl|hz
    · exact hl
    obtain ⟨z,hz',hne⟩ := ((eventually_mem_set.mpr
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ))).and
        (eventually_mem_set.mpr (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ)))).exists
    have hm : (z,p.2) ∈ ball p δ := by
      simpa [mem_ball,Prod.dist_eq,hz,hδ] using (mem_ball.mp hz')
    exact ((he _).mp (h hm)).resolve_right hne
  have h2 : ((0,2) : ℂ × ℂ) ∈ A := (he _).mpr (.inr rfl)
  have hc : closure S ⊆ {p : ℂ × ℂ | ‖p.2‖ ≤ 1} :=
    closure_minimal (fun x h => show ‖x.2‖ ≤ 1 from le_of_lt h) (isClosed_le continuous_snd.norm continuous_const)
  have hne : closure A ≠ closure S := by
    intro e
    have hm := hc (e ▸ subset_closure h2 : ((0,2) : ℂ × ℂ) ∈ closure S)
    norm_num at hm
  refine ⟨hi,fun h => hne (by rw [← hi,h.interior_eq]),?_,by rwa [hi]⟩
  intro h
  have sub : (ball (0:ℂ) 1) ⊆ (fun w : ℂ => ((1:ℂ),w)) ⁻¹' A :=
    fun _ hw => hs (mem_ball_zero_iff.mp hw)
  have cl := closure_minimal sub (h.preimage (by fun_prop))
  rw [closure_ball _ one_ne_zero] at cl
  have := (he (1,1)).mp (cl (show (1:ℂ) ∈ closedBall 0 1 by simp [mem_closedBall]))
  simp at this
abbrev ExceptionalAxisTopology := p024_l18

theorem p025_l08 (h : p025_l06 U) :
    U = ⋃ (r : Radius n) (_ : definition_1_1_1 0 r ⊆ U), definition_1_1_1 0 r := by
  refine Subset.antisymm ?_ (iUnion_subset fun _ => iUnion_subset fun hs => hs)
  intro z hz
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (h.1.1.mem_nhds hz)
  let v : Space n := fun i => if z i = 0 then (δ/2 : ℝ) else
    (1 + δ/2/‖z i‖ : ℝ) • z i
  have hv (i) : dist (v i) (z i) = δ/2 ∧ ‖z i‖ < ‖v i‖ := by
    by_cases e : z i = 0
    · simp [v,e,abs_of_pos (half_pos hδ),half_pos hδ,hδ.le,hδ.ne']
    have hp := norm_pos_iff.mpr e
    have he : 0 < δ/2/‖z i‖ := by positivity
    simp only [v,if_neg e,dist_eq_norm_sub,add_smul,one_smul,add_sub_cancel_left]
    constructor
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,div_mul_cancel₀ _ hp.ne']
    · rw [← show (1+δ/2/‖z i‖ : ℝ) • z i =
          z i + (δ/2/‖z i‖ : ℝ) • z i by rw [add_smul,one_smul],
        norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+δ/2/‖z i‖)]
      nlinarith
  have hvU := hs ((dist_pi_lt_iff hδ).mpr fun i => (hv i).1.trans_lt (half_lt_self hδ))
  let r : Radius n := ⟨fun i => ‖v i‖,fun i => (norm_nonneg _).trans_lt (hv i).2⟩
  refine mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨?_,fun i => mem_ball_zero_iff.mpr (hv i).2⟩⟩
  exact fun w hw => h.2 _ hvU _ (fun i => (mem_ball_zero_iff.mp (hw i)).le)
abbrev UnionOfCenteredPolydiscs := @p025_l08

theorem p025_l28 :
    let g := fun z : Space 2 => z 0
    definition_1_1_2 univ g ∧ g 1 ≠ 0 ∧ ∀ x, g x = 0 → ∃ᶠ z in 𝓝[≠] x, g z = 0 := by
  have h : definition_1_1_2 univ (fun z : Space 2 => z 0) :=
    of_joint isOpen_univ (by fun_prop)
  exact ⟨h,one_ne_zero,fun x => exercise_1_2_21 le_rfl isOpen_univ h (mem_univ x)⟩
abbrev HyperplaneOfZeros := p025_l28

-- Tilt the values by a constant. On a transverse circle every value is
-- strictly below the doubled peak, contradicting the order-zero estimate.
theorem exercise_1_2_11 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f)
    (ha : a ∈ U) (hm : IsLocalMax (norm ∘ f) a) : ∀ z ∈ U, f z = f a := by
  let g := fun z => f z - f a
  have hg : definition_1_1_2 U g := of_joint hu.1 ((joint hu.1 hf).sub_const _)
  suffices EqOn g 0 U from fun _ hx => sub_eq_zero.mp (this hx)
  by_contra hn
  obtain ⟨v,hv⟩ := p041_l03 hu hg hn ha
  obtain ⟨W,hW,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  have ht : Tendsto (line a v) (𝓝 0) (𝓝 a) := by
    simpa [line] using ((line_diff a v).continuous.continuousAt (x := 0)).tendsto
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hW (ht.eventually ((eventually_mem_set.mpr (hu.1.mem_nhds ha)).and hm)))
  let u := fun t => f (line a v t) + f a
  have hd : DifferentiableOn ℂ u (closedBall 0 r) :=
    ((joint hu.1 hf).comp (line_diff a v).differentiableOn (fun t ht => (hs ht).2.1)).add_const _
  have hc : DiffContOnCl ℂ u (ball 0 r) :=
    ⟨hd.mono ball_subset_closedBall,hd.continuousOn.mono closure_ball_subset_closedBall⟩
  obtain ⟨w,hw,hmax⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn
    ⟨r,by simp [mem_sphere,abs_of_pos hr]⟩ (hd.continuousOn.norm.mono sphere_subset_closedBall)
  have low := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 hr hc
    (C := ‖u w‖) (fun _ hz => hmax hz)
  have hl : 2 * ‖f a‖ ≤ ‖f (line a v w) + f a‖ := by
    simpa [u,line,← two_mul] using low
  have hne : f (line a v w) - f a ≠ 0 :=
    (h ⟨(hs (sphere_subset_closedBall hw)).1,fun e => by
      change w = 0 at e; subst w; simp [mem_sphere,hr.ne] at hw⟩).2
  have hb : ‖f (line a v w)‖ ≤ ‖f a‖ := (hs (sphere_subset_closedBall hw)).2.2
  nlinarith [norm_nonneg (f a),norm_nonneg (f (line a v w)),norm_pos_iff.mpr hne,
    parallelogram_law_with_norm ℂ (f (line a v w)) (f a)]
abbrev MaximumViaCauchyEstimate := @exercise_1_2_11

theorem p027_l32 (hm : p027_l26 U D f) (ha : a ∈ U) :
    p027_l31 U D f a ↔ ∀ W, a ∈ W → W ⊆ U → ∀ g h, localFraction W D f g h → h a = 0 := by
  constructor
  · intro hp W hw hs g h hh
    by_contra hn
    let V := W ∩ h ⁻¹' {0}ᶜ
    have ho : IsOpen V := (p015_l90 hh.1 hh.2.2.1).isOpen_inter_preimage hh.1
      isClosed_singleton.isOpen_compl
    apply hp.2
    refine ⟨V,⟨hw,hn⟩,inter_subset_left.trans hs,ho,g/h,of_joint ho
      (by
        have m : V ⊆ W := inter_subset_left
        rw [div_eq_mul_inv]
        exact ((joint hh.1 hh.2.1).mono m).mul (((joint hh.1 hh.2.2.1).mono m).inv (fun x hx => hx.2))),?_⟩
    exact fun _ hx => (eq_div_iff hx.1.2).mpr (hh.2.2.2.2 _ ⟨hx.1.1,hx.2⟩)
  · intro h
    refine ⟨ha,?_⟩
    rintro ⟨W,hw,hs,ho,g,hg,he⟩
    apply one_ne_zero (h W hw hs g (fun _ => 1) ?_)
    refine ⟨ho,hg,of_joint ho (differentiableOn_const _),?_,fun x hx => by simp [he hx]⟩
    intro x hx
    apply _root_.mem_closure_iff.mpr
    intro V hV hv
    obtain ⟨z,⟨hz,hz'⟩,hd⟩ := mem_closure_iff.mp (hm.2.2.2.1 (hs hx)) (V ∩ W)
      (hV.inter ho) ⟨hv,hx⟩
    exact ⟨z,hz,⟨hz',hd⟩,one_ne_zero⟩
abbrev PoleByEveryDenominator := @p027_l32

theorem remark_1_3_2 (z w : Space n) :
    (∃ x y : Fin n → ℝ, z = (fun i => (x i : ℂ) + I * y i) ∧
      w = (fun i => (x i : ℂ) - I * y i)) ↔ w = fun i => conj (z i) := by
  constructor
  · rintro ⟨x,y,rfl,rfl⟩
    funext i; simp [sub_eq_add_neg]
  · rintro rfl
    exact ⟨_,_,(p013_l09 z).1.symm,(p013_l09 z).2.symm⟩
abbrev ConjugateCoordinatesNotIndependent := @remark_1_3_2

theorem p033_l04 (n : ℕ) : SimplyConnectedSpace (UnitBall n) ∧
    SimplyConnectedSpace (UnitPolydisc n) := by
  have hb : Convex ℝ (UnitBall n) := by
    rw [unit_eq]
    exact (convex_ball _ _).linear_preimage ((euclid n).toLinearEquiv.toLinearMap.restrictScalars ℝ)
  haveI := hb.contractibleSpace (p039_l08 n).1.1.2.nonempty
  haveI := (show Convex ℝ (UnitPolydisc n) from convex_ball _ _).contractibleSpace
    (p039_l08 n).2.2.1.1.2.nonempty
  exact ⟨inferInstance,inferInstance⟩
abbrev SimplyConnectedModels := p033_l04

def p039_l54 (a z : Space n) : Space n :=
  (p013_l41 z a / p013_l41 a a) • a
abbrev RadialProjection := @p039_l54

theorem p039_l55 (a : Space n) :
    (∀ z : Space n, p039_l54 0 z = 0) ∧
    (∀ z w, p039_l54 a (z+w) = p039_l54 a z + p039_l54 a w) ∧
    (∀ (t : ℂ) z, p039_l54 a (t • z) = t • p039_l54 a z) := by
  refine ⟨fun z => by simp [p039_l54],fun z w => ?_,fun t z => ?_⟩
  · simp [p039_l54,p013_l41,add_mul,Finset.sum_add_distrib,add_div,add_smul]
  · simp [p039_l54,p013_l41,mul_assoc,← Finset.mul_sum,mul_div_assoc,mul_smul]
abbrev RadialProjectionLinear := @p039_l55

def p039_l57 (a z : Space n) :=
  let s := Real.sqrt (1 - p013_l45 a ^ 2)
  (1 - p013_l41 z a)⁻¹ • (a - p039_l54 a z - s • (z - p039_l54 a z))
abbrev BallFractionalMap := @p039_l57

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
