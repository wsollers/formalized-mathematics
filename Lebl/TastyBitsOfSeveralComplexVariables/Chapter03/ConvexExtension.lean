import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Extensions
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.LewyExtension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.CompactHoleReferences

/-!
# Strongly convex domains and CR boundary values (p. 128)

Follow the proof of Corollary 3.4.2. Theorem 3.4.1(i) provides the
local extensions. Boundary uniqueness allows gluing them near the
boundary, and Exercises 3.4.1 and 2.1.8 fill the remaining hole.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Chapter01 Chapter02 Set Metric Filter Complex
open scoped Topology ContDiff
variable {n : ℕ} {U : Set (Space n)} {p : Space n} {f : Space n → ℂ}

-- A complex tangent vector satisfies two real linear equations.
-- When n ≥ 2 they cannot determine all 2n real coordinates.
private lemma nonzeroComplexTangent (hn : 2 ≤ n) (r : Space n → ℝ) (p : Space n) :
    ∃ v ∈ ComplexTangent r p, v ≠ 0 := by
  let rotation : Space n →ₗ[ℝ] Space n :=
    { toFun := fun v => I • v
      map_add' := smul_add I
      map_smul' := fun a v => smul_comm I a v }
  let D := (fderiv ℝ r p).toLinearMap
  let T := D.prod (D.comp rotation)
  by_contra! none
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro v hv
    exact none v ⟨congrArg Prod.fst hv,congrArg Prod.snd hv⟩
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [← Module.finrank_mul_finrank ℝ ℂ (Space n),Complex.finrank_real_complex,
    Module.finrank_prod] at dim
  simp [Space,p013_l04] at dim
  omega

-- The reference defining equation in Lewy's theorem may point to
-- either side of the domain. Compare it to the inward equation r and
-- reverse its sign if necessary, keeping the original neighborhood.
private lemma orientLewyPatch {W : Set (Space n)} {r s : Space n → ℝ}
    (op : IsOpen W) (center : p ∈ W) (reference : DefinesOn (frontier U) W s)
    (equation : oriented ∞ U p r) :
    ∃ t, DefinesOn (frontier U) W t ∧ oriented ∞ U p t := by
  have hs := reference.atPoint op center equation.1.1
  have chooseSign {t : Space n → ℝ} (ht : DefinesOn (frontier U) W t) {q : Space n → ℝ}
      (ratio : ∀ᶠ x in 𝓝 p, 0 < q x ∧ t x = r x * q x) :
      oriented ∞ U p t := by
    refine ⟨ht.atPoint op center equation.1.1,?_⟩
    filter_upwards [equation.2,ratio] with x sign exactRatio
    rw [exactRatio.2,mul_pos_iff_of_pos_right exactRatio.1,sign.1]
    exact ⟨⟨fun h => mul_neg_of_neg_of_pos h exactRatio.1,
      fun h => lt_of_not_ge fun ge => h.not_ge (mul_nonneg ge exactRatio.1.le)⟩,sign.2⟩
  obtain ⟨q,ratio⟩ := exercise_2_2_2_a equation.1 hs
  obtain ⟨smooth,nonzero,_⟩ := ratio.self_of_nhds
  rcases nonzero.lt_or_gt with negative | positive
  · refine ⟨_,reference.neg,chooseSign reference.neg (q := fun x => -q x) ?_⟩
    filter_upwards [ratio,smooth.continuousAt.eventually (gt_mem_nhds negative)] with x h hx
    exact ⟨neg_pos.mpr hx,by rw [h.2.2,mul_neg]⟩
  refine ⟨s,reference,chooseSign reference (q := q) ?_⟩
  filter_upwards [ratio,smooth.continuousAt.eventually (lt_mem_nhds positive)] with x h hx
  exact ⟨hx,h.2.2⟩

/-- The local step on p. 128 works at any strongly pseudoconvex
boundary point. Part (i) of Lewy's theorem supplies the extension
once we have chosen a positive complex tangent direction. -/
lemma inwardAtStrongPoint (hn : 2 ≤ n) (positive : definition_2_3_5 true U p)
    (cr : SmoothCR (frontier U) f) :
    ∃ (W : Set (Space n)) (G : Space n → ℂ),
      IsOpen W ∧ p ∈ W ∧ DifferentiableOn ℂ G (U ∩ W) ∧
      ContinuousOn G (closure U ∩ W) ∧ EqOn G f (frontier U ∩ W) := by
  obtain ⟨_,r,orientedR,leviR⟩ := positive
  have point := orientedR.1.1
  obtain ⟨W,op,center,⟨s,reference⟩,extend⟩ := lewyCommonNeighborhood cr.1 point
  obtain ⟨t,definer,orientedT⟩ := orientLewyPatch op center reference orientedR
  have leviT := ((proposition_2_3_6 orientedR orientedT).2.2.2 true).mp leviR
  obtain ⟨v,tangent,nonzero⟩ := nonzeroComplexTangent hn t p
  obtain ⟨G,continuous,holo,agree⟩ := (extend t definer f cr).1
    ⟨v,tangent,leviT ⟨v,tangent⟩ nonzero⟩
  -- The chosen orientation specifies the inside only near p.
  obtain ⟨V,sign,openV,mem⟩ := _root_.mem_nhds_iff.mp orientedT.2
  refine ⟨W ∩ V,G,op.inter openV,⟨center,mem⟩,holo.mono ?_,continuous.mono ?_,
    agree.mono (inter_subset_inter_right _ inter_subset_left)⟩
  · exact fun _ h => ⟨h.2.1,(sign h.2.2).1.mp h.1⟩
  exact fun _ h => ⟨h.2.1,le_of_not_gt fun pos => (sign h.2.2).2.mpr pos h.1⟩

/-- Corollary 3.4.2, p. 128. The hypothesis of strong convexity
includes that U is a bounded domain with smooth boundary. -/
theorem corollary_3_4_2 (hn : 2 ≤ n) (strong : p058_l55 true U)
    (cr : SmoothCR (frontier U) f) :
    ∃ F, ContinuousOn F (closure U) ∧ DifferentiableOn ℂ F U ∧ EqOn F f (frontier U) := by
  classical
  -- Strong convexity implies strong pseudoconvexity. Uniqueness on
  -- boundary patches glues the local inward extensions to a collar.
  have positive := exercise_2_3_9 strong
  obtain ⟨K,G,compact,inside,holo,continuous,agree⟩ := p128_l12 strong
    (fun p hp => inwardAtStrongPoint hn (positive.2.2.2 p hp) cr)
  -- Enlarge the compact obstruction to the closure of the strongly
  -- convex domain V from Exercise 3.4.1. Now Exercise 2.1.8 applies.
  have core : CompactlyInside K U := by
    rw [CompactlyInside,p090_l48,compact.isClosed.closure_eq]
    exact ⟨compact,inside⟩
  obtain ⟨V,_,enlarge,closedCore,convex,fit⟩ := exercise_3_4_1 strong core
  have sub : K ⊆ closure V := subset_closure.trans (enlarge.trans subset_closure)
  have op := strong.1.1
  obtain ⟨H,holomorphic,matchG⟩ := exercise_2_1_8 hn op closedCore fit convex
    (holo.mono fun _ h => ⟨h.1,fun k => h.2 (sub k)⟩)
  -- Keep the original trace at boundary points. Near each such point
  -- the filled function agrees with G throughout the closed side.
  let F := fun x => if x ∈ U then H x else f x
  have interiorEq : EqOn F H U := fun _ hx => if_pos hx
  have boundaryEq : EqOn F f (frontier U) := fun _ hx => if_neg (by
    rw [frontier,op.interior_eq] at hx
    exact hx.2)
  have dF := holomorphic.congr interiorEq
  refine ⟨F,?_,dF,boundaryEq⟩
  intro x hx
  by_cases mem : x ∈ U
  · exact ((dF.differentiableAt (op.mem_nhds mem)).continuousAt).continuousWithinAt
  have outside : x ∉ closure V := fun h => mem (fit h)
  have eq : EqOn F G (closure U \ closure V) := by
    rintro y ⟨hy,miss⟩
    by_cases yu : y ∈ U
    · exact (interiorEq yu).trans (matchG ⟨yu,miss⟩)
    have frontierY : y ∈ frontier U := ⟨hy,fun h => yu (interior_subset h)⟩
    exact (boundaryEq frontierY).trans (agree frontierY).symm
  have near : closure U \ closure V ∈ 𝓝[closure U] x :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedCore.isClosed.isOpen_compl.mem_nhds outside))
  have smaller : closure U \ closure V ⊆ closure U \ K :=
    fun _ h => ⟨h.1,fun k => h.2 (sub k)⟩
  exact ((continuous.mono smaller x ⟨hx,outside⟩).mono_of_mem_nhdsWithin near).congr_of_eventuallyEq
    (eq.eventuallyEq_of_mem near) (eq ⟨hx,outside⟩)
abbrev StronglyConvexCRExtension := @corollary_3_4_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
