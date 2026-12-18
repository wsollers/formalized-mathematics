import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open Set Filter Metric InnerProductSpace
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S T : Set E} {p : E}

theorem p234_l03 : p ∈ S.extremePoints ℝ ↔
    p ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      (1-t) • x + t • y = p → p = x ∨ p = y := by
  rw [mem_extremePoints_iff_forall_segment]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h, fun x hx y hy t ht ht' => ?_⟩
    exact (e x hx y hy (by rw [segment_eq_image]; exact ⟨t,ht,ht'⟩)).imp Eq.symm Eq.symm
  · rintro ⟨h,e⟩
    refine ⟨h, fun x hx y hy m => ?_⟩
    rw [segment_eq_image] at m
    obtain ⟨t,ht,hp⟩ := m
    exact (e x hx y hy t ht hp).imp Eq.symm Eq.symm
abbrev ExtremePointByEndpoints := @p234_l03

variable [FiniteDimensional ℝ E]

theorem p234_l04 : p ∈ S.exposedPoints ℝ ↔
    p ∈ S ∧ ∃ (a : E) (b : ℝ), ∀ y ∈ S, y ≠ p → p233_l54 a b y < p233_l54 a b p := by
  constructor
  · rintro ⟨hp,L,h⟩
    refine ⟨hp,(toDual ℝ E).symm L,0, fun y hy ne => ?_⟩
    simpa [p233_l54,toDual_symm_apply] using lt_of_not_ge (mt (h y hy).2 ne)
  · rintro ⟨hp,a,b,h⟩
    refine ⟨hp,toDual ℝ E a,fun y hy => ?_⟩
    by_cases e : y = p
    · subst y; exact ⟨le_rfl,fun _ => rfl⟩
    have u := lt_of_add_lt_add_right (h y hy e)
    exact ⟨u.le,fun v => (u.not_ge v).elim⟩
abbrev ExposedByStrictAffineMaximum := @p234_l04

theorem p234_l06 [Nontrivial E] : p ∈ S.exposedPoints ℝ ↔
    ∃ (a : E) (ha : a ≠ 0) (b : ℝ), S ⊆ p233_l53 a ha b ∧ S ∩ p233_l52 a ha b = {p} := by
  constructor
  · rintro ⟨hp,L,h⟩
    by_cases e : L = 0
    · obtain ⟨a,n⟩ := exists_ne (0 : E)
      have es : S = {p} := eq_singleton_iff_unique_mem.mpr ⟨hp,fun y hy =>
        (h y hy).2 (by simp [e])⟩
      exact ⟨a,n,⟪a,p⟫_ℝ,by simp [es,p233_l53], by simp [es,p233_l52]⟩
    obtain ⟨a,n,eq⟩ := normalOfDual (neg_ne_zero.mpr e)
    refine ⟨a,n,-L p, ?_, eq_singleton_iff_unique_mem.mpr ⟨⟨hp,eq p⟩,?_⟩⟩
    · intro y hy
      change -L p ≤ ⟪a,y⟫_ℝ
      rw [eq]
      exact neg_le_neg (h y hy).1
    · rintro y ⟨hy,u⟩
      exact (h y hy).2 (neg_inj.mp ((eq y).symm.trans u)).ge
  · rintro ⟨a,n,b,sub,eq⟩
    have hp : p ∈ S ∩ p233_l52 a n b := by rw [eq]; exact rfl
    refine ⟨hp.1, -(toDual ℝ E a), fun y hy => ?_⟩
    have ep : ⟪a,p⟫_ℝ = b := hp.2
    have hy' : ⟪a,p⟫_ℝ ≤ ⟪a,y⟫_ℝ := ep.le.trans (sub hy)
    refine ⟨neg_le_neg hy',fun u => ?_⟩
    have m : y ∈ S ∩ p233_l52 a n b :=
      ⟨hy, (le_antisymm (neg_le_neg_iff.mp u) hy').trans ep⟩
    rwa [eq,mem_singleton_iff] at m
abbrev ExposedByUniqueContact := @p234_l06

-- Iterating joins avoids padding a short Carathéodory tuple with
-- arbitrary points of a possibly empty set.
private def stage (S : Set E) : ℕ → Set E
  | 0 => ∅
  | n+1 => S ∪ convexJoin ℝ S (stage S n)

private lemma compactJoin (s : IsCompact S) (t : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let f (p : ℝ × E × E) := (1 - p.1) • p.2.1 + p.1 • p.2.2
  have eq : convexJoin ℝ S T = f '' (Icc 0 1 ×ˢ S ×ˢ T) := by
    ext x
    rw [mem_convexJoin]
    constructor
    · rintro ⟨y,hy,z,hz,h⟩
      rw [segment_eq_image] at h
      obtain ⟨u,hu,e⟩ := h
      exact ⟨(u,y,z),⟨hu,hy,hz⟩,e⟩
    · rintro ⟨⟨u,y,z⟩,⟨hu,hy,hz⟩,rfl⟩
      exact ⟨y,hy,z,hz,by rw [segment_eq_image]; exact ⟨u,hu,rfl⟩⟩
  rw [eq]
  exact (isCompact_Icc.prod (s.prod t)).image (by unfold f; fun_prop)

private lemma stage_contains (n : ℕ) (t : Finset E) (sub : ↑t ⊆ S) (h : t.card ≤ n) :
    convexHull ℝ ↑t ⊆ stage S n := by
  classical
  induction n generalizing t with
  | zero =>
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [e,stage]
  | succ n ih =>
    rcases t.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have lt : (t.erase x).card ≤ n := Nat.le_of_lt_succ
      (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hx) h)
    have m := ih (t.erase x) (Subset.trans (Finset.erase_subset x t) sub) lt
    have e : (↑t : Set E) = insert x (↑(t.erase x) : Set E) := by
      rw [← Finset.coe_insert, Finset.insert_erase hx]
    rw [e,stage]
    rcases (t.erase x).eq_empty_or_nonempty with emp | ne
    · simp [emp, sub hx]
    · rw [convexHull_insert (show (↑(t.erase x) : Set E).Nonempty from ne)]
      exact (convexJoin_mono (singleton_subset_iff.mpr (sub hx)) m).trans subset_union_right

lemma compactHull (s : IsCompact S) : IsCompact (convexHull ℝ S) := by
  have stages (n) : IsCompact (stage S n) ∧ stage S n ⊆ convexHull ℝ S := by
    induction n with
    | zero => exact ⟨isCompact_empty,empty_subset _⟩
    | succ n ih =>
      exact ⟨s.union (compactJoin s ih.1), union_subset (subset_convexHull _ _)
        (convexJoin_subset (subset_convexHull _ _) ih.2 (convex_convexHull _ _))⟩
  let n := Module.finrank ℝ E + 1
  have sub : convexHull ℝ S ⊆ stage S n := by
    intro x hx
    rw [convexHull_eq_union] at hx
    simp only [mem_iUnion,exists_prop] at hx
    obtain ⟨t,st,it,xt⟩ := hx
    have bound := it.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    exact stage_contains n t st (by simpa [n] using bound) xt
  rw [sub.antisymm (stages n).2]
  exact (stages n).1

-- A local maximum of a positive quadratic plus a linear functional
-- exposes a point globally on a convex set.
private lemma expose (c : Convex ℝ S) (hp : p ∈ S) (L : StrongDual ℝ E) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ z in 𝓝 p, z ∈ S → L z + a * ‖z‖^2 ≤ L p + a * ‖p‖^2) :
    p ∈ S.exposedPoints ℝ := by
  let M : StrongDual ℝ E := L + (2*a) • toDual ℝ E p
  have strict (y) (hy : y ∈ S) (ne : y ≠ p) : M y < M p := by
    have u : p ∈ closure (openSegment ℝ p y) :=
      segment_subset_closure_openSegment (left_mem_segment _ _ _)
    obtain ⟨z,hz,m⟩ := mem_closure_iff_nhds.mp u _ h
    have zp : z ≠ p := by
      rintro rfl
      exact ne (left_mem_openSegment_iff.mp m).symm
    have q := hz (c.openSegment_subset hp hy m)
    have pos := mul_pos ha (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr zp.symm)))
    rw [norm_sub_sq_real] at pos
    have lt : M z < M p := by
      change L z + 2*a * ⟪p,z⟫_ℝ < L p + 2*a * ⟪p,p⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      nlinarith
    obtain ⟨u,v,_,hv,e,rfl⟩ := m
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at lt
    by_contra! ge
    nlinarith [mul_le_mul_of_nonneg_left ge hv.le, congrArg (· * M p) e]
  refine ⟨hp,M,fun y hy => ?_⟩
  by_cases e : y = p
  · subst y; exact ⟨le_rfl,fun _ => rfl⟩
  exact ⟨(strict y hy e).le,fun u => ((strict y hy e).not_ge u).elim⟩

theorem theorem_E_2_4 (s : IsClosed S) (c : Convex ℝ S) :
    S.extremePoints ℝ ⊆ closure (S.exposedPoints ℝ) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro r hr
  let K := S ∩ closedBall x r
  have k : IsCompact K := (isCompact_closedBall _ _).inter_left s
  have xk : x ∈ K := ⟨hx.1,mem_closedBall_self hr.le⟩
  let B := K ∩ (ball x r)ᶜ
  have kb : IsCompact B := k.inter_right isOpen_ball.isClosed_compl
  have miss : x ∉ convexHull ℝ B := by
    refine fun u => (c.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2
      (convexHull_mono ?_ u)
    rintro y ⟨hy,e⟩
    exact ⟨hy.1,fun h => e ((mem_singleton_iff.mp h).symm ▸ mem_ball_self hr)⟩
  obtain ⟨L,t,small,big⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ B) (compactHull kb).isClosed miss
  obtain ⟨z,_,bound⟩ := k.exists_isMaxOn ⟨x,xk⟩ (f := fun y => ‖y‖^2) (by fun_prop)
  let a := (L x - t) / (‖z‖^2 + 1)
  have pos : 0 < a := div_pos (sub_pos.mpr big) (by positivity)
  have eq : a * (‖z‖^2 + 1) = L x - t := div_mul_cancel₀ _ (by positivity)
  let q (y : E) := L y + a * ‖y‖^2
  obtain ⟨p,hp,m⟩ := k.exists_isMaxOn ⟨x,xk⟩ (f := q) (by unfold q; fun_prop)
  have ip : p ∈ ball x r := by
    by_contra e
    have b := small p (subset_convexHull ℝ B ⟨hp,e⟩)
    have u : L x + a * ‖x‖^2 ≤ L p + a * ‖p‖^2 := m xk
    have v : ‖p‖^2 ≤ ‖z‖^2 := bound hp
    nlinarith [mul_le_mul_of_nonneg_left v pos.le, mul_nonneg pos.le (sq_nonneg ‖x‖)]
  refine ⟨p,expose c hp.1 L pos ?_,by rw [dist_comm]; exact ip⟩
  filter_upwards [isOpen_ball.mem_nhds ip] with y hy
  exact fun ys => m ⟨ys,ball_subset_closedBall hy⟩
abbrev StraszewiczDensity := @theorem_E_2_4

theorem p234_l12_corrected (k : IsCompact S) (c : Convex ℝ S) (s : S.Nonempty) :
    (S.exposedPoints ℝ).Nonempty := by
  obtain ⟨x,hx⟩ := k.extremePoints_nonempty s
  exact closure_nonempty_iff.mp ⟨x,theorem_E_2_4 k.isClosed c hx⟩
abbrev NonemptyCompactConvexHasExposedPoint := @p234_l12_corrected

theorem p234_l13_corrected (k : IsCompact S) (s : S.Nonempty) :
    ((convexHull ℝ S).exposedPoints ℝ).Nonempty :=
  p234_l12_corrected (compactHull k) (convex_convexHull _ _) (s.mono (subset_convexHull _ _))
abbrev CompactHullHasExposedPoint := @p234_l13_corrected

theorem p234_l12_empty :
    IsCompact (∅ : Set ℝ) ∧ Convex ℝ (∅ : Set ℝ) ∧
    (∅ : Set ℝ).exposedPoints ℝ = ∅ ∧ (convexHull ℝ (∅ : Set ℝ)).exposedPoints ℝ = ∅ :=
  ⟨isCompact_empty,convex_empty,exposedPoints_empty,by simp⟩
abbrev EmptySetHasNoExposedPoints := p234_l12_empty

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
