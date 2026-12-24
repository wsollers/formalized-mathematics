import Zorich.MathematicalAnalysis2.Chapter09.Category
import Zorich.MathematicalAnalysis1.Chapter05.Taylor

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology Metric

-- PDF 45:14–15. Work with one-sided derivatives at the endpoints.
-- First isolate the argument that makes the cutoff uniform.
namespace VanishingDerivatives

variable {S D : Set ℝ} {J : ℕ → ℝ → ℝ} {x : ℝ} {n : ℕ}

def TailZero (J : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) := ∀ k ≥ n, J k x = 0

def regular (J : ℕ → ℝ → ℝ) (S : Set ℝ) : Set ℝ :=
  ⋃ n, interior (Sᶜ ∪ {y | TailZero J n y})

lemma tailClosed (closed : IsClosed S) (continuous : ∀ k, ContinuousOn (J k) S) (n : ℕ) :
    IsClosed (S ∩ {x | TailZero J n x}) := by
  have eq : S ∩ {x | TailZero J n x} =
      S ∩ ⋂ k, ⋂ (_ : n ≤ k), (S ∩ J k ⁻¹' {0}) := by
    ext y
    simp only [mem_inter_iff,mem_setOf_eq,TailZero,mem_iInter,mem_preimage,mem_singleton_iff]
    exact ⟨fun h => ⟨h.1,fun k hk => ⟨h.1,h.2 k hk⟩⟩,fun h =>
      ⟨h.1,fun k hk => (h.2 k hk).2⟩⟩
  rw [eq]
  exact closed.inter (isClosed_iInter fun k => isClosed_iInter fun _ =>
    (continuous k).preimage_isClosed_of_isClosed closed isClosed_singleton)

-- Where there is a uniform cutoff, a zero derivative makes the
-- preceding one constant. Descend to order n, using the values at x.
lemma constantTail (convex : Convex ℝ D) (inside : D ⊆ S)
    (derivatives : ∀ k t, t ∈ S → HasDerivWithinAt (J k) (J (k+1) t) S t)
    (member : x ∈ D) (above : TailZero J (n+1) x)
    {M : ℕ} (uniform : ∀ y ∈ D, TailZero J M y) :
    ∀ k ≥ n, ∀ y ∈ D, J k y = J k x := by
  suffices descend : ∀ d k : ℕ, n ≤ k → M ≤ k+d → ∀ y ∈ D, J k y = J k x from
    fun k hk => descend M k hk (by omega)
  intro d
  induction d with
  | zero =>
    intro k _ high y hy
    exact (uniform y hy k high).trans (uniform x member k high).symm
  | succ d previous =>
    intro k hk high y hy
    have zero (t) (ht : t ∈ D) : J (k+1) t = 0 :=
      (previous (k+1) (by omega) (by omega) t ht).trans (above (k+1) (by omega))
    have bound := convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := J (k+1)) (C := 0)
      (fun t ht => (derivatives k t (inside ht)).mono inside)
      (fun t ht => by rw [zero t ht,norm_zero]) member hy
    exact sub_eq_zero.mp (by simpa using bound)

-- If J k is the last nonzero derivative at some point of D, its
-- value and all higher zeros persist nearby at regular points.
-- This defines a relatively open and closed set. A point where
-- the tail already vanishes excludes such a set by connectedness.
lemma propagate (closed : IsClosed S) (convex : Convex ℝ S)
    (continuous : ∀ k, ContinuousOn (J k) S)
    (derivatives : ∀ k t, t ∈ S → HasDerivWithinAt (J k) (J (k+1) t) S t)
    (pointwise : ∀ t ∈ S, ∃ N, TailZero J N t)
    (connected : IsPreconnected D) (inside : D ⊆ S)
    (known : ∃ t ∈ D, TailZero J n t)
    (exceptional : ∀ t ∈ D, t ∉ regular J S → TailZero J n t) :
    ∀ t ∈ D, TailZero J n t := by
  obtain ⟨a,anchor,vanishes⟩ := known
  have lower (x) (hx : x ∈ D) (k) (hk : n ≤ k) (higher : TailZero J (k+1) x) :
      J k x = 0 := by
    by_contra nonzero
    let C := (S ∩ {y | TailZero J (k+1) y}) ∩ (S ∩ J k ⁻¹' {J k x})
    have closedC : IsClosed C := (tailClosed closed continuous _).inter
      ((continuous k).preimage_isClosed_of_isClosed closed isClosed_singleton)
    let U := interior (Sᶜ ∪ C)
    have localConst (y) (hy : y ∈ D) (member : y ∈ C) : y ∈ U := by
      have value : J k y = J k x := member.2.2
      have good : y ∈ regular J S := by
        by_contra bad
        exact nonzero (value.symm.trans (exceptional y hy bad k hk))
      obtain ⟨M,hM⟩ := mem_iUnion.mp good
      obtain ⟨r,positive,uniform⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hM)
      have tail (z) (hz : z ∈ S ∩ ball y r) : TailZero J M z :=
        (uniform hz.2).resolve_left (not_not.mpr hz.1)
      have equal := constantTail (convex.inter (convex_ball y r)) inter_subset_left
        derivatives ⟨inside hy,mem_ball_self positive⟩ member.1.2 tail
      apply mem_interior_iff_mem_nhds.mpr
      apply Metric.mem_nhds_iff.mpr
      refine ⟨r,positive,fun z near => ?_⟩
      by_cases within : z ∈ S
      · have here : z ∈ S ∩ ball y r := ⟨within,near⟩
        exact Or.inr ⟨⟨within,fun j hj =>
          (equal j (by omega) z here).trans (member.1.2 j hj)⟩,within,
          (equal k le_rfl z here).trans value⟩
      exact Or.inl within
    have cover : D ⊆ U ∪ Cᶜ := fun y hy => or_iff_not_imp_right.mpr
      (fun h => localConst y hy (not_not.mp h))
    have start : x ∈ C := ⟨⟨inside hx,higher⟩,inside hx,rfl⟩
    have outside : a ∉ C := fun ha =>
      nonzero ((show J k a = J k x from ha.2.2).symm.trans (vanishes k hk))
    obtain ⟨z,hz,near,away⟩ := connected U Cᶜ isOpen_interior closedC.isOpen_compl
      cover ⟨x,hx,localConst x hx start⟩ ⟨a,anchor,outside⟩
    exact away ((interior_subset near).resolve_left (not_not.mpr (inside hz)))
  intro t ht
  obtain ⟨M,tail⟩ := pointwise t (inside ht)
  suffices descend : ∀ d k : ℕ, n ≤ k → M ≤ k+d → J k t = 0 from
    fun k hk => descend M k hk (by omega)
  intro d
  induction d with
  | zero => exact fun k _ high => tail k high
  | succ d previous =>
    exact fun k hk high => lower t ht k hk (fun j hj => previous j (by omega) (by omega))

-- Apply part (a) to the closed set of points admitting no
-- neighborhood with a uniform cutoff. Inside one relative ball
-- all such exceptional points have a common cutoff. Propagation
-- fills the intervening regular pieces, contradicting exceptionality.
theorem uniformCutoff (closed : IsClosed S) (convex : Convex ℝ S) (inhabited : S.Nonempty)
    (continuous : ∀ k, ContinuousOn (J k) S)
    (derivatives : ∀ k t, t ∈ S → HasDerivWithinAt (J k) (J (k+1) t) S t)
    (pointwise : ∀ t ∈ S, ∃ N, TailZero J N t) :
    ∃ n, ∀ t ∈ S, TailZero J n t := by
  have regularity (x) (hx : x ∈ S) : x ∈ regular J S := by
    by_contra bad
    let K := S ∩ (regular J S)ᶜ
    have closedK : IsClosed K :=
      closed.inter (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
    let F := fun n => {y : K | TailZero J n y}
    have closedF (n) : IsClosed (F n) := by
      have equality : F n = (Subtype.val : K → ℝ) ⁻¹' (S ∩ {t | TailZero J n t}) := by
        ext t
        exact ⟨fun h => ⟨t.property.1,h⟩,fun h => h.2⟩
      rw [equality]
      exact (tailClosed closed continuous n).preimage continuous_subtype_val
    obtain ⟨n,y,r,positive,bound⟩ := p045_l13 closedK.isComplete.completeSpace_coe
      ⟨⟨x,hx,bad⟩⟩ F closedF (fun y => pointwise y y.property.1)
    let D := S ∩ ball y.val r
    have all := propagate closed convex continuous derivatives pointwise
      (convex.inter (convex_ball y.val r)).isPreconnected inter_subset_left
      ⟨y.val,⟨y.property.1,mem_ball_self positive⟩,show TailZero J n y.val from
        bound (mem_ball_self positive)⟩
      (fun t ht outside => bound (show (⟨t,ht.1,outside⟩ : K) ∈ ball y r from ht.2))
    apply y.property.2
    apply mem_iUnion.mpr
    refine ⟨n,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,positive,?_⟩)⟩
    intro t near
    by_cases member : t ∈ S
    · exact Or.inr (all t ⟨member,near⟩)
    exact Or.inl member
  obtain ⟨a,ha⟩ := inhabited
  obtain ⟨n,tail⟩ := pointwise a ha
  exact ⟨n,propagate closed convex continuous derivatives pointwise convex.isPreconnected
    (Subset.refl S) ⟨a,ha,tail⟩ (fun t ht bad => (bad (regularity t ht)).elim)⟩

end VanishingDerivatives

open scoped ContDiff
open VanishingDerivatives

theorem p045_l14 {a b : ℝ} {f : ℝ → ℝ} (ab : a < b)
    (smooth : ContDiffOn ℝ ∞ f (Icc a b))
    (pointwise : ∀ x ∈ Icc a b, ∃ n : ℕ, ∀ m > n, iteratedDerivWithin m f (Icc a b) x = 0) :
    ∃ n : ℕ, ∀ x ∈ Icc a b, ∀ m ≥ n, iteratedDerivWithin m f (Icc a b) x = 0 := by
  let J := fun k => iteratedDerivWithin k f (Icc a b)
  have differentiable (k : ℕ) : DifferentiableOn ℝ (J k) (Icc a b) :=
    (contDiffOn_infty.mp smooth (k+1)).differentiableOn_iteratedDerivWithin
      (by exact_mod_cast k.lt_succ_self) (uniqueDiffOn_Icc ab)
  apply uniformCutoff isClosed_Icc (convex_Icc a b) (nonempty_Icc.mpr ab.le)
    (fun k => (differentiable k).continuousOn)
  · intro k x hx
    unfold J
    rw [iteratedDerivWithin_succ]
    exact (differentiable k x hx).hasDerivWithinAt
  intro x hx
  obtain ⟨n,tail⟩ := pointwise x hx
  exact ⟨n+1,fun m hm => tail m hm⟩

-- The uniform cutoff makes the Taylor remainder identically zero.
theorem exercise_9_5_2_b {a b : ℝ} {f : ℝ → ℝ}
    (smooth : ContDiffOn ℝ ∞ f (Icc a b))
    (pointwise : ∀ x ∈ Icc a b, ∃ n : ℕ, ∀ m > n, iteratedDerivWithin m f (Icc a b) x = 0) :
    ∃ P : Polynomial ℝ, ∀ x ∈ Icc a b, f x = P.eval x := by
  rcases lt_or_ge a b with ab | reversed
  · obtain ⟨n,uniform⟩ := p045_l14 ab smooth pointwise
    let P : Polynomial ℝ := ∑ k ∈ Finset.range (n+1),
      Polynomial.C ((k.factorial : ℝ)⁻¹ * iteratedDerivWithin k f (Icc a b) a) *
        (Polynomial.X - Polynomial.C a)^k
    refine ⟨P,fun x hx => ?_⟩
    have finite : ContDiffOn ℝ (n+1) f (Icc a b) := by
      exact_mod_cast contDiffOn_infty.mp smooth (n+1)
    have bound := taylor_mean_remainder_bound (C := 0) (n := n) ab.le finite hx
      (fun y hy => by rw [uniform y hy (n+1) n.le_succ,norm_zero])
    have exactTaylor : f x = taylorWithinEval f n (Icc a b) a x := by
      apply sub_eq_zero.mp
      simpa using bound
    rw [exactTaylor,taylor_within_apply]
    simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨Polynomial.C (f a),fun x hx => ?_⟩
  rw [le_antisymm (hx.2.trans reversed) hx.1,Polynomial.eval_C]

abbrev UniformDerivativeCutoff := @p045_l14
abbrev SmoothFunctionIsPolynomial := @exercise_9_5_2_b
end
end Zorich.MathematicalAnalysis2.Chapter09
