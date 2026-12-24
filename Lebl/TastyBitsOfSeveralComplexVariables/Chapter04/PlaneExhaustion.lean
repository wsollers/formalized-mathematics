import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Runge
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Area
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.BallExhaustion

/-!
# The first Dolbeault group of a plane domain

Exercise 4.4.19, p. 145. For the degree-one exhaustion proof of
Theorem 4.4.5 use the area solution on bounded open sets and Runge
approximation in place of Taylor polynomials. The stages exclude a
thin collar of the complement as well as the outside of a large disc.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Filter Function Metric
open scoped Topology ContDiff

namespace PlaneExhaustion
open AppendixB AppendixB.Runge
variable {U V : Set ℂ} {k : ℕ}

-- The k-th stage has outer radius k+1 and collar width 1/(k+1).
def radius (k : ℕ) : ℝ := k + 1

lemma positive (k) : 0 < radius k := by unfold radius; positivity

def stage (U : Set ℂ) (k : ℕ) :=
  {z : ℂ | ‖z‖ < radius k ∧ (radius k)⁻¹ < infDist z Uᶜ}

lemma opened (U : Set ℂ) (k) : IsOpen (stage U k) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_infDist_pt _))

lemma bounded (U : Set ℂ) (k) : Bornology.IsBounded (stage U k) :=
  (isBounded_ball (x := (0 : ℂ)) (r := radius k)).subset
    (fun _ hz => mem_ball_zero_iff.mpr hz.1)

lemma inside (U : Set ℂ) (k) : stage U k ⊆ U := by
  intro z hz
  by_contra outside
  have zero := infDist_le_dist_of_mem (x := z) (show z ∈ Uᶜ from outside)
  rw [dist_self] at zero
  exact (inv_pos.mpr (positive k)).not_ge (hz.2.le.trans zero)

lemma nested (U : Set ℂ) (k) : closure (stage U k) ⊆ stage U (k+1) := by
  have larger : radius k < radius (k+1) := by simp [radius]
  have bounds : closure (stage U k) ⊆
      {z : ℂ | ‖z‖ ≤ radius k ∧ (radius k)⁻¹ ≤ infDist z Uᶜ} :=
    closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.le⟩)
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_infDist_pt _)))
  intro z hz
  exact ⟨(bounds hz).1.trans_lt larger,
    (inv_strictAnti₀ (positive k) larger).trans_le (bounds hz).2⟩

lemma covers (o : IsOpen U) (nonempty : Uᶜ.Nonempty) : ⋃ k, stage U k = U := by
  refine Subset.antisymm (iUnion_subset (inside U)) ?_
  intro z hz
  have pos : 0 < infDist z Uᶜ := (o.isClosed_compl.notMem_iff_infDist_pos nonempty).mp
    (not_not.mpr hz)
  obtain ⟨k,large⟩ := exists_nat_gt (max ‖z‖ (infDist z Uᶜ)⁻¹)
  have lt : max ‖z‖ (infDist z Uᶜ)⁻¹ < radius k :=
    large.trans (lt_add_one _)
  exact mem_iUnion.mpr ⟨k,(max_lt_iff.mp lt).1,
    (inv_lt_comm₀ (positive k) pos).mpr (max_lt_iff.mp lt).2⟩

section
open OnePoint

def outside (U : Set ℂ) : Set RiemannSphere := ((fun z : ℂ => (z : RiemannSphere)) '' U)ᶜ

lemma finite_outside {z : ℂ} (hz : z ∉ U) : (z : RiemannSphere) ∈ outside U := by
  rintro ⟨x,hx,e⟩
  exact hz (coe_injective e ▸ hx)

-- Every point beyond the outer circle can be joined to infinity
-- in the spherical complement by the outward ray.
lemma ray {z : ℂ} (large : radius k ≤ ‖z‖) :
    (∞ : RiemannSphere) ∈ connectedComponentIn (outside (stage U k)) ↑z := by
  let γ : ℝ → RiemannSphere := fun t => ↑(t • z)
  have connected : IsPreconnected (γ '' Ici 1) := isPreconnected_Ici.image γ
    (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
  have away : closure (γ '' Ici 1) ⊆ outside (stage U k) := by
    refine closure_minimal ?_ (OnePoint.isOpenMap_coe _ (opened U k)).isClosed_compl
    rintro _ ⟨t,ht,rfl⟩
    apply finite_outside
    intro member
    have lower : ‖z‖ ≤ ‖t • z‖ := by
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans ht)]
      exact le_mul_of_one_le_left (norm_nonneg _) ht
    exact member.1.not_ge (large.trans lower)
  have limit : Tendsto (fun t : ℝ => t • z) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_smul] using tendsto_norm_atTop_atTop.atTop_mul_const
      ((positive k).trans_le large)
  have first : (z : RiemannSphere) ∈ γ '' Ici 1 := ⟨1,mem_Ici.mpr le_rfl,by simp [γ]⟩
  apply connected.closure.subset_connectedComponentIn (subset_closure first) away
  apply mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp limit)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact ⟨t,ht,rfl⟩

-- At the inner boundary a closed disc around a nearest point of
-- the complement joins the given point to a permitted finite pole.
lemma hits (o : IsOpen U) (nonempty : Uᶜ.Nonempty) (k : ℕ)
    (p : RiemannSphere) (hp : p ∈ outside (stage U k)) :
    (connectedComponentIn (outside (stage U k)) p ∩ outside U).Nonempty := by
  induction p using OnePoint.rec with
  | infty => exact ⟨∞,mem_connectedComponentIn hp,infty_notMem_image_coe⟩
  | coe z =>
    by_cases small : ‖z‖ < radius k
    · have near : infDist z Uᶜ ≤ (radius k)⁻¹ :=
        le_of_not_gt fun h => hp ⟨z,⟨small,h⟩,rfl⟩
      obtain ⟨b,hb,distEq⟩ := o.isClosed_compl.exists_infDist_eq_dist nonempty z
      let D := closedBall b (radius k)⁻¹
      have joined : IsPreconnected ((fun x : ℂ => (x : RiemannSphere)) '' D) :=
        (convex_closedBall b _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have away : ((fun x : ℂ => (x : RiemannSphere)) '' D) ⊆ outside (stage U k) := by
        rintro _ ⟨x,hx,rfl⟩
        exact finite_outside fun h => h.2.not_ge ((infDist_le_dist_of_mem hb).trans hx)
      have point : z ∈ D := mem_closedBall.mpr (distEq ▸ near)
      refine ⟨↑b,joined.subset_connectedComponentIn ⟨z,point,rfl⟩ away ?_,finite_outside hb⟩
      exact ⟨b,mem_closedBall_self (inv_pos.mpr (positive k)).le,rfl⟩
    exact ⟨∞,ray (not_lt.mp small),infty_notMem_image_coe⟩

lemma rational_hol {R : ℂ → ℂ} (poles : RationalWithPoles (outside U) R) :
    DifferentiableOn ℂ R U := by
  induction poles with
  | constant => exact differentiableOn_const _
  | variableTerm => exact differentiableOn_id
  | fraction b hb =>
    exact ((differentiableOn_const b).sub differentiableOn_id).inv
      (fun z hz => sub_ne_zero.mpr fun e =>
        hb ⟨z,hz,congrArg (fun w : ℂ => (w : RiemannSphere)) e.symm⟩)
  | add _ _ left right => exact left.add right
  | mul _ _ left right => exact left.mul right

end

-- Area integrals and Runge use ℂ. Columns are indexed by Fin 1.
def point (z : ℂ) : Space 1 := fun _ => z
def plane (U : Set ℂ) := {x : Space 1 | x 0 ∈ U}

lemma recover (x : Space 1) : point (x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

lemma approximate (o : IsOpen U) (nonempty : Uᶜ.Nonempty) (k : ℕ)
    (f : Space 1 → ℂ) (hol : DifferentiableOn ℂ f (plane (stage U (k+1))))
    (ε : ℝ) (pos : 0 < ε) :
    ∃ g, DifferentiableOn ℂ g (plane U) ∧ ∀ z ∈ plane (stage U k), ‖f z - g z‖ < ε := by
  have permitted : outside U ⊆ outside (stage U (k+1)) :=
    compl_subset_compl.mpr (image_mono (inside U _))
  have pull : DifferentiableOn ℂ (f ∘ point) (stage U (k+1)) :=
    hol.comp (by unfold point; fun_prop) (fun _ hz => hz)
  obtain ⟨R,poles,error⟩ := theorem_B_30 (opened U (k+1)) permitted (hits o nonempty _)
    pull pos (bounded U k).isCompact_closure (nested U k)
  refine ⟨fun z => R (z 0), (rational_hol poles).comp
    (show DifferentiableOn ℂ (fun z : Space 1 => z 0) (plane U) by fun_prop)
    (fun _ hz => hz),fun z hz => ?_⟩
  rw [norm_sub_rev]
  simpa only [comp_apply,recover] using error (z 0) (subset_closure hz)

lemma plane_open (o : IsOpen U) : IsOpen (plane U) := o.preimage (continuous_apply 0)

lemma plane_closure (U : Set ℂ) : closure (plane U) ⊆ plane (closure U) :=
  closure_minimal (fun _ hx => subset_closure hx) (isClosed_closure.preimage (continuous_apply 0))

lemma plane_compact (b : Bornology.IsBounded U) : IsCompact (closure (plane U)) := by
  have compact : IsCompact (point '' closure U) :=
    b.isCompact_closure.image (by unfold point; fun_prop)
  exact compact.of_isClosed_subset isClosed_closure
    (fun x hx => ⟨x 0,plane_closure U hx,recover x⟩)

-- Lemma 4.4.6 takes data on a neighborhood of the closure, which
-- is why we use two consecutive stages in the area integral.
lemma solve_one (o : IsOpen U) (b : Bornology.IsBounded U) (v : IsOpen V)
    (sub : closure U ⊆ V) {a : Column 1} (cl : Cycle (plane V) 1 a) :
    Boundary (plane U) 1 a := by
  let g := a {0} ∘ point
  have smooth : ContDiffOn ℝ ∞ g V :=
    (cl.1.1 {0}).comp (show ContDiffOn ℝ ∞ point V by unfold point; fun_prop) (fun _ hx => hx)
  obtain ⟨regularity,solution⟩ := lemma_4_4_6 o b v sub smooth
  let h := fun z : Space 1 => areaTerm U g (z 0)
  have d : ContDiffOn ℝ ∞ h (plane U) :=
    regularity.comp (show ContDiffOn ℝ ∞ (fun z : Space 1 => z 0) (plane U) by fun_prop)
      (fun _ hx => hx)
  let c : Column 1 := fun S => if S = ∅ then h else 0
  have grade : degree (plane U) 0 c := by
    constructor
    · intro S; unfold c; split
      · exact d
      exact contDiffOn_const
    intro S neq
    simp [c,show S ≠ ∅ from fun e => neq (e ▸ rfl),EqOn]
  refine ⟨c,grade,fun S x hx => ?_⟩
  by_cases one : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
    rw [Subsingleton.elim i 0,db_single,bar_slice (der_at (plane_open o) grade hx ∅)]
    have coordinate : slice (c ∅) x 0 = areaTerm U g := by
      funext z
      simp [slice,c,h]
    rw [coordinate,solution hx]
    simp only [g,comp_apply,recover]
  exact ((p138_l40 (plane_open o) grade).2 S one hx).trans
    (cl.1.2 S one (show x ∈ plane V from sub (subset_closure hx))).symm

lemma solve (U : Set ℂ) (k q : ℕ) (a : Column 1)
    (cl : Cycle (plane (stage U (k+1))) (q+1) a) :
    Boundary (plane (stage U k)) (q+1) a := by
  cases q with
  | zero => exact solve_one (opened _ _) (bounded _ _) (opened _ _) (nested U k) cl
  | succ q =>
    -- In one variable all coefficients of barred degree ≥ 2 vanish.
    refine ⟨0,grade_zero,fun S x hx => ?_⟩
    have bound : S.card ≤ 1 := by simpa using S.card_le_univ
    exact (db_zero S).trans (cl.1.2 S (by omega)
      (show x ∈ plane (stage U (k+1)) from nested U k (subset_closure hx))).symm

def exhaustion (o : IsOpen U) (nonempty : Uᶜ.Nonempty) : PrimitiveExhaustion (plane U) where
  stage k := plane (stage U k)
  opened k := plane_open (opened U k)
  compact k := plane_compact (bounded U k)
  nested k := fun _ hx => nested U k (plane_closure _ hx)
  covers := by
    ext x
    rw [mem_iUnion]
    change (∃ k, x 0 ∈ stage U k) ↔ x 0 ∈ U
    rw [← mem_iUnion,covers o nonempty]
  solve := solve U
  approximate := approximate o nonempty

lemma vanishing {U : Set (Space 1)} (o : IsOpen U) :
    Subsingleton (Dolbeault o 0 1) := by
  let V := point ⁻¹' U
  have openedV : IsOpen V := o.preimage (by unfold point; fun_prop)
  have identify : plane V = U := by ext x; simp [V,plane,recover]
  by_cases proper : Vᶜ.Nonempty
  · exact Adapted.vanishing_congr identify ((exhaustion openedV proper).first (plane_open openedV))
  have full : U = univ := by
    rw [← identify]
    exact eq_univ_of_forall fun x => Classical.byContradiction fun hx => proper ⟨x 0,hx⟩
  obtain ⟨_,vanish⟩ := theorem_4_4_5 (p141_l06 (0 : Space 1)) 0 (le_refl 1)
  exact Adapted.vanishing_congr full.symm vanish

end PlaneExhaustion

-- On the whole plane Theorem 4.4.5 already gives the result.
-- For a proper domain use the exhaustion above.
theorem exercise_4_4_19 {U : Set (Space 1)} (domain : Chapter00.p006_l08 U) :
    Subsingleton (Dolbeault domain.1 0 1) :=
  PlaneExhaustion.vanishing domain.1

abbrev FirstDolbeaultVanishingOnPlaneDomains := @exercise_4_4_19

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
