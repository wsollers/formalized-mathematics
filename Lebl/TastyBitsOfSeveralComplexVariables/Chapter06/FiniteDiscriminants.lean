import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SingularHypersurface

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Metric
open scoped Topology

namespace ProjectionFrame
section
variable {n k : ℕ} {V Y : Set (Space k)} {p : Space k}

/-- Vanishing as a germ for each parameter a priori gives a different
neighborhood for each one. Baire gives a common radius on some parameter
patch, and the identity principle propagates it to the whole domain. -/
lemma uniformTests {D : Set (Space n)} (domain : Chapter00.Domain D)
    (near : V ∈ 𝓝 p) (f : Space n → Space k → ℂ)
    (hol : ∀ z ∈ V, DifferentiableOn ℂ (fun e => f e z) D)
    (van : ∀ e ∈ D, ∀ᶠ z in 𝓝 p, z ∈ Y → f e z = 0) :
    ∀ᶠ z in 𝓝 p, z ∈ Y → ∀ e ∈ D, f e z = 0 := by
  letI : BaireSpace D := domain.1.baireSpace
  letI : Nonempty D := domain.2.nonempty.to_subtype
  let W (j : ℕ) := ball p (1 / (j+1 : ℝ))
  let K (j : ℕ) := {e : D | ∀ z ∈ V, z ∈ W j → z ∈ Y → f e z = 0}
  have closed (j) : IsClosed (K j) := by
    simp only [K,setOf_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
    exact continuousOn_iff_continuous_restrict.mp (hol z m).continuousOn
  have cover : ⋃ j, K j = univ := by
    apply eq_univ_of_forall
    intro e
    obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (van e e.property)
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt pos
    exact mem_iUnion.mpr ⟨j,fun _ _ w => sub (ball_subset_ball hj.le w)⟩
  obtain ⟨j,c,patch⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨B,nb,inside⟩ := (mem_nhds_subtype _ _ _).mp (mem_interior_iff_mem_nhds.mp patch)
  filter_upwards [near,ball_mem_nhds p (show 0 < 1/(j+1 : ℝ) by positivity)] with z v w
  intro member e i
  refine p025_l23 domain (of_joint domain.1 (hol z v))
    (of_joint domain.1 (differentiableOn_const 0)) c.property ?_ i
  filter_upwards [nb,domain.1.eventually_mem c.property] with t b d
  exact inside (show (⟨t,d⟩ : D) ∈ Subtype.val ⁻¹' B from b) z v w member

/-- Select a finite subfamily of the given equations, without replacing
them by arbitrary generators of the radical ideal. -/
lemma selectFinite {D : Set (Space n)} (domain : Chapter00.Domain D)
    (near : V ∈ 𝓝 p) (f : Space n → Space k → ℂ)
    (hol : ∀ z ∈ V, DifferentiableOn ℂ (fun e => f e z) D)
    (vertical : ∀ e ∈ D, ∀ z ∈ V, DifferentiableAt ℂ (f e) z) :
    ∃ E : Finset D, ∀ᶠ z in 𝓝 p, (∀ e ∈ E, f e z = 0) → ∀ e ∈ D, f e z = 0 := by
  classical
  letI := theorem_6_4_1 p
  have df (e : D) : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (f e) z :=
    (eventually_mem_set.mpr near).mono (vertical e e.property)
  let a (e : D) := germ p (f e) (df e)
  obtain ⟨S,sub,span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := O p) (range a)).mp (IsNoetherian.noetherian _)
  choose pick eq using fun i : S => sub i.property
  let E := Finset.univ.image pick
  let Z := {z | ∀ e ∈ E, f e z = 0}
  have contained : Ideal.span (range a) ≤ VanishingIdeal p Z := by
    rw [show Ideal.span (range a) = Ideal.span (S : Set (O p)) from span]
    apply Ideal.span_le.mpr
    intro x i
    rw [← show a (pick ⟨x,i⟩) = x from eq ⟨x,i⟩]
    exact mem_van.mpr (Eventually.of_forall fun _ h => h _ (Finset.mem_image_of_mem pick
      (Finset.mem_univ (⟨x,i⟩ : S))))
  have van (e) (i : e ∈ D) : ∀ᶠ z in 𝓝 p, z ∈ Z → f e z = 0 :=
    mem_van.mp (contained (Ideal.subset_span (mem_range_self (f := a) ⟨e,i⟩)))
  exact ⟨E,uniformTests domain near f hol van⟩

end

variable {n : ℕ} {p : Space (n+1)} {Y : Set (Space (n+1))}

lemma shrinkTest {W V : Set (Space (n+1))} {g : Space (n+1) → ℂ}
    (test : IsProjectionTest p W Y g) (sub : V ⊆ W) : IsProjectionTest p V Y g := by
  obtain ⟨L,e,U,k,P,s,r,Δ,sp,rp,eqn,discr,valid,hit⟩ := test
  exact ⟨L,e,U,k,P,s,r,Δ,sp,rp,eqn,discr,valid,fun z j => hit z (sub j)⟩

lemma finiteFamily {U : Set (Space (n+1))} (analytic : Subvariety U Y)
    (pure : PureDimension Y n) (hp : p ∈ U) (member : p ∈ Y) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ F : Finset (Space (n+1) → ℂ),
      (∀ g ∈ F, test V Y g ∧ IsProjectionTest p V Y g) ∧
      ∀ z ∈ V, z ∈ Sing Y ↔ z ∈ Y ∧ ∀ g ∈ F, g z = 0 := by
  classical
  obtain ⟨f,df,same,_⟩ := theorem_6_6_1
    (show PureGerm p Y n from ⟨U,Y,hp,analytic,EventuallyEq.rfl,pure⟩)
  have nonzero : ¬ f =ᶠ[𝓝 p] 0 := by
    intro zero
    have inside : Y ∈ 𝓝 p := by
      filter_upwards [same,zero] with z hz h
      exact Eq.mpr hz h
    have chart := interior_chart inside
    exact Nat.succ_ne_self n (exercise_6_5_6 chart (pure p ⟨_,chart⟩))
  obtain ⟨S,span,order⟩ := frame df (Eq.mp same.self_of_nhds member) nonzero
  choose L dir goodL using fun v : S => order v v.property
  choose W near D G domain hol tests detect using fun v => testFamily df same (goodL v)
  -- Finite selection is made independently within each preparation frame.
  choose E enough using fun v => selectFinite (domain v) (near v) (G v) (hol v)
    (fun e m z j => ((tests v e m).1 z j).1)
  obtain ⟨V,sub,o,b⟩ := _root_.mem_nhds_iff.mp ((analytic.1.eventually_mem hp).and
    (eventually_all.mpr fun v => (eventually_mem_set.mpr (near v)).and (enough v)))
  -- Take the union over the finite spanning family.
  let output (i : Σ v, ↥(E v)) := G i.1 i.2.val
  let F := Finset.univ.image output
  have valid (g) (m : g ∈ F) : test V Y g ∧ IsProjectionTest p V Y g := by
    obtain ⟨⟨v,e⟩,_,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨t,proj⟩ := tests v e.val e.val.property
    have inc : V ⊆ W v := fun _ i => ((sub i).2 v).1
    exact ⟨fun z i => t z (inc i),shrinkTest proj inc⟩
  refine ⟨V,o,b,fun _ i => (sub i).1,F,valid,?_⟩
  intro z i
  refine ⟨fun sing => ⟨sing.1,fun g m => ((valid g m).1 z i).2 sing⟩,?_⟩
  rintro ⟨mem,zero⟩
  refine ⟨mem,?_⟩
  intro regular
  obtain ⟨h,dh,ne⟩ := normal (pure z regular)
  obtain ⟨v,hv,trans⟩ := transverse span ne
  let j : S := ⟨v,hv⟩
  obtain ⟨inFrame,all⟩ := (sub i).2 j
  obtain ⟨e,m,nz⟩ := detect j z inFrame mem h dh (by rw [dir]; exact trans)
  apply nz
  apply all _ e m
  intro l hl
  let a : Σ v, ↥(E v) := ⟨j,⟨l,hl⟩⟩
  exact zero (output a) (Finset.mem_image_of_mem output (Finset.mem_univ a))

end ProjectionFrame
open ProjectionFrame

/-- The finite statements on p. 192. Finitely many germs generate the
vanishing ideal. Finitely many projection discriminants also suffice
set-theoretically on Y. These two families can differ. -/
theorem p192_l25_finite {n : ℕ} {p : Space (n+1)} {U Y : Set (Space (n+1))}
    (analytic : Subvariety U Y) (pure : PureDimension Y n) (member : p ∈ Y) :
    (∃ k, ∃ A : Presentation p (VanishingIdeal p (Sing Y)) (Fin k),
      PresentedZeros A =ᶠ[𝓝 p] Sing Y) ∧
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ F : Finset (Space (n+1) → ℂ),
      (∀ g ∈ F, test V Y g ∧ IsProjectionTest p V Y g) ∧
      ∀ z ∈ V, z ∈ Sing Y ↔ z ∈ Y ∧ ∀ g ∈ F, g z = 0 := by
  have hp := analytic.2.1 member
  exact ⟨exercise_6_5_3 ((theorem_6_6_5 analytic pure).1.2.2 p hp),
    finiteFamily analytic pure hp member⟩

abbrev FiniteProjectionDiscriminants := @p192_l25_finite
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
