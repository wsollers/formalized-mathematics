import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GenericProjection
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SingularDimension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Metric ProjectionFrame JointDiscriminant
open scoped Topology

namespace BasisProjections
variable {n : ℕ} {p : Space (n+1)} {U X T : Set (Space (n+1))}

/-- A chart of maximal possible dimension in a thin subset would
agree with the ambient analytic germ on some patch. -/
lemma dropDimension {M : Set (Space (n+1))} {k : ℕ}
    (analytic : ∀ z ∈ T, EquationsAt z T) (bound : ∀ z l, GraphAt T z l → l ≤ k)
    (sub : M ⊆ T) (thin : M ⊆ closure (T \ M)) :
    ∀ z l, GraphAt M z l → l < k := by
  intro z l chart
  by_contra! large
  have agree := SingularDimension.agreement (analytic z (sub chart.1)) chart
    (Eventually.of_forall fun _ i => sub i)
    (Eventually.of_forall fun x j graph => (bound x j graph).trans large)
  obtain ⟨x,member,same⟩ := agree.exists
  obtain ⟨y,eq,mem,off⟩ := mem_closure_iff_nhds.mp (thin member) _ same
  exact off (Eq.mpr eq mem)

lemma cutEquation {V : Set (Space (n+1))} {g : Space (n+1) → ℂ} {z}
    (analytic : EquationsAt z T) (op : IsOpen V) (inside : z ∈ V)
    (d : ∀ y ∈ V, DifferentiableAt ℂ g y) :
    EquationsAt z {y ∈ T | y ∈ V ∧ g y = 0} := by
  obtain ⟨W,F,o,m,hol,cut⟩ := analytic
  refine ⟨W ∩ V,insert g F,o.inter op,⟨m,inside⟩,?_,?_⟩
  · intro h j
    rcases j with rfl | i
    · exact fun _ i => (d _ i.2).differentiableWithinAt
    exact (hol h i).mono inter_subset_left
  intro y j
  simp only [mem_setOf_eq,cut y j.1,and_iff_right j.2,Set.forall_mem_insert]
  exact and_comm

/-- Starting with the span H of directions already chosen, cut the
remaining regular points by one more discriminant. The span gains a
dimension and the bound on dimensions of the remaining charts drops by one. -/
lemma selectBasis {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zero : f p = 0) (ne : ¬ f =ᶠ[𝓝 p] 0) (same : X =ᶠ[𝓝 p] {z | f z = 0})
    (pure : PureDimension X n) (origin : p ∈ closure (Reg X))
    (k : ℕ) (H : Submodule ℂ (Space (n+1))) (size : Module.finrank ℂ H + k = n+1)
    (regular : ∀ z ∈ T, GraphAt X z n) (analytic : ∀ z ∈ T, EquationsAt z T)
    (bound : ∀ z l, GraphAt T z l → l < k) :
    ∃ (v : Fin k → Space (n+1)) (G : Fin k → Space (n+1) → ℂ),
      H ⊔ Submodule.span ℂ (range v) = ⊤ ∧
      (∀ i, ∃ V ∈ 𝓝 p, test V X (G i) ∧ ProjectionAlong p V X (G i) (v i) ∧ ¬ (G i =ᶠ[𝓝 p] 0)) ∧
      ∀ᶠ z in 𝓝 p, z ∈ T → ∃ i, G i z ≠ 0 := by
  induction k generalizing H T with
  | zero =>
    have top : H = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [Space,p013_l04] using size)
    refine ⟨Fin.elim0,Fin.elim0,by rw [top,top_sup_eq],fun i => Fin.elim0 i,?_⟩
    refine Eventually.of_forall fun z m => ?_
    obtain ⟨x,l,chart⟩ := closure_nonempty_iff.mp
      (show (closure (Reg T)).Nonempty from ⟨z,regular_accumulates (analytic _ m) m⟩)
    exact False.elim (Nat.not_lt_zero l (bound x l chart))
  | succ k ih =>
    have proper : H ≠ ⊤ := by
      intro h
      rw [h] at size
      simp [Space,p013_l04] at size
    obtain ⟨W,g,u,near,indep,valid,proj,nz,dense⟩ :=
      chooseDirection df zero ne same H proper pure origin regular
    obtain ⟨V,inc,o,b⟩ := _root_.mem_nhds_iff.mp near
    let M := {z ∈ T | z ∈ V ∧ g z = 0}
    have thin : M ⊆ closure (T \ M) := by
      intro z j
      refine closure_mono ?_ (dense z j.1 (inc j.2.1))
      exact fun y m => ⟨m.1,fun i => m.2 i.2.2⟩
    have lower : ∀ z l, GraphAt M z l → l < k :=
      dropDimension analytic (fun z l t => Nat.le_of_lt_succ (bound z l t))
        (fun _ m => m.1) thin
    have eqn : ∀ z ∈ M, EquationsAt z M := fun z j =>
      cutEquation (analytic _ j.1) o j.2.1 (fun _ i => (valid _ (inc i)).1)
    obtain ⟨v,G,span,cert,detect⟩ := ih (H ⊔ Submodule.span ℂ {u})
      (by rw [Submodule.finrank_sup_span_singleton indep]; omega)
      (T := M) (fun z j => regular z j.1) eqn lower
    refine ⟨Fin.cons u v,Fin.cons g G,?_,?_,?_⟩
    · rw [Fin.range_cons,Submodule.span_insert,← sup_assoc]
      exact span
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨W,near,valid,proj,nz⟩
      simpa using cert j
    filter_upwards [o.eventually_mem b,detect] with z i t
    intro j
    by_cases hit : g z = 0
    · obtain ⟨l,m⟩ := t ⟨j,i,hit⟩
      exact ⟨l.succ,by simpa using m⟩
    exact ⟨0,hit⟩

/-- The discriminant is constant along lines parallel to its direction.
Its vanishing records exactly the drop in the number of distinct
intersections in the corresponding preparation disc. -/
def Directional (p : Space (n+1)) (V X : Set (Space (n+1)))
    (g : Space (n+1) → ℂ) (v : Space (n+1)) :=
  DifferentiableOn ℂ g V ∧ ¬ (g =ᶠ[𝓝 p] 0) ∧
  (∀ z ∈ V, ∀ t : ℂ, z + t • v ∈ V → g (z + t • v) = g z) ∧
  ∃ (τ : Space (n+1) →L[ℂ] ℂ) (r : ℝ) (k : ℕ), τ v = 1 ∧ 0 < r ∧
    ∀ z ∈ V, τ (z-p) ∈ ball 0 r ∧
      let Z := {t ∈ ball (0:ℂ) r | z + (t - τ (z-p)) • v ∈ X}
      Z.Finite ∧ (g z ≠ 0 → Z.ncard = k) ∧ (g z = 0 → Z.ncard < k)

lemma directional {V W : Set (Space (n+1))} {v : Space (n+1)} {g : Space (n+1) → ℂ}
    (sub : V ⊆ W) (valid : test W X g) (projection : ProjectionAlong p W X g v)
    (nz : ¬ (g =ᶠ[𝓝 p] 0)) : Directional p V X g v := by
  obtain ⟨L,e,U,k,P,s,r,Δ,rfl,sp,rp,poly,discr,cut,hit⟩ := projection
  let τ := (ContinuousLinearMap.snd ℂ (Space n) ℂ).comp L.symm.toContinuousLinearMap
  have atLine (z : Space (n+1)) (t : ℂ) :
      coords p L (z + t • L (-e,1)) = coords p L z + t • (-e,1) := by
    rw [coords,add_sub_right_comm,map_add,map_smul,L.symm_apply_apply]
    rfl
  refine ⟨fun z i => (valid z (sub i)).1.differentiableWithinAt,nz,?_,τ,r,k,
    by simp [τ],rp,?_⟩
  · intro z i t j
    rw [(hit _ (sub j)).2.2,(hit _ (sub i)).2.2,atLine]
    simp [offset,add_smul,add_assoc,add_comm,add_left_comm]
  intro z i
  obtain ⟨inside,height,value⟩ := hit z (sub i)
  refine ⟨height,?_⟩
  let x := offset e (coords p L z)
  have pos (t : ℂ) :
      affine p L (point x t,t) = z + (t - τ (z-p)) • L (-e,1) := by
    apply (show Function.Injective (coords p L) from fun _ _ eq =>
      by simpa using congrArg (affine p L) eq)
    rw [toCoords,atLine]
    change _ = coords p L z + (t - (coords p L z).2) • (-e,1)
    apply Prod.ext
    · simp [x,offset,sub_smul];abel
    · simp
  have eq : {t ∈ ball (0:ℂ) r | z + (t - τ (z-p)) • L (-e,1) ∈ X} =
      p176_l46 (ball 0 r) (fun t => sample P (x,t)) := by
    ext t
    simp only [mem_setOf_eq,p176_l46]
    rw [← pos]
    exact and_congr_right fun j => (cut _ inside _ j).2
  change _ ∧ _ ∧ _
  rw [eq,value]
  exact discr.2.2 _ inside

end BasisProjections
open BasisProjections

/-- A single basis of projection directions suffices on the hypersurface.
Each direction uses its own prepared disc and linear height function,
as in the separate-cylinder proof of Theorem 6.6.5. -/
theorem p192_l25_frame {n : ℕ} {U X : Set (Space (n+1))} {p : Space (n+1)}
    (analytic : Subvariety U X) (pure : PureDimension X n) (member : p ∈ X) :
    ∃ (B : Module.Basis (Fin (n+1)) ℂ (Space (n+1))) (G : Fin (n+1) → Space (n+1) → ℂ)
      (V : Set (Space (n+1))), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      (∀ i, Directional p V X (G i) (B i) ∧ ProjectionAlong p V X (G i) (B i)) ∧
      ∀ z ∈ V, z ∈ Sing X ↔ z ∈ X ∧ ∀ i, G i z = 0 := by
  have hp := analytic.2.1 member
  obtain ⟨f,df,same,_⟩ := theorem_6_6_1
    (show PureGerm p X n from ⟨U,X,hp,analytic,EventuallyEq.rfl,pure⟩)
  have nonzero : ¬ f =ᶠ[𝓝 p] 0 := by
    intro zero
    have inside : X ∈ 𝓝 p := by
      filter_upwards [same,zero] with z hz h
      exact Eq.mpr hz h
    have chart := interior_chart inside
    exact Nat.succ_ne_self n (exercise_6_5_6 chart (pure p ⟨_,chart⟩))
  have acc := regular_accumulates (analytic.2.2 _ hp) member
  have agree (z) (j : z ∈ Reg X) : X =ᶠ[𝓝 z] Reg X := by
    filter_upwards [p185_l17 (pure z j)] with y h
    exact propext ⟨fun i => ⟨n,h i⟩,fun ⟨_,g⟩ => g.1⟩
  have eqn (z) (j : z ∈ Reg X) : EquationsAt z (Reg X) :=
    LocalElimination.changeSet (analytic.2.2 z (analytic.2.1 (pure z j).1))
      ((agree z j).mono fun _ e => iff_of_eq e)
  have bound (z l) (chart : GraphAt (Reg X) z l) : l < n+1 :=
    Nat.lt_succ_of_le (chart_dimension_le (graph_germ (agree z chart.1).symm chart)
      (pure z chart.1))
  obtain ⟨v,G,span,cert,detect⟩ := selectBasis df (Eq.mp same.self_of_nhds member)
    nonzero same pure acc (n+1) ⊥ (by simp) pure eqn bound
  rw [bot_sup_eq] at span
  have li : LinearIndependent ℂ v := linearIndependent_of_top_le_span_of_card_eq_finrank
    span.ge (by simp [Space,p013_l04])
  let B := Module.Basis.mk li span.ge
  choose W near valid proj nontrivial using cert
  obtain ⟨V,sub,o,b⟩ := _root_.mem_nhds_iff.mp
    ((analytic.1.eventually_mem hp).and (detect.and (eventually_all.mpr fun i =>
      eventually_mem_set.mpr (near i))))
  have inc (i) : V ⊆ W i := fun _ j => (sub j).2.2 i
  refine ⟨B,G,V,o,b,fun _ i => (sub i).1,?_,?_⟩
  · intro i
    have e : B i = v i := by simp [B]
    rw [e]
    exact ⟨directional (inc i) (valid i) (proj i) (nontrivial i),(proj i).restrict (inc i)⟩
  intro z j
  refine ⟨fun sing => ⟨sing.1,fun i => (valid i z (inc i j)).2 sing⟩,?_⟩
  rintro ⟨mem,zeros⟩
  refine ⟨mem,fun reg => ?_⟩
  obtain ⟨i,nz⟩ := (sub j).2.1 reg
  exact nz (zeros i)

abbrev OneProjectionPerBasisVector := @p192_l25_frame
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
