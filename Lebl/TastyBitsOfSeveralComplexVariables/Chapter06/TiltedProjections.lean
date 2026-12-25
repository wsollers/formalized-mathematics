import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.CriticalProjection
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 VectorSheets SimultaneousPreparation
open scoped Topology

variable {n k : ℕ} {X : Set (Space n)}

namespace VectorSheets.Frame
variable (A : Frame X 0 k)

/-- Vary the projection along a pencil. Eliminate the point coordinates
with the parameter as base. Each coordinate of the central fiber
satisfies a monic polynomial uniformly for all small parameters. -/
lemma nearbyIsolated (a : EquationsAt 0 X) (center : 0 ∈ X) (P : Space n →L[ℂ] Space k) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ z in 𝓝 (0 : Space n), z ∈ X →
      A.baseMap z = t • P z → z = 0 := by
  classical
  let H (u : Space 1 × Space n) := A.baseMap u.2 - u.1 0 • P u.2
  let Y := {u : Space 1 × Space n | u.2 ∈ X ∧ H u = 0}
  have d : Differentiable ℂ H := by unfold H; fun_prop
  have zero : Subvariety univ {u | H u = 0} :=
    eqns isOpen_univ (subset_univ _) (fun i u => H u i)
      (fun i => (differentiable_apply i |>.comp d).differentiableOn)
      fun _ _ => funext_iff
  have y : EquationsAt 0 Y := meet_equations
    (SimultaneousPreparation.pull (f := Prod.snd) a differentiable_snd) (zero.2.2 _ trivial)
  have o : 0 ∈ Y := ⟨center,by simp [H]⟩
  have iso : ∀ᶠ z in 𝓝 (0 : Space n), ((0:Space 1),z) ∈ Y → z = 0 := by
    have finite := LineLift.finiteFiber A (A.π 0) A.originInRegion.1
    filter_upwards [LineLift.avoidsFiber finite,A.cylinder.1.eventually_mem A.originInRegion] with z j m
    intro h
    apply j ⟨h.1,m⟩
    rw [A.proj,A.proj,map_zero]
    simpa [H] using h.2
  choose V r Q _ poly root using fun i : Fin n =>
    scalarPolynomial y o iso (fun z => z i) (differentiable_apply i) rfl
  have vanishing := eventually_all.mpr root
  have base := eventually_all.mpr fun i => (poly i).1.eventually_mem (poly i).2.1
  let constant (t : ℂ) : Space 1 := fun _ => t
  have lim : Tendsto constant (𝓝 0) (𝓝 0) := (show Continuous constant by unfold constant;fun_prop).tendsto 0
  have pair : Tendsto (fun t => (constant t,(0:Space n))) (𝓝 0) (𝓝 0) :=
    lim.prodMk_nhds tendsto_const_nhds
  filter_upwards [lim.eventually base,pair.eventually vanishing.eventually_nhds] with t inside near
  let K := {z : Space n | ∀ i, z i ∈ (Q i (constant t)).roots.toFinset}
  have finite : K.Finite := Set.Finite.pi' fun i => (Q i (constant t)).roots.toFinset.finite_toSet
  -- The finite product of root sets has no accumulation at zero.
  have isolated : ∀ᶠ z in 𝓝 (0 : Space n), z ∈ K → z = 0 := by
    filter_upwards [((finite.sdiff (t := {0})).isClosed.isOpen_compl.eventually_mem
      (show (0:Space n) ∈ (K \ {0})ᶜ by simp))] with z h m
    by_contra bad
    exact h ⟨m,bad⟩
  have vert : Tendsto (fun z : Space n => (constant t,z)) (𝓝 0) (𝓝 (constant t,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [vert.eventually near,isolated] with z eq unique
  intro h j
  apply unique
  intro i
  have m : (constant t,z) ∈ Y := ⟨h,sub_eq_zero.mpr j⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
    ((poly i).2.2.1 _ (inside i)).1.ne_zero).mpr (eq i m))

/-- Keep the complementary coordinates fixed. The tilted central
fiber stays isolated, so the simultaneous preparation still applies. -/
lemma nearbyFrame (a : EquationsAt 0 X) (center : 0 ∈ X) (P : Space n →L[ℂ] Space k) :
    ∀ᶠ t : ℂ in 𝓝 0, ∃ B : Frame X 0 k, B.baseMap = A.baseMap - t • P := by
  let H (t : ℂ) := A.L.symm.toContinuousLinearMap - t •
    P.prod (0 : Space n →L[ℂ] Space (n-k))
  have c : Continuous H := by unfold H; fun_prop
  have invertible : H 0 ∈ range (ContinuousLinearEquiv.toContinuousLinearMap :
      (Space n ≃L[ℂ] Space k × Space (n-k)) → _) := ⟨A.L.symm,by ext x <;> simp [H]⟩
  filter_upwards [A.nearbyIsolated a center P,c.continuousAt.eventually
    (ContinuousLinearEquiv.isOpen.eventually_mem invertible)] with t iso eq
  obtain ⟨E,he⟩ := eq
  let L := E.symm
  have fst (z) : (E z).1 = A.baseMap z - t • P z := by
    change (E.toContinuousLinearMap z).1 = _
    rw [he]
    rfl
  have narrow : ∀ᶠ u in 𝓝 0, (0 : Space n) + L (0,u) ∈ X → u = 0 := by
    have lim : Tendsto (fun u => L (0,u)) (𝓝 0) (𝓝 0) := by
      simpa [Prod.mk_zero_zero] using
        (show Continuous (fun u => L (0,u)) by fun_prop).tendsto 0
    filter_upwards [lim.eventually iso] with u i
    intro m
    rw [zero_add] at m
    have eq : E (L (0,u)) = (0,u) := E.apply_symm_apply _
    have v := i m (sub_eq_zero.mp ((fst _).symm.trans (congrArg Prod.fst eq)))
    rw [v,map_zero] at eq
    exact congrArg Prod.snd eq.symm
  -- The nearby chart dimension and density come from the original
  -- cylinder. Shrink the tilted box inside it before lifting.
  have dense : (0:Space n) ∈ closure {q | GraphAt X q k} := by
    apply closure_mono _ (A.dense A.U subset_closure 0 center A.originInRegion)
    exact fun _ j => j.1
  have prep : EquationsAt 0 {y | (0 : Space n) + L y ∈ X} :=
    SimultaneousPreparation.pull (f := fun y => 0 + L y) (by simpa using a) (by fun_prop)
  have small : ∀ᶠ y in 𝓝 0, 0 + L y ∈ A.region A.U :=
    (show Continuous (fun y => 0 + L y) by fun_prop).continuousAt.eventually
      (A.cylinder.1.eventually_mem (by simpa using A.originInRegion))
  obtain ⟨s,r,d,Q,data,inside⟩ := commonBox L dense prep center narrow small
  let B : Frame X 0 k := ⟨L,s,r,d,Q,data,fun y j => A.equations (inside y j),
    fun _ v _ j m => denseLift data (fun y h => (A.equations (inside y h)).1)
      (fun y h => (A.equations (inside y h)).2) v j m⟩
  exact ⟨B,ContinuousLinearMap.ext fun z => fst z⟩

/-- For each choice of k free coordinates, retain k+1 distinct
small tilts toward that coordinate projection. -/
lemma pencils (a : EquationsAt 0 X) (center : 0 ∈ X) :
    ∃ (B : (Fin k ↪ Fin n) → Fin (k+1) → Frame X 0 k)
      (t : (Fin k ↪ Fin n) → Fin (k+1) → ℂ), ∀ i, Function.Injective (t i) ∧
      ∀ j, (B i j).baseMap = A.baseMap - t i j • axes i := by
  classical
  let S (i : Fin k ↪ Fin n) :=
    {t : ℂ | ∃ B : Frame X 0 k, B.baseMap = A.baseMap - t • axes i}
  have large (i) : (S i).Infinite := infinite_of_mem_nhds 0 (A.nearbyFrame a center (axes i))
  let e (i) := Set.Infinite.natEmbedding (S i) (large i)
  let t (i) (j : Fin (k+1)) := (e i j.val).val
  have existsB (i j) : ∃ B : Frame X 0 k, B.baseMap = A.baseMap - t i j • axes i :=
    (e i j.val).property
  choose B eq using existsB
  exact ⟨B,t,fun i => ⟨Subtype.val_injective.comp ((e i).injective.comp Fin.val_injective),eq i⟩⟩

end VectorSheets.Frame

namespace TiltedProjections

/-- A k-dimensional endomorphism has at most k distinct eigenvalues. -/
lemma invertibleShift (D : Space k →L[ℂ] Space k)
    {t : Fin (k+1) → ℂ} (distinct : Function.Injective t) :
    ∃ j, Function.Injective (D - t j • ContinuousLinearMap.id ℂ (Space k)) := by
  by_contra! fail
  have eigen (j) : ∃ v, Module.End.HasEigenvector D.toLinearMap (t j) v := by
    let M := D - t j • ContinuousLinearMap.id ℂ (Space k)
    obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp (fail j)
    have h : M (x-y) = 0 := by rw [map_sub,show M x = M y from eq,sub_self]
    exact ⟨x-y,Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h),sub_ne_zero.mpr ne⟩
  choose v good using eigen
  have independent := Module.End.eigenvectors_linearIndependent' D.toLinearMap t distinct v good
  have card := independent.fintype_card_le_finrank
  simp [Space,p013_l04] at card

/-- Every regular chart is unramified for at least one of the
chosen projections. On the graph the tilt subtracts a scalar
multiple of the identity from the original derivative. -/
lemma detects (A : Frame X 0 k) {B : (Fin k ↪ Fin n) → Fin (k+1) → Frame X 0 k}
    {t : (Fin k ↪ Fin n) → Fin (k+1) → ℂ}
    (tilts : ∀ i, Function.Injective (t i) ∧
      ∀ j, (B i j).baseMap = A.baseMap - t i j • axes i)
    {q} (chart : GraphAt X q k) : ∃ i j, q ∉ (B i j).critical := by
  obtain ⟨_,i,g,near,left⟩ := chart
  let x := axes i q
  have d : DifferentiableAt ℂ g x := near.self_of_nhds.1
  let D := A.baseMap.comp (fderiv ℂ g x)
  obtain ⟨j,inj⟩ := invertibleShift D (tilts i).1
  let f (y) := A.baseMap (g y) - t i j • y
  have deriv : HasFDerivAt f (D - t i j • ContinuousLinearMap.id ℂ (Space k)) x :=
    (A.baseMap.hasFDerivAt.comp x d.hasFDerivAt).sub
      ((hasFDerivAt_id (𝕜 := ℂ) x).const_smul (t i j))
  obtain ⟨V,sub,op,m⟩ := _root_.mem_nhds_iff.mp near
  have df : DifferentiableOn ℂ f V := fun y h =>
    ((A.baseMap.differentiableAt.comp y (sub h).1).sub
      ((differentiableAt_id (𝕜 := ℂ) (x := y)).const_smul (t i j))).differentiableWithinAt
  obtain ⟨G,inverse,_⟩ := local_inverse op df m deriv inj
  have recover : ∀ᶠ z in 𝓝 q, z ∈ X → g (G ((B i j).π z)) = z := by
    filter_upwards [left,(axes i).continuous.continuousAt.eventually inverse] with z h u
    intro onX
    have eq : (B i j).π z = f (axes i z) := by
      rw [(B i j).proj,(tilts i).2 j]
      unfold f
      rw [h onX]
      rfl
    rw [eq,u,h onX]
  refine ⟨i,j,fun bad => bad.2 ⟨_,recover,?_⟩⟩
  intro z hz y hy same
  exact (hz.2 hz.1).symm.trans ((congrArg (g ∘ G) same).trans (hy.2 hy.1))

/-- A finite intersection of analytic germs is analytic. -/
lemma allEquations {ι : Type} [Finite ι] {p : Space n}
    {Y : ι → Set (Space n)} (h : ∀ i, EquationsAt p (Y i)) :
    EquationsAt p {z | ∀ i, z ∈ Y i} := by
  choose U F op hit d eq using h
  refine ⟨⋂ i, U i, ⋃ i, F i, isOpen_iInter_of_finite op, mem_iInter.mpr hit,?_,?_⟩
  · intro f m
    obtain ⟨i,t⟩ := mem_iUnion.mp m
    exact (d i f t).mono (iInter_subset _ i)
  intro z j
  constructor
  · intro all f m
    obtain ⟨i,t⟩ := mem_iUnion.mp m
    exact (eq i z (mem_iInter.mp j i)).mp (all i) f t
  exact fun all i => (eq i z (mem_iInter.mp j i)).mpr fun f v => all f (mem_iUnion.mpr ⟨i,v⟩)

/-- At the origin take the common zero set of all the selected
Jacobian systems on X. One of the chosen projections detects
any regular point in a small common neighborhood. -/
lemma atOrigin (a : EquationsAt 0 X) (center : 0 ∈ X) (irr : ¬ ReducibleGerm X 0) :
    EquationsAt 0 (Sing X) := by
  classical
  obtain ⟨k,V,Y,_,m,_,variety,pureY,_,same⟩ :=
    irreducibleRepresentative a center irr univ_mem
  obtain ⟨A⟩ := prepare (k := k) ⟨V,Y,m,variety,same,pureY⟩ center
  obtain ⟨B,t,tilts⟩ := A.pencils a center
  have property (i j) := theorem_6_5_11_projection a center irr (B i j)
  have analytic (i j) : EquationsAt 0 (B i j).critical :=
    (property i j).1.2.2 _ (B i j).originInRegion
  apply LocalElimination.changeSet (meet_equations a
    (allEquations fun i => allEquations (analytic i)))
  have around : ∀ᶠ z in 𝓝 (0 : Space n), ∀ i j, z ∈ (B i j).region (B i j).U :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (B i j).cylinder.1.eventually_mem (B i j).originInRegion
  filter_upwards [around,A.cylinder.1.eventually_mem A.originInRegion] with z near inside
  constructor
  · rintro ⟨j,all⟩
    refine ⟨j,fun reg => ?_⟩
    obtain ⟨i,l,off⟩ := detects A tilts ((A.equations inside).2 reg)
    exact off (all i l)
  rintro ⟨j,bad⟩
  refine ⟨j,fun i l => ?_⟩
  by_contra off
  exact bad ⟨k,(property i l).2 z ⟨j,near i l⟩ off⟩

end TiltedProjections

/-- Theorem 6.5.11, p. 187, at an irreducible germ. Translate to
the origin and intersect the critical loci of finitely many tilted
projections. No irreducibility of the nearby germs is required. -/
theorem theorem_6_5_11_irreducible {p : Space n} (a : EquationsAt p X) (member : p ∈ X)
    (irr : ¬ ReducibleGerm X p) : EquationsAt p (Sing X) := by
  let T := Equiv.addLeft p
  have c : T 0 = p := add_zero _
  have back : T.symm p = 0 := by rw [← c,T.symm_apply_apply]
  have d : Differentiable ℂ T := by change Differentiable ℂ (fun z => p+z);fun_prop
  have e : Differentiable ℂ T.symm := by change Differentiable ℂ (fun z => -p+z);fun_prop
  have l : Tendsto T (𝓝 0) (𝓝 p) := by simpa only [c] using d.continuous.tendsto 0
  have r : Tendsto T.symm (𝓝 p) (𝓝 0) := by simpa only [back] using e.continuous.tendsto p
  have atZero : EquationsAt 0 (T ⁻¹' X) := LocalElimination.pull (by rwa [c]) d
  have prime : ¬ ReducibleGerm (T ⁻¹' X) 0 := by
    rintro ⟨_,Y,Z,h,g,eq,first,second⟩
    apply irr
    refine ⟨a,T.symm ⁻¹' Y,T.symm ⁻¹' Z,LocalElimination.pull (by rwa [back]) e,
      LocalElimination.pull (by rwa [back]) e,?_,?_,?_⟩
    · filter_upwards [r.eventually eq] with z j
      change (T (T.symm z) ∈ X) = (T.symm z ∈ Y ∪ Z) at j
      rw [T.apply_symm_apply] at j
      exact j
    · intro h
      apply first
      filter_upwards [l.eventually h] with z j
      simpa using j
    intro h
    apply second
    filter_upwards [l.eventually h] with z j
    simpa using j
  have data := TiltedProjections.atOrigin atZero (show T 0 ∈ X by rwa [c]) prime
  have eq : T.symm ⁻¹' Sing (T ⁻¹' X) = Sing X := by
    ext z
    have iff : T.symm z ∈ Reg (T ⁻¹' X) ↔ z ∈ Reg X := by
      constructor
      · rintro ⟨k,h⟩
        exact ⟨k,by simpa using LineLift.chart T.symm e d h⟩
      rintro ⟨k,h⟩
      exact ⟨k,LineLift.chart T d e h⟩
    simp [Sing,p185_l15,iff]
  rw [← eq]
  exact LocalElimination.pull (by rwa [back]) e

abbrev SingularEquationsAtIrreducibleGerm := @theorem_6_5_11_irreducible

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
