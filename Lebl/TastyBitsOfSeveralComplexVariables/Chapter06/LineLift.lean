import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.CurveComponents
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LocalParametrization

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace LineLift
variable {n k : ℕ} {U X Y : Set (Space n)} {q : Space n}

open VectorSheets SimultaneousPreparation

variable (A : Frame X 0 k)

lemma finiteFiber (x : Space k) (j : x ∈ A.U) : (A.fiber (A.over A.U) x).Finite := by
  apply ((A.data.finite x j).image (fun t => A.decode (x,t))).subset
  rintro z ⟨⟨m,t⟩,rfl⟩
  exact ⟨(A.encode z).2,⟨t.2,show A.decode (A.encode z) ∈ X by rwa [A.left]⟩,A.left z⟩

/-- At any point in the box the vertical fiber is locally isolated.
Reapply the projection argument in an arbitrary smaller neighborhood,
retaining the same linear frame. -/
lemma openProjection (member : q ∈ A.over A.U)
    {W : Set (Space n)} (nb : W ∈ 𝓝 q) :
    ∀ᶠ x in 𝓝 (A.π q), ∃ z ∈ A.over A.U, z ∈ W ∧ A.π z = x := by
  have near := avoidsFiber (finiteFiber A _ member.2.1)
  let Z := A.over A.U
  have a := A.variety.2.2 q member.2
  have dense : q ∈ closure {z | GraphAt Z z k} := by
    apply closure_mono _ (regular_accumulates a member)
    rintro z ⟨l,g⟩
    have same : Z =ᶠ[𝓝 z] X := (A.cylinder.1.eventually_mem g.1.2).mono
      fun _ i => propext (and_iff_left i)
    exact graph_germ same.symm ((A.equations g.1.2).2 ⟨l,graph_germ same g⟩)
  let L := A.L
  have prep : EquationsAt 0 {y | q + L y ∈ Z} := SimultaneousPreparation.pull
    (f := fun y => q + L y) (by simpa using a) (by fun_prop)
  have sum (y) : A.π (q + L y) = A.π q + y.1 := by simp [Frame.π,Frame.encode,L]
  have lim : Tendsto (fun y => q + L y) (𝓝 0) (𝓝 q) := by
    simpa using (show Continuous (fun y => q + L y) by fun_prop).tendsto 0
  have iso : ∀ᶠ t in 𝓝 0, q + L (0,t) ∈ Z → t = 0 := by
    have vert : Tendsto (fun t : Space (n-k) => ((0:Space k),t)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [vert.eventually (lim.eventually near)] with t h
    intro i
    have e : q + L (0,t) = q := h i (by rw [sum,add_zero])
    have z : (0,t) = (0:Space k × Space (n-k)) :=
      L.injective (by rw [map_zero];exact add_left_cancel (e.trans (add_zero q).symm))
    exact congrArg Prod.snd z
  obtain ⟨s,r,d,P,b,small⟩ := commonBox L dense prep member iso
    (Q := fun y => q + L y ∈ W) (lim nb)
  filter_upwards [ball_mem_nhds (A.π q) b.basePositive] with x j
  have base : x - A.π q ∈ ball 0 s := by rwa [mem_ball_zero_iff,← dist_eq_norm]
  obtain ⟨t,i,h⟩ := b.onto _ base
  exact ⟨_,h,small (_,t) ⟨base,i⟩,by rw [sum,add_sub_cancel]⟩

/-- Normalize one nonzero coordinate to one. At the center we can
choose any line. -/
lemma direction (pos : 0 < k) (x : Space k) :
    ∃ (v : Space k) (i : Fin k), v i = 1 ∧ x = x i • v := by
  by_cases zero : x = 0
  · exact ⟨fun _ => 1,⟨0,pos⟩,rfl,by simp [zero]⟩
  obtain ⟨i,ne⟩ := Function.ne_iff.mp zero
  change x i ≠ 0 at ne
  exact ⟨(x i)⁻¹ • x,i,inv_mul_cancel₀ ne,(smul_inv_smul₀ ne x).symm⟩

variable {v : Space k} {i : Fin k}

def line (v : Space k) (i : Fin k) :=
  {z ∈ A.over A.U | A.π z = A.π z i • v}

lemma lineAnalytic (v : Space k) (i : Fin k) :
    Subvariety (A.region A.U) (line A v i) := by
  have cut : Subvariety univ {z | A.π z = A.π z i • v} := by
    refine eqns isOpen_univ (subset_univ _) (fun j z => A.π z j - A.π z i * v j) ?_ ?_
    · intro j
      exact (((differentiable_apply j).comp A.dp).sub
        (((differentiable_apply i).comp A.dp).mul_const _)).differentiableOn
    intro z _
    exact (funext_iff).trans (forall_congr' fun _ => sub_eq_zero.symm)
  exact ⟨A.cylinder.1,fun _ h => h.1.2,fun p j =>
    meet_equations (A.variety.2.2 p j) (cut.2.2 p (mem_univ p))⟩

lemma lineAccumulates (axis : v i = 1) (m : q ∈ line A v i) :
    ¬ ∀ᶠ z in 𝓝 q, z ∈ line A v i → z = q := by
  intro iso
  let W := {z | z ∈ line A v i → z = q}
  have near := openProjection A m.1 (W := W) iso
  have lim : Tendsto (fun t : ℂ => t • v) (𝓝 (A.π q i)) (𝓝 (A.π q)) := by
    rw [m.2] -- replace the limit by its line coordinates
    simpa [Pi.smul_apply,axis] using
      (show Continuous (fun t : ℂ => t • v) by fun_prop).tendsto (A.π q i)
  obtain ⟨t,diff,z,member,h,eq⟩ := (eventually_mem_nhdsWithin.and
    ((lim.eventually near).filter_mono (nhdsWithin_le_nhds (s := {A.π q i}ᶜ)))).exists
  have c : A.π z i = t := by rw [eq,Pi.smul_apply,axis,smul_eq_mul,mul_one]
  have same := h ⟨member,by rw [c,eq]⟩
  exact diff (c.symm.trans (congrArg (fun z => A.π z i) same))

lemma scalarFiber (sub : Y ⊆ line A v i) (m : q ∈ Y) :
    {z ∈ Y | A.π z i = A.π q i}.Finite := by
  apply (finiteFiber A _ (sub m).1.2.1).subset
  rintro z ⟨j,e⟩
  exact ⟨(sub j).1,((sub j).2.trans (by rw [e])).trans (sub m).2.symm⟩

/-- The minimum on the component is attained over a compact base ball.
Since the scalar coordinate is finite, the minimum must be zero. -/
lemma reachesOrigin (sub : Y ⊆ line A v i) (m : q ∈ Y)
    (a : Subvariety (A.region A.U) Y) (pureY : PureDimension Y 1) :
    (0:Space n) ∈ Y := by
  let f (z) := A.π z i
  have hol : Differentiable ℂ f := by
    exact (show Differentiable ℂ (fun z : Space k => z i) from differentiable_apply i).comp A.dp
  let K := closedBall (0:Space k) ‖A.π q‖
  have small : K ⊆ A.U := closedBall_subset_ball (mem_ball_zero_iff.mp (sub m).1.2.1)
  -- It suffices to minimize on the compact part above the closed
  -- ball of radius ‖π q‖, since q itself belongs to that part.
  have compact := A.properProjection.2.2 K small (isCompact_closedBall _ _)
  let S := (A.over A.U ∩ A.π ⁻¹' K) ∩ closure Y
  have ne : S.Nonempty := ⟨q,⟨(sub m).1,mem_closedBall_zero_iff.mpr le_rfl⟩,subset_closure m⟩
  obtain ⟨z,j,least⟩ := (compact.inter_right isClosed_closure).exists_isMinOn ne
    hol.continuous.norm.continuousOn
  have hit := p183_l15 a ⟨j.1.1.2,j.2⟩
  have bound (y) (h : y ∈ Y) : ‖f z‖ ≤ ‖f y‖ := by
    by_cases le : ‖f y‖ ≤ ‖f q‖
    · have b : A.π y ∈ K := by
        rw [show K = closedBall (0:Space k) ‖A.π q‖ from rfl,mem_closedBall_zero_iff,
          (sub h).2,(sub m).2,norm_smul,norm_smul]
        exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
      exact least (show y ∈ S from ⟨⟨(sub h).1,b⟩,subset_closure h⟩)
    exact le_trans (least (show q ∈ S from
      ⟨⟨(sub m).1,mem_closedBall_zero_iff.mpr le_rfl⟩,subset_closure m⟩)) (le_of_not_ge le)
  have zero := minimum (a.2.2 z j.1.1.2) hit pureY hol (fun _ m => scalarFiber A sub m) bound
  have base : A.π z = 0 := (sub hit).2.trans (by rw [show A.π z i = 0 from zero,zero_smul])
  have root : 0 + A.L (0,(A.encode z).2) ∈ X := by
    rw [← base]
    change A.decode (A.encode z) ∈ X
    rw [A.left]
    exact j.1.1.1
  have height := A.data.central _ j.1.1.2.2 root
  have eq : z = 0 := by
    have enc : A.encode z = 0 := Prod.ext base height
    rw [← A.left z, enc]
    simp [Frame.decode]
  exact eq ▸ hit

lemma join (pos : 0 < k) (m : q ∈ A.over A.U) :
    ∃ Y ⊆ A.over A.U, Subvariety (A.region A.U) Y ∧ (0:Space n) ∈ Y ∧ q ∈ Y ∧
      IsConnected (Reg Y) ∧ PureDimension Y 1 := by
  obtain ⟨v,i,axis,onLine⟩ := direction pos (A.π q)
  obtain ⟨Y,sub,a,hit,conn,z,⟨l,g⟩,same⟩ :=
    component (lineAnalytic A v i) (show q ∈ line A v i from ⟨m,onLine⟩)
  have lower := positiveDimension g (lineAccumulates A axis g.1)
  have hol : Differentiable ℂ (fun z => A.π z i) :=
    (show Differentiable ℂ (fun y : Space k => y i) from differentiable_apply i).comp A.dp
  have atZ := graph_germ same.symm g
  have upper := atMostOne atZ hol (scalarFiber A sub atZ.1)
  obtain ⟨d,pureY⟩ := exercise_6_5_9 conn
  have e : d = 1 := (exercise_6_5_6 (pureY z ⟨l,atZ⟩) atZ).trans (le_antisymm upper lower)
  subst d
  exact ⟨Y,fun _ h => (sub h).1,a,reachesOrigin A sub hit a pureY,hit,conn,pureY⟩

variable (T : Space n ≃ Space n) (d : Differentiable ℂ T) (e : Differentiable ℂ T.symm)

include d e in
lemma chart {l : ℕ} (g : GraphAt X q l) : GraphAt (T ⁻¹' X) (T.symm q) l := by
  apply SingularDimension.transport (G := T) (F := T.symm)
    (.of_forall fun y => ⟨e y,T.apply_symm_apply y⟩)
    (.of_forall fun z => ⟨d z,T.symm_apply_apply z⟩)
  have eq : T.symm ⁻¹' (T ⁻¹' X) = X := by ext z; simp
  rwa [eq]

include d e in
lemma dimension (dim : LocalDimension X q k) : LocalDimension (T ⁻¹' X) (T.symm q) k := by
  refine ⟨by simpa using dim.1,?_,?_⟩
  · have imp : T.symm '' {p | GraphAt X p k} ⊆ {p | GraphAt (T ⁻¹' X) p k} := by
      rintro _ ⟨y,h,rfl⟩
      exact chart T d e h
    exact closure_mono imp (image_closure_subset_closure_image e.continuous
      (mem_image_of_mem T.symm dim.2.1))
  intro l h
  have imp : T '' {p | GraphAt (T ⁻¹' X) p l} ⊆ {p | GraphAt X p l} := by
    rintro _ ⟨y,b,rfl⟩
    exact SingularDimension.transport (.of_forall fun z => ⟨d z,T.symm_apply_apply z⟩)
      (.of_forall fun z => ⟨e z,T.apply_symm_apply z⟩) b
  apply dim.2.2
  apply closure_mono imp
  exact image_closure_subset_closure_image d.continuous ⟨_,h,T.apply_symm_apply q⟩

include d in
lemma variety (a : Subvariety U X) : Subvariety (T ⁻¹' U) (T ⁻¹' X) :=
  ⟨a.1.preimage d.continuous,preimage_mono a.2.1,fun _ m => LocalElimination.pull (a.2.2 _ m) d⟩

include d e in
lemma transport (conn : IsConnected (Reg X)) (pureX : PureDimension X 1) :
    IsConnected (Reg (T ⁻¹' X)) ∧ PureDimension (T ⁻¹' X) 1 := by
  have eq : Reg (T ⁻¹' X) = T.symm '' Reg X := by
    ext z
    constructor
    · rintro ⟨l,g⟩
      exact ⟨T z,⟨l,SingularDimension.transport (.of_forall fun y => ⟨d y,T.symm_apply_apply y⟩)
        (.of_forall fun y => ⟨e y,T.apply_symm_apply y⟩) g⟩,T.symm_apply_apply z⟩
    rintro ⟨y,⟨l,g⟩,rfl⟩
    exact ⟨l,chart T d e g⟩
  refine ⟨by rw [eq]; exact conn.image _ e.continuous.continuousOn,?_⟩
  intro z j
  rw [eq] at j
  obtain ⟨y,h,rfl⟩ := j
  exact chart T d e (pureX _ h)

end LineLift

/-- Exercise 6.7.7. In one parametrization neighborhood, each target
lies on an irreducible curve through the center. The representative
is closed relative to that neighborhood. -/
theorem exercise_6_7_7 {n k : ℕ} {X : Set (Space n)} {p : Space n}
    (analytic : EquationsAt p X) (dim : LocalDimension X p k) (large : 1 < k)
    (irreducible : ¬ ReducibleGerm X p) :
    ∃ U Z, p ∈ U ∧ Subvariety U Z ∧ U ∩ closure Z = Z ∧ Z =ᶠ[𝓝 p] X ∧
      ∀ q ∈ Z, ∃ Y ⊂ Z, Subvariety U Y ∧ ¬ GloballyReducible U Y ∧
        GlobalDimension Y 1 ∧ PureDimension Y 1 ∧ p ∈ Y ∧ q ∈ Y := by
  let T := Equiv.addRight p
  have d : Differentiable ℂ T := by change Differentiable ℂ (fun x => x+p); fun_prop
  have e : Differentiable ℂ T.symm := by change Differentiable ℂ (fun x => x-p); fun_prop
  have center : T 0 = p := zero_add _
  have origin : T.symm p = 0 := T.symm_apply_eq.mpr center.symm
  have a : EquationsAt 0 (T ⁻¹' X) := LocalElimination.pull (by rwa [center]) d
  have localDim := LineLift.dimension T d e dim
  rw [origin] at localDim
  have prime := Normalization.carry T d e center (exercise_6_7_1_forward analytic dim.1 irreducible)
  -- Choose the frame once, before choosing the target. Its proper
  -- projection and isolated central fiber are used in reachesOrigin.
  obtain ⟨A,_,_⟩ := theorem_6_7_4_corrected a localDim ((exercise_6_7_1 a localDim.1).mpr prime)
  let U := T.symm ⁻¹' A.region A.U
  let Z := T.symm ⁻¹' A.over A.U
  have member : p ∈ U := (show T.symm p ∈ A.region A.U by rw [origin];exact A.originInRegion)
  have subvar : Subvariety U Z := LineLift.variety T.symm e A.variety
  have closed : U ∩ closure Z = Z :=
    Subset.antisymm (fun _ j => p183_l15 subvar j) (subset_inter subvar.2.1 subset_closure)
  have agree : Z =ᶠ[𝓝 p] X := by
    filter_upwards [subvar.1.eventually_mem member] with z j
    change ((T (T.symm z) ∈ X ∧ z ∈ U) = (z ∈ X))
    rw [T.apply_symm_apply,propext (and_iff_left j)]
  refine ⟨U,Z,member,subvar,closed,agree,?_⟩
  intro q hq
  obtain ⟨C,inside,b,atZero,atTarget,conn,pureC⟩ :=
    LineLift.join A (Nat.zero_lt_of_lt large) (show T.symm q ∈ A.over A.U from hq)
  let Y := T.symm ⁻¹' C
  obtain ⟨connected,pureY⟩ := LineLift.transport T.symm e d conn pureC
  have strict : Y ⊂ Z := by
    refine ⟨preimage_mono inside,?_⟩
    intro sub
    have eq : Y = Z := Subset.antisymm (preimage_mono inside) sub
    have ld : LocalDimension Y p k := (p186_l37 ((EventuallyEq.of_eq eq).trans agree)).mpr dim
    obtain ⟨z,g⟩ := closure_nonempty_iff.mp
      (show (closure {z | GraphAt Y z k}).Nonempty from ⟨p,ld.2.1⟩)
    exact large.ne (exercise_6_5_6 (pureY z ⟨k,g⟩) g)
  have size : GlobalDimension Y 1 := by
    obtain ⟨z,j⟩ := connected.nonempty
    refine ⟨⟨z,pureY _ j⟩,?_⟩
    rintro l ⟨y,g⟩
    exact chart_dimension_le g (pureY y ⟨l,g⟩)
  exact ⟨Y,strict,LineLift.variety T.symm e b,exercise_6_7_3_connected connected,
    size,pureY,show T.symm p ∈ C by rwa [origin],atTarget⟩
abbrev IrreducibleCurveThroughTwoPoints := @exercise_6_7_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
