import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Components
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Flags
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.BallExhaustion

/-!
# Primitives near compact holomorphic hulls

For the affine extension assertion on p. 146 we need the forward
direction of Theorem 4.4.2 (p. 139). Lebl omits its proof. This is
a supplied argument by exhaustion, using the two gluing procedures of
pp. 144–145. Each stage contains the holomorphic hull of the preceding
closed stage.

It remains to construct primitives near compact hulls and approximate
holomorphic functions there. For the first task, a minimal compact
obstruction would split into two smaller pieces. The difference of
primitives on their overlap is closed, one degree lower. Induction
reduces the splitting problem to the additive Cousin problem.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
open Chapter01 Chapter02 Set Filter Function Metric Complex
open scoped Topology ContDiff
variable {n q k : ℕ} {U V K W : Set (Space n)} {a b c : Column n} {f : Space n → ℂ}

lemma subsetHull (sub : K ⊆ U) : K ⊆ definition_2_6_1 U K :=
  fun _ hx => ⟨sub hx,fun _ _ _ bound => bound _ hx⟩

-- The analytic inputs required on compact sets.
def Approximation (U : Set (Space n)) := ∀ K, IsCompact K → K ⊆ U →
    ∀ V, IsOpen V → definition_2_6_1 U K ⊆ V →
    ∀ f : Space n → ℂ, DifferentiableOn ℂ f V → ∀ ε : ℝ, 0 < ε →
    ∃ F : Space n → ℂ, DifferentiableOn ℂ F U ∧ ∀ x ∈ K, ‖f x - F x‖ < ε

def LocalSolution (U : Set (Space n)) := ∀ K, IsCompact K → K ⊆ U →
    ∀ V, IsOpen V → definition_2_6_1 U K ⊆ V →
    ∀ (q : ℕ) (a : Column n), Cycle V (q+1) a →
    ∃ T b, IsOpen T ∧ K ⊆ T ∧ primitive T q a b

-- Use the exhaustion argument of pp. 144–145 with the two compact inputs.
theorem reduction (domain : definition_2_1_1 U) (solve : LocalSolution U)
    (approx : Approximation U) (q : ℕ) (pos : 1 ≤ q) :
    Subsingleton (Dolbeault domain.1.1 0 q) := by
  have hull := holomorphic_hulls domain
  have op := domain.1.1
  haveI : LocallyCompactSpace U := op.locallyCompactSpace
  let C := CompactExhaustion.choice U
  let K (j : ℕ) := (Subtype.val : U → Space n) '' C j
  have inside (j) : K j ⊆ U := by rintro x ⟨p,_,rfl⟩; exact p.property
  have compact (j) : IsCompact (K j) := (C.isCompact j).image continuous_subtype_val
  let Good (j : ℕ) (W : Set (Space n)) :=
    IsOpen W ∧ p090_l48 W U ∧ K j ⊆ W
  have step (j) (W) (ok : Good j W) :
      ∃ T, Good (j+1) T ∧ definition_2_6_1 U (closure W) ⊆ T := by
    have valid : p090_l48 (closure W) U := by simpa [p090_l48] using ok.2.1
    obtain ⟨c,s⟩ := hull.2 _ valid
    obtain ⟨L,cl,inL,small⟩ := exists_compact_between (c.union (compact (j+1))) op
      (union_subset s (inside _))
    have smallClosure : closure (interior L) ⊆ L := closure_minimal interior_subset cl.isClosed
    exact ⟨interior L,⟨isOpen_interior,⟨cl.of_isClosed_subset isClosed_closure smallClosure,
      smallClosure.trans small⟩,subset_union_right.trans inL⟩,
      subset_closure.trans (subset_union_left.trans inL)⟩
  obtain ⟨L,cl,inL,small⟩ := exists_compact_between (compact 0) op (inside _)
  have smallClosure : closure (interior L) ⊆ L := closure_minimal interior_subset cl.isClosed
  have first : Good 0 (interior L) := ⟨isOpen_interior,
    ⟨cl.of_isClosed_subset isClosed_closure smallClosure,smallClosure.trans small⟩,inL⟩
  obtain ⟨W,h,bigger⟩ := iterate_sections (P := Good)
    (R := fun _ V T => definition_2_6_1 U (closure V) ⊆ T) ⟨_,first⟩ step
  have covers : ⋃ k, W k = U := by
    refine Subset.antisymm (iUnion_subset fun k => subset_closure.trans (h k).2.1.2) ?_
    intro x hx
    obtain ⟨k,hk⟩ := C.exists_mem_nhds ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨k,(h k).2.2 ⟨⟨x,hx⟩,mem_of_mem_nhds hk,rfl⟩⟩
  have nested (k) := (subsetHull (h k).2.1.2).trans (bigger k)
  have primitives (k j : ℕ) (a : Column n) (closed : Cycle (W (k+1)) (j+1) a) :
      Boundary (W k) (j+1) a := by
    obtain ⟨T,b,_,hit,sol⟩ := solve _ (h k).2.1.1 (h k).2.1.2 _ (h _).1 (bigger k) _ _ closed
    exact ⟨b,restrict_primitive sol (subset_closure.trans hit)⟩
  let exhaustion : PrimitiveExhaustion U := ⟨W,fun k => (h k).1,fun k => (h k).2.1.1,
    nested,covers,primitives,by
      intro k f hol ε positive
      obtain ⟨g,dg,err⟩ := approx _ (h k).2.1.1 (h k).2.1.2 _ (h _).1 (bigger k) f hol ε positive
      exact ⟨g,dg,fun z hz => err z (subset_closure hz)⟩⟩
  exact exhaustion.vanish op 0 pos

/-- A compact set equal to its hull for holomorphic functions on the ambient open set. -/
structure Full (U K : Set (Space n)) : Prop where
  compact : IsCompact K
  sub : K ⊆ U
  saturated : definition_2_6_1 U K ⊆ K

lemma fullHull (domain : definition_2_1_1 U) (compact : IsCompact K) (sub : K ⊆ U) :
    Full U (definition_2_6_1 U K) := by
  have hull := holomorphic_hulls domain
  have rel := hull.2 K (by rw [p090_l48,compact.isClosed.closure_eq]; exact ⟨compact,sub⟩)
  have closed : IsClosed (definition_2_6_1 U K) := by
    apply isClosed_of_closure_subset
    intro x hx
    refine ⟨rel.2 hx,fun f df r small => ?_⟩
    by_contra! bad
    have frequent := mem_closure_iff_frequently.mp hx
    have near := (df.continuousOn.continuousAt (domain.1.1.mem_nhds (rel.2 hx))).norm
    obtain ⟨z,hz,large⟩ := (frequent.and_eventually (near.eventually (lt_mem_nhds bad))).exists
    exact (hz.2 f df r small).not_gt large
  refine ⟨by simpa [closed.closure_eq] using rel.1,fun _ hx => hx.1,fun x hx =>
    ⟨hx.1,fun f df M small => hx.2 f df M (fun _ hz => hz.2 f df M small)⟩⟩

lemma Full.smaller (full : Full U K) {f : Space n → ℂ} (hol : Differentiable ℂ f) :
    Full U (K ∩ {z | ‖f z‖ ≤ 1}) := by
  refine ⟨full.compact.inter_right (isClosed_le hol.continuous.norm continuous_const),
    inter_subset_left.trans full.sub,fun x hx => ⟨full.saturated ⟨hx.1,?_⟩,
    hx.2 f hol.differentiableOn 1 (fun _ h => h.2)⟩⟩
  exact fun g dg M small => hx.2 g dg M (fun y hy => small y hy.1)

lemma Full.larger (full : Full U K) {f : Space n → ℂ} (hol : Differentiable ℂ f)
    (nz : ∀ z, f z ≠ 0) : Full U (K ∩ {z | 1 ≤ ‖f z‖}) := by
  have eq : {z | 1 ≤ ‖f z‖} = {z | ‖(f z)⁻¹‖ ≤ 1} := by
    ext z
    simp [inv_le_one₀ (norm_pos_iff.mpr (nz z))]
  rw [eq]
  exact full.smaller (hol.inv nz)

def NearPrimitive (K : Set (Space n)) (q : ℕ) (a : Column n) :=
  ∃ T b, IsOpen T ∧ K ⊆ T ∧ primitive T q a b

-- If the intersection of a chain has a primitive nearby, compactness
-- puts a member of the chain in the same neighborhood.
lemma minimalObstruction (full : Full U K) (failure : ¬ NearPrimitive K q a) :
    ∃ L ⊆ K, Full U L ∧ ¬ NearPrimitive L q a ∧
      ∀ M, Full U M → M ⊂ L → NearPrimitive M q a := by
  let bad := {L | L ⊆ K ∧ Full U L ∧ ¬ NearPrimitive L q a}
  have lower (C : Set (Set (Space n))) (sub : C ⊆ bad)
      (chain : IsChain (· ⊆ ·) C) (ne : C.Nonempty) :
      ∃ L ∈ bad, ∀ T ∈ C, L ⊆ T := by
    haveI : Nonempty C := ne.to_subtype
    let R (i : C) := i.val
    let L := ⋂ i, R i
    have below (i : C) : L ⊆ R i := iInter_subset R i
    have base : L ⊆ K := (below (Classical.choice ‹Nonempty C›)).trans
      (sub (Classical.choice ‹Nonempty C›).property).1
    have valid (i : C) : Full U (R i) := (sub i.property).2.1
    have closed (i) := (valid i).compact.isClosed
    have closedL : IsClosed L := isClosed_iInter closed
    have sat : definition_2_6_1 U L ⊆ L := by
      intro x hx
      apply mem_iInter.mpr
      intro i
      exact (valid i).saturated ⟨hx.1,fun f df r h => hx.2 f df r fun z hz => h z (below i hz)⟩
    refine ⟨L,⟨base,⟨full.compact.of_isClosed_subset closedL base,base.trans full.sub,sat⟩,?_⟩,
      fun T hT => below ⟨T,hT⟩⟩
    rintro ⟨V,b,op,inside,sol⟩
    have empty : (K \ V) ∩ (⋂ i, R i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => hx.1.2 (inside hx.2)
    have directed : Directed (· ⊇ ·) R := by
      intro i j
      rcases chain.total i.property j.property with ij|ji
      · exact ⟨i,Subset.rfl,ij⟩
      exact ⟨j,ji,Subset.rfl⟩
    obtain ⟨i,disjoint⟩ := (full.compact.diff op).elim_directed_family_closed R closed empty directed
    have good : R i ⊆ V := by
      intro z hz
      by_contra bad
      exact eq_empty_iff_forall_notMem.mp disjoint z ⟨⟨(sub i.property).1 hz,bad⟩,hz⟩
    exact (sub i.property).2.2 ⟨V,b,op,good,sol⟩
  obtain ⟨L,inside,least⟩ := zorn_superset_nonempty bad lower K ⟨Subset.rfl,full,failure⟩
  refine ⟨L,inside,least.1.2.1,least.1.2.2,fun M valid strict => ?_⟩
  by_contra failureM
  exact strict.2 (least.2 ⟨strict.1.trans inside,valid,failureM⟩ strict.1)

lemma atPoint (opened : IsOpen V) (cycle : Cycle V (q+1) a) (x) (hx : x ∈ V) :
    NearPrimitive {x} q a := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp opened x hx
  let R : Radius n := ⟨fun _ => r,fun _ => hr⟩
  let S : Radius n := ⟨fun _ => r/2,fun _ => half_pos hr⟩
  have contained : definition_1_1_1 x R ⊆ V :=
    fun _ hy => sub (mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun i => hy i))
  obtain ⟨b,reg,eq⟩ := lemma_4_4_7 (s := S) (r := R) (fun _ => half_lt_self hr)
    (cycle_restrict cycle contained)
  exact ⟨_,b,box_open x S,singleton_subset_iff.mpr (fun i => mem_ball_self (S.property i)),reg,eq⟩

def lowerHalf (K : Set (Space n)) (f : Space n → ℂ) := K ∩ {z | ‖f z‖ ≤ 1}
def upperHalf (K : Set (Space n)) (f : Space n → ℂ) := K ∩ {z | 1 ≤ ‖f z‖}

-- A nowhere-zero exponential separates two points. Both modulus cuts
-- preserve saturation because the reciprocal is also entire.
lemma halve (opened : IsOpen V) (inside : K ⊆ V) (cycle : Cycle V (q+1) a)
    (failure : ¬ NearPrimitive K q a) :
    ∃ f : Space n → ℂ, Differentiable ℂ f ∧ (∀ x, f x ≠ 0) ∧
      lowerHalf K f ⊂ K ∧ upperHalf K f ⊂ K := by
  have nonempty : K.Nonempty := by
    by_contra! empty
    apply failure
    exact ⟨∅,0,isOpen_empty,empty ▸ Subset.rfl,grade_zero,fun _ _ h => h.elim⟩
  obtain ⟨x,hx⟩ := nonempty
  have existsOther : ∃ y ∈ K, y ≠ x := by
    by_contra! only
    obtain ⟨T,b,op,sub,sol⟩ := atPoint opened cycle x (inside hx)
    exact failure ⟨T,b,op,fun y hy => sub (only y hy),sol⟩
  obtain ⟨y,hy,ne⟩ := existsOther
  obtain ⟨i,neq⟩ := Function.ne_iff.mp ne
  let f (z : Space n) := exp ((z i - x i) / (y i - x i) - 1/2)
  have small : ‖f x‖ < 1 := by simp [f,norm_exp,Real.exp_lt_one_iff]
  have large : 1 < ‖f y‖ := by
    norm_num [f,div_self (sub_ne_zero.mpr neq),norm_exp,Real.one_lt_exp_iff]
  exact ⟨f,by unfold f; fun_prop,fun _ => exp_ne_zero _,
    ⟨inter_subset_left,fun h => large.not_ge (h hy).2⟩,
    ⟨inter_subset_left,fun h => small.not_ge (h hx).2⟩⟩

lemma gluePrimitive (l : IsOpen V) (r : IsOpen W) (left : primitive V q a b)
    (right : primitive W q a c) (same : ∀ S, EqOn (b S) (c S) (V ∩ W)) :
    ∃ d, primitive (V ∪ W) q a d := by
  classical
  let d : Column n := fun S x => if x ∈ V then b S x else c S x
  have first (S) : EqOn (d S) (b S) V := fun _ hx => if_pos hx
  have second (S) : EqOn (d S) (c S) W := by
    intro x hx
    by_cases mem : x ∈ V
    · exact (first S mem).trans (same S ⟨mem,hx⟩)
    exact if_neg mem
  refine ⟨d,degree_local (fun x hx => ?_),fun S x hx => ?_⟩
  · rcases hx with hv|hw
    · exact ⟨V,l.mem_nhds hv,fun T => (left.1.1 T).congr (first T),
        fun T bad => (first T).trans (left.1.2 T bad)⟩
    exact ⟨W,r.mem_nhds hw,fun T => (right.1.1 T).congr (second T),
      fun T bad => (second T).trans (right.1.2 T bad)⟩
  rcases hx with hv|hw
  · exact (db_local (fun T => (first T).eventuallyEq_of_mem (l.mem_nhds hv)) S).trans (left.2 S hv)
  exact (db_local (fun T => (second T).eventuallyEq_of_mem (r.mem_nhds hw)) S).trans (right.2 S hw)

lemma minusCycle (opened : IsOpen V) (sol : primitive V q a b) (cycle : Cycle V q c) :
    primitive V q a (b - c) := by
  refine ⟨graded_sub sol.1 cycle.1,fun T x hx => ?_⟩
  rw [db_sub opened sol.1 cycle.1 T hx,sol.2 T hx,cycle.2 T hx]; simp

def Split (U : Set (Space n)) (q : ℕ) := ∀ K, Full U K →
  ∀ f : Space n → ℂ, Differentiable ℂ f → (∀ x, f x ≠ 0) →
  ∀ V W, IsOpen V → IsOpen W → lowerHalf K f ⊆ V → upperHalf K f ⊆ W →
  ∀ a, Cycle (V ∩ W) q a → ∃ A B b c, IsOpen A ∧ IsOpen B ∧ A ⊆ V ∧ B ⊆ W ∧
    lowerHalf K f ⊆ A ∧ upperHalf K f ⊆ B ∧ Cycle A q b ∧ Cycle B q c ∧
    ∀ T, EqOn ((b - c) T) (a T) (A ∩ B)

lemma onFull (split : Split U q) (full : Full U K) (opened : IsOpen V) (inside : K ⊆ V)
    (cycle : Cycle V (q+1) a) : NearPrimitive K q a := by
  by_contra failure
  obtain ⟨L,sub,valid,missing,least⟩ := minimalObstruction full failure
  obtain ⟨f,hol,nz,left,right⟩ := halve opened (sub.trans inside) cycle missing
  obtain ⟨P,b,po,sl,hb⟩ := least _ (valid.smaller hol) left
  obtain ⟨Q,c,qo,sr,hc⟩ := least _ (valid.larger hol nz) right
  have smaller := restrict_primitive hb (inter_subset_left (t := Q))
  have larger := restrict_primitive hc (inter_subset_right (s := P))
  have defect : Cycle (P ∩ Q) q (b-c) := by
    refine ⟨graded_sub smaller.1 larger.1,fun T x hx => ?_⟩
    rw [db_sub (po.inter qo) smaller.1 larger.1 T hx,smaller.2 T hx,larger.2 T hx,sub_self]
    rfl
  obtain ⟨A,B,g,h,oa,ob,ap,bq,la,rb,sg,sh,eq⟩ :=
    split L valid f hol nz P Q po qo sl sr _ defect
  obtain ⟨d,solution⟩ := gluePrimitive oa ob
    (minusCycle oa (restrict_primitive hb ap) sg)
    (minusCycle ob (restrict_primitive hc bq) sh) (by
      intro T x hx
      have identity := eq T hx
      simp only [Pi.sub_apply] at identity ⊢
      linear_combination -identity)
  apply missing
  refine ⟨_,d,oa.union ob,fun x hx => ?_,solution⟩
  rcases le_total ‖f x‖ 1 with small|large
  · exact Or.inl (la ⟨hx,small⟩)
  exact Or.inr (rb ⟨hx,large⟩)

-- Split a primitive by smooth weights, then take its barred derivative.
lemma higherSplit (old : Split U q) : Split U (q+1) := by
  intro L valid f hol nz P Q po qo left right g cycle
  have common := (valid.smaller hol).larger hol nz
  have overlap : (L ∩ {z | ‖f z‖ ≤ 1}) ∩ {z | 1 ≤ ‖f z‖} ⊆ P ∩ Q :=
    fun x hx => ⟨left hx.1,right ⟨hx.1.1,hx.2⟩⟩
  obtain ⟨T,d,op,hit,primitiveD⟩ := onFull old common (po.inter qo) overlap cycle
  let A := P ∩ ({z | ‖f z‖ < 1} ∪ T)
  let B := Q ∩ ({z | 1 < ‖f z‖} ∪ T)
  have oa : IsOpen A := po.inter ((isOpen_lt hol.continuous.norm continuous_const).union op)
  have ob : IsOpen B := qo.inter ((isOpen_lt continuous_const hol.continuous.norm).union op)
  have included : A ∩ B ⊆ T := by
    rintro z ⟨⟨_,l|l⟩,⟨_,r|r⟩⟩
    · exact (lt_asymm (show ‖f z‖ < 1 from l) (show 1 < ‖f z‖ from r)).elim
    · exact r
    · exact l
    exact l
  have l : lowerHalf L f ⊆ A := by
    intro z hz
    refine ⟨left hz,or_iff_not_imp_left.mpr fun bad => hit ⟨hz,?_⟩⟩
    exact le_of_not_gt (show ¬ ‖f z‖ < 1 from bad)
  have r : upperHalf L f ⊆ B := by
    intro z hz
    refine ⟨right hz,or_iff_not_imp_left.mpr fun bad => hit ⟨⟨hz.1,?_⟩,hz.2⟩⟩
    exact le_of_not_gt (show ¬ 1 < ‖f z‖ from bad)
  obtain ⟨b,c,dbReg,dcReg,split⟩ := split_graded (oa.union ob) oa ob rfl
    (graded_restrict primitiveD.1 included)
  refine ⟨A,B,db b,db c,oa,ob,inter_subset_left,inter_subset_left,l,r,
    db_cycle oa dbReg,db_cycle ob dcReg,fun S x hx => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,← db_sub (oa.inter ob) (graded_restrict dbReg inter_subset_left)
    (graded_restrict dcReg inter_subset_right) S hx,
    db_local (fun T => (split T).eventuallyEq_of_mem ((oa.inter ob).mem_nhds hx))]
  exact primitiveD.2 S (included hx)

-- At barred degree zero a closed column consists of a holomorphic scalar.
def Separate (U : Set (Space n)) := ∀ K, Full U K →
  ∀ f : Space n → ℂ, Differentiable ℂ f → (∀ x, f x ≠ 0) →
  ∀ V W, IsOpen V → IsOpen W → lowerHalf K f ⊆ V → upperHalf K f ⊆ W →
  ∀ a : Space n → ℂ, DifferentiableOn ℂ a (V ∩ W) →
    ∃ A B b c, IsOpen A ∧ IsOpen B ∧ A ⊆ V ∧ B ⊆ W ∧ lowerHalf K f ⊆ A ∧ upperHalf K f ⊆ B ∧
      DifferentiableOn ℂ b A ∧ DifferentiableOn ℂ c B ∧ EqOn (b - c) a (A ∩ B)

lemma scalarSplit (sep : Separate U) : Split U 0 := by
  intro L valid f hol nz P Q po qo left right a cycle
  obtain ⟨A,B,b,c,oa,ob,ap,bq,l,r,db,dc,eq⟩ := sep L valid f hol nz P Q po qo left right
    _ ((p139_l13 (po.inter qo) cycle.1).mp cycle)
  obtain ⟨g,cg,gb⟩ := function_cycle oa db
  obtain ⟨h,ch,hc⟩ := function_cycle ob dc
  refine ⟨A,B,g,h,oa,ob,ap,bq,l,r,cg,ch,fun T x hx => ?_⟩
  by_cases empty : T = ∅
  · subst T
    rw [Pi.sub_apply,gb,hc]
    exact eq hx
  have wrong : T.card ≠ 0 := by simpa using empty
  rw [Pi.sub_apply,Pi.sub_apply,cg.1.2 T wrong hx.1,ch.1.2 T wrong hx.2,
    cycle.1.2 T wrong ⟨ap hx.1,bq hx.2⟩]
  simp

lemma compactSolve (domain : definition_2_1_1 U) (sep : Separate U) : LocalSolution U := by
  intro K compact sub V op inside q a cycle
  have split : Split U q := Nat.rec (scalarSplit sep) (fun _ prev => higherSplit prev) q
  obtain ⟨T,b,opened,hit,sol⟩ := onFull split (fullHull domain compact sub) op inside cycle
  exact ⟨T,b,opened,(subsetHull sub).trans hit,sol⟩
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
