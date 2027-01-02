import Kinsey.TopologyOfSurfaces.Chapter09.SingularPaths
import Kinsey.TopologyOfSurfaces.Chapter09.Comparison
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Analysis.Convex.Contractible

/-! The first singular homology group of a path-connected space is the
abelianized loop group (Theorem 9.17, with the hypothesis of Errata Kinsey-001). -/

namespace Kinsey.TopologyOfSurfaces.Chapter09
open AlgebraicTopology CategoryTheory CategoryTheory.Limits unitInterval Set
namespace SingularPaths
noncomputable section
variable {X : Type} [TopologicalSpace X] {b x y z x' y' : X}

/-- The abelianized loop group, written additively. -/
abbrev Loops (b : X) := Additive (Abelianization (definition_9_13 b))
def loop (p : BasedLoop b) : Loops b := Additive.ofMul (Abelianization.of (loopClass p))
lemma loop_onto (a : Loops b) : ∃ p : BasedLoop b, loop p = a := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain ⟨p,rfl⟩ := (p201_l08 b).1 g
  exact ⟨p,congrArg Additive.ofMul hg⟩
lemma loop_homotopic {p q : BasedLoop b} (h : p.Homotopic q) : loop p = loop q :=
  congrArg (fun g => Additive.ofMul (Abelianization.of g)) (((p201_l08 b).2 p q).2 h)
lemma loop_trans (p q : BasedLoop b) : loop (p.trans q) = loop p + loop q :=
  congrArg Additive.ofMul (map_mul Abelianization.of (loopClass p) (loopClass q))
lemma loop_symm (p : BasedLoop b) : loop p.symm = -loop p :=
  congrArg Additive.ofMul (map_inv Abelianization.of (loopClass p))

/-- Close a path up with chosen connections to the base point. -/
def close (c : ∀ x, Path b x) (p : Path x y) : BasedLoop b := (c x).trans (p.trans (c y).symm)
def val (c : ∀ x, Path b x) (p : Path x y) : Loops b := loop (close c p)

section Values
variable (c : ∀ x, Path b x)
lemma val_homotopic {p q : Path x y} (h : p.Homotopic q) : val c p = val c q :=
  loop_homotopic ((Path.Homotopic.refl _).hcomp (h.hcomp (.refl _)))

lemma val_trans (p : Path x y) (q : Path y z) : val c (p.trans q) = val c p + val c q := by
  rw [val,val,val,← loop_trans]
  refine loop_homotopic (Path.Homotopic.Quotient.exact ?_)
  simp only [close,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (c y)).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

lemma val_congr {p : Path x y} {q : Path x' y'} (hx : x = x') (hy : y = y')
    (h : ∀ t, p t = q t) : val c p = val c q := by
  subst hx; subst hy
  rw [Path.ext (funext h)]

lemma val_based (p : BasedLoop b) : val c p = loop p := by
  have e : val c p = loop (c b) + (loop p + loop (c b).symm) := by
    rw [← loop_trans,← loop_trans]; rfl
  rw [e,loop_symm]; abel

lemma val_triangle {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T] (f : C(T,X))
    {u v w u' v' w' : T} (p : Path u v) (q : Path v' w) (r : Path u' w')
    (hu : u = u') (hv : v = v') (hw : w = w') :
    val c (p.map f.continuous) + val c (q.map f.continuous) = val c (r.map f.continuous) := by
  subst hu; subst hv; subst hw
  rw [← val_trans,← Path.map_trans]
  exact val_homotopic c ((SimplyConnectedSpace.paths_homotopic (p.trans q) r).map f)

instance (n : ℕ) : ContractibleSpace (Simp n) :=
  (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace ⟨_,(corner (0 : Fin (n+1))).2⟩

lemma val_cell (f : C(Simp 2,X)) :
    val c (trace (f.comp (pick 2))) + val c (trace (f.comp (pick 0))) =
      val c (trace (f.comp (pick 1))) :=
  val_triangle c f (trace (pick 2)) (trace (pick 0)) (trace (pick 1))
    (by rw [pick_corner,pick_corner]; rfl) (by rw [pick_corner,pick_corner]; rfl)
    (by rw [pick_corner,pick_corner]; rfl)

/-- Send a one-chain to the sum of the closed-up loops of its edges. -/
def gather : (chains X).X 1 ⟶ ModuleCat.of ℤ (Loops b) :=
  send (M := ModuleCat.of ℤ (Loops b)) fun f => val c (trace f)
lemma gather_edge : (chains X).d 2 1 ≫ gather c = 0 := by
  refine chains_ext fun f => ?_
  change (gather c).hom (((chains X).d 2 1).hom (one f)) = 0
  rw [edge_two,map_add,map_sub,gather,send_one,send_one,send_one,← val_cell]
  abel
def collect : Reduced X ⟶ ModuleCat.of ℤ (Loops b) :=
  (chains X).descOpcycles (gather c) 2 (by simp) (gather_edge c)
lemma collect_mark (f : C(Simp 1,X)) : (collect c).hom (mark f) = val c (trace f) :=
  Eq.trans (congrArg (fun g => g.hom (one f)) ((chains X).p_descOpcycles
    (gather c) 2 (by simp) (gather_edge c))) (send_one _ _)
end Values

/-- A loop class determines a one-chain modulo boundaries. -/
def turn (b : X) : definition_9_13 b →* Multiplicative (Reduced X) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (mark (arc ((p201_l08 b).1 g).choose))) (by
    intro g h
    rw [← ofAdd_add,← mark_trans]
    refine congrArg Multiplicative.ofAdd (mark_homotopic (((p201_l08 b).2 _ _).1 ?_))
    rw [← (p201_l10 _ _).1,((p201_l08 b).1 (g*h)).choose_spec,((p201_l08 b).1 g).choose_spec,
      ((p201_l08 b).1 h).choose_spec])
lemma turn_loop (p : BasedLoop b) : turn b (loopClass p) = Multiplicative.ofAdd (mark (arc p)) :=
  congrArg Multiplicative.ofAdd (mark_homotopic (((p201_l08 b).2 _ _).1
    ((p201_l08 b).1 (loopClass p)).choose_spec))

def back (b : X) : Loops b →+ Reduced X where
  toFun a := (Abelianization.lift (turn b) a.toMul).toAdd
  map_zero' := congrArg Multiplicative.toAdd (map_one (Abelianization.lift (turn b)))
  map_add' a d := congrArg Multiplicative.toAdd
    (map_mul (Abelianization.lift (turn b)) a.toMul d.toMul)
lemma back_loop (p : BasedLoop b) : back b (loop p) = mark (arc p) :=
  congrArg Multiplicative.toAdd ((Abelianization.lift_apply_of (turn b) _).trans (turn_loop p))

lemma back_val (c : ∀ x, Path b x) (p : Path x y) :
    back b (val c p) = mark (arc p) - (mark (arc (c y)) - mark (arc (c x))) := by
  rw [val,back_loop,close,mark_trans,mark_trans,mark_back]; abel

def spokes (c : ∀ x, Path b x) : (chains X).X 0 ⟶ Reduced X :=
  send fun f => mark (arc (c (f (corner 0))))
lemma spokes_point (c : ∀ x, Path b x) (x : X) : (spokes c).hom (point x) = mark (arc (c x)) :=
  send_one _ _

def retrace (b : X) : ModuleCat.of ℤ (Loops b) ⟶ Reduced X := ModuleCat.ofHom
  { toFun := back b
    map_add' := map_add _
    map_smul' := fun n a => (map_zsmul (back b) n a).trans
      (int_smul_eq_zsmul (Reduced X).isModule n _).symm }

lemma back_collect (c : ∀ x, Path b x) (o : Reduced X) :
    back b ((collect c).hom o) = o - (spokes c).hom (ends.hom o) := by
  have e : collect c ≫ retrace b =
      𝟙 (Reduced X) - ends ≫ spokes c := by
    refine reduced_ext fun f => ?_
    change back b ((collect c).hom (mark f)) = mark f - (spokes c).hom (ends.hom (mark f))
    rw [collect_mark,back_val,ends_mark,map_sub,spokes_point,spokes_point,arc_trace]
  exact congrArg (fun g : Reduced X ⟶ Reduced X => g.hom o) e

/-- A homology class, regarded as a one-chain modulo boundaries. -/
def reduce (X : Type) [TopologicalSpace X] : singular X 1 ⟶ Reduced X := (chains X).homologyι 1
lemma reduce_injective : Function.Injective (reduce X).hom :=
  (ModuleCat.mono_iff_injective (reduce X)).1 (inferInstanceAs (Mono ((chains X).homologyι 1)))
lemma ends_reduce (h : singular X 1) : ends.hom ((reduce X).hom h) = 0 :=
  congrArg (fun g => g.hom h) ((chains X).homologyι_comp_fromOpcycles 1 0)
lemma reduce_onto (o : Reduced X) (ho : ends.hom o = 0) : ∃ h, (reduce X).hom h = o := by
  let k : integers ⟶ Reduced X := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ o)
  have k1 : k.hom (1 : ℤ) = o := @one_smul ℤ (Reduced X) _ (Reduced X).isModule.toMulAction o
  have z : k ≫ (chains X).fromOpcycles 1 0 = 0 := by
    refine from_one ?_
    change ends.hom (k.hom (1 : ℤ)) = 0
    rw [k1,ho]
  let l := KernelFork.IsLimit.lift' ((chains X).homologyIsKernel 1 0 (by simp)) k z
  exact ⟨l.1.hom (1 : ℤ),(congrArg (fun g => g.hom (1 : ℤ)) l.2).trans k1⟩

end
end SingularPaths
noncomputable section
open SingularPaths
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The first homology group is the abelianized loop group. The equivalence
sends the class of a loop to the homology class of that loop as a cycle. -/
theorem theorem_9_17_corrected
    [PathConnectedSpace X] -- added because of Errata Kinsey-001
    (b : X) :
    Function.Injective (reduce X).hom ∧
    ∃ e : Additive (Abelianization (definition_9_13 b)) ≃+ singular X 1,
      ∀ p : BasedLoop b,
        (reduce X).hom (e (Additive.ofMul (Abelianization.of (loopClass p)))) = mark (arc p) := by
  refine ⟨reduce_injective,?_⟩
  let c : ∀ x, Path b x := PathConnectedSpace.somePath b
  let f : singular X 1 →+ Loops b := ((collect c).hom.comp (reduce X).hom).toAddMonoidHom
  have round (h : singular X 1) : back b (f h) = (reduce X).hom h := by
    refine (back_collect c _).trans ?_
    rw [ends_reduce,map_zero,sub_zero]
  have hits (p : BasedLoop b) (h : singular X 1) (e : (reduce X).hom h = mark (arc p)) :
      f h = loop p := by
    change (collect c).hom ((reduce X).hom h) = _
    rw [e,collect_mark,← val_based c]
    exact val_congr c (by rw [← (trace (arc p)).source,trace_arc,p.source])
      (by rw [← (trace (arc p)).target,trace_arc,p.target]) (trace_arc p)
  have lift (p : BasedLoop b) : ∃ h, (reduce X).hom h = mark (arc p) := by
    refine reduce_onto _ ?_
    rw [ends_mark]
    have a : arc p (corner 1) = b := by rw [← (trace (arc p)).target,trace_arc,p.target]
    have d : arc p (corner 0) = b := by rw [← (trace (arc p)).source,trace_arc,p.source]
    rw [a,d,sub_self]
  have bij : Function.Bijective f := by
    refine ⟨fun h k e => reduce_injective ?_,fun a => ?_⟩
    · rw [← round,← round,e]
    · obtain ⟨p,rfl⟩ := loop_onto a
      obtain ⟨h,hh⟩ := lift p
      exact ⟨h,hits p h hh⟩
  refine ⟨(AddEquiv.ofBijective f bij).symm,fun p => ?_⟩
  rw [← round]
  refine (congrArg (back b) ((AddEquiv.ofBijective f bij).apply_symm_apply (loop p))).trans ?_
  exact back_loop p
abbrev FirstHomologyIsAbelianizedLoopGroup := @theorem_9_17_corrected

/-- Isomorphic loop groups give isomorphic first homology groups. -/
theorem p203_l34_h1_corrected
    [PathConnectedSpace X] [PathConnectedSpace Y] -- added because of Errata Kinsey-001
    {x : X} {y : Y} (e : definition_9_13 x ≃* definition_9_13 y) :
    Nonempty (singular X 1 ≃+ singular Y 1) := by
  obtain ⟨_,f,_⟩ := theorem_9_17_corrected x
  obtain ⟨_,g,_⟩ := theorem_9_17_corrected y
  exact ⟨f.symm.trans ((MulEquiv.toAdditive (p203_l34 e)).trans g)⟩
abbrev LoopGroupDeterminesFirstHomology := @p203_l34_h1_corrected

lemma circle_homology : ¬ Subsingleton (singular Circle 1) := by
  intro h
  obtain ⟨_,f,_⟩ := theorem_9_17_corrected (1 : Circle)
  letI : CommGroup (definition_9_13 (1 : Circle)) :=
    { theorem_9_14 _ with mul_comm := circle_comm }
  refine circle_nontrivial ⟨fun a d => ?_⟩
  have e : (Abelianization.of a : Abelianization (definition_9_13 (1 : Circle))) =
      Abelianization.of d := Additive.ofMul.injective (f.injective (Subsingleton.elim _ _))
  exact congrArg (Abelianization.lift (MonoidHom.id (definition_9_13 (1 : Circle)))) e

/-- Two connected Hausdorff spaces with isomorphic loop groups at the chosen
points, but different first homology groups. -/
theorem p203_l34_h1_counterexample :
    T2Space Spiral.Space ∧ ConnectedSpace Spiral.Space ∧
    Nonempty (definition_9_13 Spiral.start ≃* definition_9_13 PUnit.unit.{1}) ∧
    ¬ Nonempty (singular Spiral.Space 1 ≃+ singular PUnit.{1} 1) := by
  haveI := Spiral.trivial_start
  letI : Unique (definition_9_13 Spiral.start) := uniqueOfSubsingleton 1
  have tiny : Subsingleton (definition_9_13 PUnit.unit.{1}) := by
    refine ⟨fun a d => ?_⟩
    obtain ⟨p,rfl⟩ := (p201_l08 _).1 a
    obtain ⟨q,rfl⟩ := (p201_l08 _).1 d
    exact congrArg loopClass (Path.ext (Subsingleton.elim _ _))
  letI : Unique (definition_9_13 PUnit.unit.{1}) := uniqueOfSubsingleton 1
  refine ⟨inferInstance,Spiral.connected,⟨⟨Equiv.ofUnique _ _,fun _ _ => Subsingleton.elim _ _⟩⟩,?_⟩
  rintro ⟨e⟩
  obtain ⟨_,g,_⟩ := theorem_9_17_corrected PUnit.unit.{1}
  have flat : Subsingleton (singular PUnit.{1} 1) := by
    refine ⟨fun a d => g.symm.injective ?_⟩
    obtain ⟨p,hp⟩ := loop_onto (g.symm a)
    obtain ⟨q,hq⟩ := loop_onto (g.symm d)
    rw [← hp,← hq]
    exact congrArg (fun r => Additive.ofMul (Abelianization.of r)) (Subsingleton.elim _ _)
  have wrap : Function.LeftInverse (p203_l17 Spiral.angle 1).hom (p203_l17 Spiral.rim 1).hom := by
    intro a
    have k : p203_l17 Spiral.rim 1 ≫ p203_l17 Spiral.angle 1 = 𝟙 (singular Circle 1) := by
      rw [← Functor.map_comp]
      exact (homology 1).map_id _
    exact congrArg (fun g => g.hom a) k
  exact circle_homology ⟨fun a d => wrap.injective (e.injective (Subsingleton.elim _ _))⟩
abbrev SameLoopGroupDifferentHomology := p203_l34_h1_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter09
