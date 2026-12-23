import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter10
namespace PathCover
open Set Filter Topology
open scoped unitInterval
universe u
variable {X : Type u} [TopologicalSpace X] {p x y z : X}

/-- Each point has a neighborhood whose based loops contract in the
ambient space. They need not contract within that neighborhood. -/
def SemilocallySimplyConnected (X : Type u) [TopologicalSpace X] :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ γ : Path x x, range γ ⊆ U → γ.Homotopic (Path.refl x)

structure Point (p : X) where
  finish : X
  route : Path.Homotopic.Quotient p finish

def advance (w : Point p) {y : X} (γ : Path w.finish y) : Point p :=
  ⟨y,w.route.trans (.mk γ)⟩

def sheet (w : Point p) (U : Set X) :=
  {v : Point p | ∃ y, ∃ γ : Path w.finish y, range γ ⊆ U ∧ advance w γ = v}

instance (p : X) : TopologicalSpace (Point p) where
  IsOpen S := ∀ w ∈ S, ∃ U : Set X, IsOpen U ∧ w.finish ∈ U ∧ sheet w U ⊆ S
  isOpen_univ := fun w _ => ⟨univ,isOpen_univ,trivial,subset_univ _⟩
  isOpen_inter := by
    intro A B a b w hw
    obtain ⟨U,o,h,sub⟩ := a w hw.1
    obtain ⟨V,o',h',sub'⟩ := b w hw.2
    refine ⟨U ∩ V,o.inter o',⟨h,h'⟩,?_⟩
    rintro _ ⟨y,γ,m,rfl⟩
    exact ⟨sub ⟨_,γ,m.trans inter_subset_left,rfl⟩,sub' ⟨_,γ,m.trans inter_subset_right,rfl⟩⟩
  isOpen_sUnion := by
    intro sets opened w hw
    obtain ⟨A,hA,hw⟩ := mem_sUnion.mp hw
    obtain ⟨U,o,h,sub⟩ := opened A hA w hw
    exact ⟨U,o,h,sub.trans (subset_sUnion_of_mem hA)⟩

lemma openSheet (w : Point p) {U : Set X} (o : IsOpen U) : IsOpen (sheet w U) := by
  rintro _ ⟨y,γ,m,rfl⟩
  refine ⟨U,o,m ⟨1,γ.target⟩,?_⟩
  rintro _ ⟨z,δ,n,rfl⟩
  change Path y z at δ
  refine ⟨z,γ.trans δ,by rw [Path.trans_range]; exact union_subset m n,?_⟩
  simp [advance,Path.Homotopic.Quotient.trans_assoc]

lemma member (w : Point p) {U : Set X} (h : w.finish ∈ U) : w ∈ sheet w U := by
  refine ⟨_,Path.refl w.finish,by simpa,?_⟩
  simp [advance]

lemma continuous (p : X) : Continuous (Point.finish (p := p)) := by
  apply continuous_def.mpr
  intro U o w hw
  refine ⟨U,o,hw,?_⟩
  rintro _ ⟨y,γ,m,rfl⟩
  exact m ⟨1,γ.target⟩

lemma openMap (p : X) [LocallyPathConnectedSpace X] : IsOpenMap (Point.finish (p := p)) := by
  intro S o
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨U,opened,here,sub⟩ := o w hw
  apply mem_of_superset (pathComponentIn_mem_nhds (opened.mem_nhds here))
  rintro y ⟨γ,m⟩
  exact ⟨advance w γ,sub ⟨y,γ,range_subset_iff.mpr m,rfl⟩,rfl⟩

lemma onto (p : X) [PathConnectedSpace X] : Function.Surjective (Point.finish (p := p)) :=
  fun y => ⟨⟨y,.mk (PathConnectedSpace.somePath p y)⟩,rfl⟩

def backwards (g : FundamentalGroup X p) : FundamentalGroup X p := g⁻¹

lemma backwards_one (p : X) : backwards (1 : FundamentalGroup X p) = 1 := inv_one
lemma backwards_mul (g h : FundamentalGroup X p) :
    backwards (g*h) = backwards h * backwards g := mul_inv_rev g h
lemma backwards_inv (g : FundamentalGroup X p) : backwards g⁻¹ = g := inv_inv g

/-- Mathlib multiplies loops in composition order, so the acting loop
is reversed before it is prepended. -/
instance (p : X) : MulAction (FundamentalGroup X p) (Point p) where
  smul g w := ⟨w.finish,g.symm.trans w.route⟩
  one_smul w := by
    change Point.mk _ (Path.Homotopic.Quotient.trans (backwards (1 : FundamentalGroup X p)) w.route) = w
    rw [backwards_one,FundamentalGroup.one_def,Path.Homotopic.Quotient.refl_trans]
  mul_smul g h w := by
    change Point.mk _ (Path.Homotopic.Quotient.trans (backwards (g*h)) w.route) = Point.mk _ (g.symm.trans (h.symm.trans w.route))
    rw [backwards_mul,FundamentalGroup.mul_def,Path.Homotopic.Quotient.trans_assoc]
    rfl

lemma action (g : FundamentalGroup X p) (w : Point p) :
    g • w = ⟨w.finish,g.symm.trans w.route⟩ := rfl

lemma actionContinuous (g : FundamentalGroup X p) : Continuous (fun w : Point p => g • w) := by
  apply continuous_def.mpr
  intro S o w hw
  obtain ⟨U,opened,here,sub⟩ := o (g • w) hw
  refine ⟨U,opened,here,?_⟩
  rintro _ ⟨y,γ,m,rfl⟩
  exact sub ⟨y,γ,m,by simp [advance,action,Path.Homotopic.Quotient.trans_assoc]⟩

lemma orbit (v w : Point p) : v.finish = w.finish ↔ v ∈ MulAction.orbit (FundamentalGroup X p) w := by
  rw [MulAction.mem_orbit_iff]
  constructor
  · rcases v with ⟨x,a⟩
    rcases w with ⟨y,b⟩
    change x = y → _
    rintro rfl
    let g : FundamentalGroup X p := a.trans b.symm
    refine ⟨g⁻¹,?_⟩
    change Point.mk x (Path.Homotopic.Quotient.trans (backwards g⁻¹) b) = Point.mk x a
    rw [backwards_inv]
    simp [g,Path.Homotopic.Quotient.trans_assoc]
  rintro ⟨g,rfl⟩
  rfl

lemma cancelRight {a b : Path.Homotopic.Quotient x y} {c : Path.Homotopic.Quotient y z}
    (h : a.trans c = b.trans c) : a = b := by
  have e := congrArg (fun q => Path.Homotopic.Quotient.trans q c.symm) h
  simpa [Path.Homotopic.Quotient.trans_assoc] using e

lemma trivial (g : FundamentalGroup X p) {w : Point p} (h : g • w = w) : g = 1 := by
  have fix : Path.Homotopic.Quotient.trans (backwards g) w.route = w.route :=
    eq_of_heq (Point.mk.inj h).2
  have eq : g⁻¹ = 1 := cancelRight (c := w.route) (fix.trans
    (Path.Homotopic.Quotient.refl_trans w.route).symm)
  exact inv_eq_one.mp eq

lemma unique (w : Point p) {U : Set X}
    (small : ∀ γ : Path w.finish w.finish, range γ ⊆ U → γ.Homotopic (Path.refl w.finish))
    {a b : Point p} (first : a ∈ sheet w U) (second : b ∈ sheet w U)
    (same : a.finish = b.finish) : a = b := by
  obtain ⟨x,α,m,rfl⟩ := first
  obtain ⟨y,β,n,rfl⟩ := second
  change x = y at same
  subst y
  have loop := small (α.trans β.symm) (by rw [Path.trans_range,Path.symm_range]; exact union_subset m n)
  have e := Path.Homotopic.Quotient.eq.mpr loop
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at e
  have equal := cancelRight (e.trans (Path.Homotopic.Quotient.trans_symm (.mk β)).symm)
  simp only [advance,equal]

lemma covering (p : X) [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (nice : SemilocallySimplyConnected X) : IsCoveringMap (Point.finish (p := p)) := by
  apply IsQuotientCoveringMap.isCoveringMap _ (FundamentalGroup X p)
  refine { toIsQuotientMap := (openMap p).isQuotientMap (continuous p) (onto p)
           continuous_const_smul := actionContinuous
           apply_eq_iff_mem_orbit := fun {a b} => orbit a b
           disjoint := ?_ }
  intro w
  obtain ⟨U,o,here,small⟩ := nice w.finish
  refine ⟨sheet w U,(openSheet w o).mem_nhds (member w here),?_⟩
  rintro g ⟨_,⟨a,ha,rfl⟩,hg⟩
  exact trivial g (unique w small hg ha rfl)

/-- The endpoint at time t remembers the initial route and the path
traversed from time zero to t. -/
def follow (a : Path.Homotopic.Quotient p x) (γ : Path x y) (t : I) : Point p :=
  ⟨γ t,(a.cast rfl γ.source).trans (.mk (γ.subpath 0 t))⟩

lemma startCast (a : Path.Homotopic.Quotient p x) {x' : X} (e : x' = x) :
    Point.mk x' (a.cast rfl e) = Point.mk x a := by
  subst x'; rw [Path.Homotopic.Quotient.cast_rfl_rfl]

lemma endCast (a : Path.Homotopic.Quotient p x) {x' y' : X}
    (e : x' = x) (f : y' = y) (γ : Path x y) :
    Point.mk y' ((a.cast rfl e).trans (.mk (γ.cast e f))) = Point.mk y (a.trans (.mk γ)) := by
  subst x' y'; rw [Path.Homotopic.Quotient.cast_rfl_rfl]; rfl

lemma followStart (a : Path.Homotopic.Quotient p x) (γ : Path x y) :
    follow a γ 0 = Point.mk x a := by
  rw [follow,Path.subpath_self,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl,startCast]

lemma followEnd (a : Path.Homotopic.Quotient p x) (γ : Path x y) :
    follow a γ 1 = Point.mk y (a.trans (.mk γ)) := by
  rw [follow,Path.subpath_zero_one,endCast]

lemma followContinuous (a : Path.Homotopic.Quotient p x) (γ : Path x y) :
    Continuous (follow a γ) := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_nhds.mpr ?_
  intro S o inside
  obtain ⟨U,opened,here,sub⟩ := o _ inside
  obtain ⟨l,r,ht,near,part⟩ := exists_Icc_mem_subset_of_mem_nhds
    (γ.continuous.continuousAt (x := t) (opened.mem_nhds (show γ t ∈ U from here)))
  apply mem_of_superset near
  intro s hs
  apply sub
  refine ⟨γ s,γ.subpath t s,?_,?_⟩
  · change range (γ.subpath t s) ⊆ U
    rw [Path.range_subpath]
    exact image_subset_iff.mpr ((ordConnected_Icc.uIcc_subset ht hs).trans part)
  have hom := Path.Homotopic.Quotient.eq.mpr
    (show Path.Homotopic _ _ from ⟨Path.Homotopy.subpathTransSubpath γ 0 t s⟩)
  rw [Path.Homotopic.Quotient.mk_trans] at hom
  simp only [advance,follow,Path.Homotopic.Quotient.trans_assoc,hom]

lemma connected (p : X) : PathConnectedSpace (Point p) := by
  let base : Point p := ⟨p,.refl p⟩
  have reach (w : Point p) : Joined base w := by
    obtain ⟨y,b⟩ := w
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    refine ⟨⟨⟨follow base.route γ,followContinuous _ _⟩,followStart _ _,?_⟩⟩
    exact (followEnd base.route γ).trans (by simp [base])
  exact (pathConnectedSpace_iff _).mpr ⟨⟨base⟩,fun v w => (reach v).symm.trans (reach w)⟩

lemma routeOfLift (cov : IsCoveringMap (Point.finish (p := p))) {a b : Point p}
    (α : Path a b) :
    a.route.trans (.mk (α.map cov.continuous)) = b.route := by
  let γ := α.map cov.continuous
  have agree : follow a.route γ = α :=
    cov.eq_of_comp_eq (followContinuous _ _) α.continuous rfl 0
      ((followStart a.route γ).trans α.source.symm)
  have atEnd : Point.mk b.finish (a.route.trans (.mk γ)) = b :=
    (followEnd a.route γ).symm.trans ((congrFun agree 1).trans α.target)
  exact eq_of_heq (Point.mk.inj atEnd).2

lemma simple (p : X) (cov : IsCoveringMap (Point.finish (p := p))) :
    SimplyConnectedSpace (Point p) := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨connected p,?_⟩
  intro a b
  constructor
  intro c d
  obtain ⟨α,rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨β,rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  apply cov.injective_path_homotopic_map
  simp only [← Path.Homotopic.Quotient.mk_map]
  have e := (routeOfLift cov α).trans (routeOfLift cov β).symm
  have equal := congrArg (fun r => a.route.symm.trans r) e
  simpa only [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] using equal

end PathCover

open PathCover
universe u

/-- 229:51–52. A precise topological version of the footnote with the usual
path connectedness, local path connectedness and semilocal simple connectedness
hypotheses. No holomorphic uniformization is asserted. -/
theorem p229_l51 {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (nice : SemilocallySimplyConnected X) :
    ∃ E : Type u, ∃ _topology : TopologicalSpace E, ∃ projection : E → X,
      SimplyConnectedSpace E ∧ Function.Surjective projection ∧
      IsCoveringMap projection ∧ IsLocalHomeomorph projection := by
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  have cov := covering p nice
  exact ⟨Point p,inferInstance,Point.finish,simple p cov,onto p,cov,cov.isLocalHomeomorph⟩

abbrev TopologicalUniversalCover := @p229_l51

end Lebl.GuideToCultivatingComplexAnalysis.Chapter10
