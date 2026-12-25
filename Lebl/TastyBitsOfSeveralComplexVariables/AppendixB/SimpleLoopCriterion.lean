import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.SimpleExcursions

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Metric Function
open scoped Topology unitInterval
namespace SimpleLoops
variable {U : Set ℂ} {x y z : U} {V : Set ℂ}
    {p : Path x y} {a b : unitInterval}

lemma straightenContacts (o : IsOpen U) (test : Test U)
    (c : Convex ℝ V) (closed : IsClosed V) (sub : V ⊆ U)
    (r : Regular p) (inj : Injective p)
    (first : (p a).val ∈ V) (last : (p b).val ∈ V) (le : a ≤ b) :
    Across V (p.subpath a b) := by
  let K := {t | (p t).val ∈ V}
  let S := {t | Across V (p.subpath a t)}
  have close : IsClosed K := closed.preimage (show Continuous (fun t => (p t).val) by fun_prop)
  refine contacts (S := S) close first last le ?_ ?_ ?_
  · change Across V (p.subpath a a)
    rw [Path.subpath_self]
    exact ⟨_,fun _ => first,Path.Homotopic.refl _⟩
  · intro t i
    filter_upwards [smallContact (p := p) (a := t) o c sub i] with u near
    intro m
    exact ⟨fun h => Across.combine h (near m),fun h => Across.combine h (near m).reverse⟩
  intro t i u j lt gap h
  exact Across.combine h (excursion test c sub r inj i j lt gap)

/-- Each path class under consideration has either an embedded
piecewise regular representative or a constant representative. -/
def Reduced (p : Path x y) :=
  ∃ q : Path x y, p.Homotopic q ∧ ((Regular q ∧ Injective q) ∨ ∀ t, q t = x)

lemma Reduced.of_homotopic {p q : Path x y} (e : p.Homotopic q) (h : Reduced q) :
    Reduced p := by
  obtain ⟨r,i,j⟩ := h
  exact ⟨r,e.trans i,j⟩

lemma Reduced.cast {p : Path x y} (h : Reduced p) {w v : U} (e : w = x) (d : v = y) :
    Reduced (p.cast e d) := by
  subst w v
  exact h

lemma Reduced.inside (c : Convex ℝ V) (sub : V ⊆ U) (m : Inside V p) : Reduced p := by
  have a : x.val ∈ V := by simpa using m 0
  have b : y.val ∈ V := by simpa using m 1
  by_cases eq : x = y
  · subst y
    exact ⟨Path.refl x,straight c sub m (fun _ => a),Or.inr fun _ => rfl⟩
  exact ⟨_,straight c sub m (chordInside c sub a b),Or.inl (chordArc c sub a b eq)⟩

/-- Once the prefix meets V for the first time, attach a straight
line inside V. Only its initial point can belong to the prefix. -/
lemma attachAtContact (c : Convex ℝ V) (sub : V ⊆ U)
    {q : Path y z} (m : Inside V q) (r : Regular p) (inj : Injective p)
    (first : ∀ t, (p t).val ∈ V → t = 1) : Reduced (p.trans q) := by
  have a : y.val ∈ V := by simpa using m 0
  have b : z.val ∈ V := by simpa using m 1
  by_cases eq : y = z
  · subst z
    have e : q.Homotopic (Path.refl y) := straight c sub m (fun _ => a)
    exact ⟨p,((Path.Homotopic.refl p).hcomp e).trans (Path.Homotopic.trans_refl p),Or.inl ⟨r,inj⟩⟩
  let line := chord c sub a b
  have inside : Inside V line := chordInside c sub a b
  obtain ⟨reg,one⟩ := chordArc c sub a b eq
  refine ⟨p.trans line,(Path.Homotopic.refl _).hcomp (straight c sub m inside),Or.inl
    ⟨r.join reg,injOn_univ.mp (joins inj one _ ?_ (fun _ _ _ _ _ => trivial))⟩⟩
  intro s t _ pos same
  have hit := first s (by rw [same];exact inside t)
  subst s
  rw [Path.target] at same
  exact pos.ne (one (line.source.trans same))

/-- Discard the tail after the first contact by replacing it inside
V up to homotopy. Retain the embedded prefix, if it is nonempty. -/
lemma attachArc (o : IsOpen U) (test : Test U)
    (c : Convex ℝ V) (closed : IsClosed V) (sub : V ⊆ U)
    {q : Path y z} (m : Inside V q) (r : Regular p) (inj : Injective p) :
    Reduced (p.trans q) := by
  let K := {t | (p t).val ∈ V}
  have close : IsClosed K := closed.preimage (show Continuous (fun t => (p t).val) by fun_prop)
  have hit : (p 1).val ∈ V := by simpa using m 0
  obtain ⟨a,first,minimum⟩ := close.isCompact.exists_isLeast ⟨1,hit⟩
  have le : a ≤ (1:unitInterval) := a.property.2
  obtain ⟨tail,inside,e⟩ := straightenContacts (p := p) o test c closed sub r inj first hit le
  let last := q.cast p.target rfl
  have stays : Inside V (tail.trans last) := inside.join (show Inside V last from m)
  have reduced : Reduced ((p.subpath 0 a).trans (tail.trans last)) := by
    have nonneg : (0 : unitInterval) ≤ a := a.property.1
    rcases nonneg.eq_or_lt with zero|pos
    · subst a
      rw [Path.subpath_self]
      exact Reduced.of_homotopic (Path.Homotopic.refl_trans _) (Reduced.inside c sub stays)
    refine attachAtContact c sub stays (r.part pos) (injectivePart inj pos) ?_
    intro t tIn
    have ge : a ≤ Icc.convexComb (0:unitInterval) a t := minimum tIn
    have order : (0:ℝ) < a := pos
    have inequality : (a:ℝ) ≤ (Icc.convexComb (0:unitInterval) a t).val := ge
    rw [Icc.coe_convexComb] at inequality
    change (a:ℝ) ≤ (1-t.val)*0+t.val*a.val at inequality
    apply Subtype.ext
    change (t:ℝ) = 1
    nlinarith [t.property.2]
  have cut : ((p.subpath 0 a).trans (p.subpath a 1)).Homotopic (p.subpath 0 1) :=
    ⟨Path.Homotopy.subpathTransSubpath p 0 a 1⟩
  have before : Reduced ((p.subpath 0 1).trans last) :=
    Reduced.of_homotopic ((cut.symm.hcomp (Path.Homotopic.refl last)).trans
      ((Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp
        (e.hcomp (Path.Homotopic.refl last))))) reduced
  rw [Path.subpath_zero_one] at before
  exact before.cast p.source.symm rfl

lemma attach (o : IsOpen U) (test : Test U)
    (c : Convex ℝ V) (closed : IsClosed V) (sub : V ⊆ U)
    {q : Path y z} (m : Inside V q) (good : Reduced p) : Reduced (p.trans q) := by
  obtain ⟨arc,e,reg⟩ := good
  apply Reduced.of_homotopic (e.hcomp (Path.Homotopic.refl q))
  rcases reg with ⟨r,i⟩|constant
  · exact attachArc o test c closed sub m r i
  have inside : Inside V arc := by
    intro t
    rw [constant t,← constant 1,Path.target]
    simpa using m 0
  exact Reduced.inside c sub (inside.join m)

/-- Reduction of the path up to time s is a locally constant property
of s. A short change of the endpoint appends a path in a closed
disc contained in U, in either time direction. -/
lemma prefixReduced (o : IsOpen U) (test : Test U) (p : Path x y) (t : unitInterval) :
    Reduced (p.subpath 0 t) := by
  have localStep (s : unitInterval) :
      ∀ᶠ u in 𝓝 s, Reduced (p.subpath 0 s) = Reduced (p.subpath 0 u) := by
    obtain ⟨δ,pos,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (p s).property)
    filter_upwards [short p s pos] with u near
    have forward : Inside (closedBall (p s).val δ) (p.subpath s u) :=
      fun t => ball_subset_closedBall (near t)
    have reverse : Inside (closedBall (p s).val δ) (p.subpath u s) := by
      rw [← Path.symm_subpath]
      exact fun t => forward (unitInterval.symm t)
    have cut (i j : unitInterval) :
        (p.subpath 0 j).Homotopic ((p.subpath 0 i).trans (p.subpath i j)) :=
      ⟨(Path.Homotopy.subpathTransSubpath p 0 i j).symm⟩
    exact propext ⟨fun h => Reduced.of_homotopic (cut s u)
      (attach o test (convex_closedBall _ _) isClosed_closedBall fit forward h),
      fun h => Reduced.of_homotopic (cut u s)
      (attach o test (convex_closedBall _ _) isClosed_closedBall fit reverse h)⟩
  have constant : IsLocallyConstant (fun s => Reduced (p.subpath 0 s)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun s => (localStep s).mono fun _ e => e.symm
  have start : Reduced (p.subpath 0 0) := by
    rw [Path.subpath_self]
    exact ⟨_,Path.Homotopic.refl _,Or.inr fun _ => rfl⟩
  exact (constant.apply_eq_of_preconnectedSpace 0 t) ▸ start

lemma allLoops (o : IsOpen U) (test : Test U) (p : Path x x) : p.Homotopic (Path.refl x) := by
  have h := prefixReduced o test p 1
  rw [Path.subpath_zero_one] at h
  have reduced : Reduced p := h.cast p.source.symm p.target.symm
  obtain ⟨q,e,r⟩ := reduced
  rcases r with ⟨_,inj⟩|constant
  · have bad := inj (q.source.trans q.target.symm)
    exact False.elim (zero_ne_one bad)
  exact e.trans ((show q = Path.refl x by ext t;exact congrArg Subtype.val (constant t)) ▸
    Path.Homotopic.refl q)

/-- Traverse the original parameter interval once in increasing order. -/
def parameter (P : RegularPath) (s : unitInterval) : ℝ := P.a + s.val * (P.b-P.a)

lemma inRange (P : RegularPath) (s : unitInterval) : parameter P s ∈ Icc P.a P.b := by
  unfold parameter
  constructor <;> nlinarith [P.ab,s.property.1,s.property.2]

def basePoint (P : RegularPath) (sub : Trace P ⊆ U) : U :=
  ⟨P.γ P.a,sub ⟨P.a,⟨le_rfl,P.ab.le⟩,rfl⟩⟩

/-- A closed path viewed in the domain itself, so that every path
homotopy takes values in the domain and fixes its base point. -/
def pathInDomain (P : RegularPath) (closed : ClosedPath P) (sub : Trace P ⊆ U) :
    Path (basePoint P sub) (basePoint P sub) where
  toFun t := ⟨P.γ (parameter P t),sub ⟨_,inRange P t,rfl⟩⟩
  continuous_toFun := (P.cont.comp_continuous (show Continuous (parameter P) by
    unfold parameter; fun_prop) (inRange P)).subtype_mk _
  source' := by apply Subtype.ext; simp [basePoint,parameter]
  target' := by
    apply Subtype.ext
    change P.γ (parameter P 1) = P.γ P.a
    rw [show parameter P 1 = P.b by simp [parameter],closed]

lemma testLoops
    (h : ∀ (P : RegularPath) (closed : ClosedPath P), SimplePath P →
      ∀ sub : Trace P ⊆ U, (pathInDomain P closed sub).Homotopic (Path.refl (basePoint P sub))) :
    Test U := by
  intro x p regular one
  have cont : Continuous (curve p) := continuous_subtype_val.comp p.continuous_extend
  let P : RegularPath := ⟨0,1,zero_lt_one,curve p,cont.continuousOn,regular⟩
  have closed : ClosedPath P := by simp [ClosedPath,p205_l02,P,curve]
  have sub : Trace P ⊆ U := by
    rintro _ ⟨t,_,rfl⟩
    exact (p.extend t).property
  have simple : SimplePath P := by
    intro a i b j e
    have ea : a ∈ unitInterval := ⟨i.1.le,i.2⟩
    have eb : b ∈ unitInterval := ⟨j.1.le,j.2⟩
    have eq : p.extend a = p.extend b := Subtype.ext e
    rw [p.extend_apply ea,p.extend_apply eb] at eq
    exact congrArg Subtype.val (one (show (⟨a,ea⟩ : unitInterval) ∈ Ioc 0 1 from ⟨i.1,i.2⟩)
      (show (⟨b,eb⟩ : unitInterval) ∈ Ioc 0 1 from ⟨j.1,j.2⟩) eq)
  have same : x = basePoint P sub := by apply Subtype.ext; simp [basePoint,P,curve]
  have e := (h P closed simple sub).pathCast same same
  have left : (pathInDomain P closed sub).cast same same = p := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change (p.extend (parameter P t)).val = _
    rw [show parameter P t = t.val by simp [P,parameter],p.extend_apply t.property]
  have right : (Path.refl (basePoint P sub)).cast same same = Path.refl x := by
    apply Path.ext
    exact funext fun _ => same.symm
  rwa [left,right] at e

end SimpleLoops

open SimpleLoops
/-- Appendix B, p. 207. For a plane domain it suffices to test
contractions on the simple closed piecewise regular paths of p. 205. -/
theorem p207_l33 {U : Set ℂ} (domain : Chapter00.Domain U) :
    IsSimplyConnected U ↔ ∀ (P : RegularPath) (closed : ClosedPath P), SimplePath P →
      ∀ sub : Trace P ⊆ U, (pathInDomain P closed sub).Homotopic (Path.refl (basePoint P sub)) := by
  rw [IsSimplyConnected,simply_connected_iff_loops_nullhomotopic]
  refine ⟨fun h _ _ _ _ => h.2 _ _,fun h => ⟨?_,fun _ p => allLoops domain.1 (testLoops h) p⟩⟩
  exact isPathConnected_iff_pathConnectedSpace.mp
    (domain.1.isConnected_iff_isPathConnected.mp domain.2)

abbrev SimpleLoopCriterion := @p207_l33

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
