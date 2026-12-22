import Laures.ABasicCourseInTopology.Chapter06.Gluing
import Laures.ABasicCourseInTopology.Chapter02.Sums
import Laures.ABasicCourseInTopology.Chapter03.SineSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Set Chapter02 Chapter03 ZerothHomotopy Function Topology Real
open scoped unitInterval

attribute [local instance] intervalLocal

private def axis : SineSpace := ⟨(0,0),Or.inl ⟨rfl,trivial⟩⟩
private def crest : SineSpace := ⟨(1,sin 1⁻¹),Or.inr ⟨1,mem_Ioi.mpr zero_lt_one,rfl⟩⟩

theorem p113_l22 : ¬ Joined axis crest := by
  rintro ⟨p⟩
  let f := fun t => (p t).val.1
  let g := fun t => (p t).val.2
  have hf : Continuous f := (continuous_subtype_val.comp p.continuous).fst
  have hg : Continuous g := (continuous_subtype_val.comp p.continuous).snd
  let A := {t | f t = 0}
  have ha : IsClopen A := by
    refine ⟨isClosed_eq hf continuous_const,isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    change f t = 0 at ht
    obtain ⟨a,ha⟩ : ∃ a, g t ≠ sin a := by
      by_cases h : g t = 0
      · exact ⟨π/2,by simp [h]⟩
      · exact ⟨0,by simpa⟩
    obtain ⟨W,⟨hw,hc⟩,hs⟩ := (path_connected_basis t).mem_iff.mp
      ((isOpen_ne_fun hg (continuous_const (y := sin a))).mem_nhds ha)
    apply Filter.mem_of_superset hw
    intro s h
    rcases (p s).property with h0|⟨x,hx,e⟩
    · exact h0.1
    have hsx : f s = x := (congrArg Prod.fst e).symm
    obtain ⟨u,hu,v,hv,ev⟩ := figure_3_3 a x hx
    have him := hc.isConnected.image f hf.continuousOn
    obtain ⟨r,hr,er⟩ := him.Icc_subset ⟨t,mem_of_mem_nhds hw,ht⟩ ⟨s,h,hsx⟩
      (show u ∈ Icc 0 x from ⟨hu.1.le,hu.2.le⟩)
    rcases (p r).property with ho|⟨y,_,ey⟩
    · exact (hu.1.ne (ho.1.symm.trans er)).elim
    have eyv : y = v := ((congrArg Prod.fst ey).trans er).trans (congrArg Prod.fst ev).symm
    subst y
    exact (hs hr ((congrArg Prod.snd ey).symm.trans (congrArg Prod.snd ev))).elim
  have e := ha.eq_univ ⟨0,congrArg (fun q : SineSpace => q.val.1) p.source⟩
  have h : (1 : I) ∈ A := e.symm ▸ mem_univ _
  exact one_ne_zero ((congrArg (fun q : SineSpace => q.val.1) p.target).symm.trans h)
abbrev NoPathAcrossSineOscillation := p113_l22

theorem figure_6_2_sine : IsConnected SineSpace ∧ ¬ PairwiseJoined SineSpace ∧
    ¬ LocallyConnectedSpace SineSpace :=
  ⟨p054_l33_connected,fun h => p113_l22 (h _ _),p054_l33_local⟩
abbrev SineConnectivityProfile := figure_6_2_sine

def enlargedSine := SineSpace ∪ {p : ℝ × ℝ | p.2 = 0}

theorem figure_6_2_union : IsPathConnected enlargedSine ∧ ¬ LocallyConnectedSpace enlargedSine := by
  constructor
  · have hv : IsPathConnected (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
      (isPathConnected_singleton _).prod isPathConnected_univ
    have hh : IsPathConnected {p : ℝ × ℝ | p.2 = 0} := by
      rw [show {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) by ext; simp]
      exact isPathConnected_univ.prod (isPathConnected_singleton _)
    have hg : IsPathConnected positiveGraph :=
      ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1,mem_Ioi.mpr zero_lt_one⟩).image'
        (continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn'
          (continuousOn_id.inv₀ (fun _ h => ne_of_gt (mem_Ioi.mp h)))))
    obtain ⟨x,_,hx⟩ := figure_3_3 0 1 zero_lt_one
    unfold enlargedSine SineSpace p054_l32
    rw [union_assoc]
    exact hv.union (hg.union hh ⟨(x,sin 0),hx,sin_zero⟩) ⟨(0,0),⟨rfl,trivial⟩,Or.inr rfl⟩
  · intro hl
    let o : enlargedSine := ⟨(0,1),Or.inl (Or.inl ⟨rfl,trivial⟩)⟩
    let U : Set enlargedSine := {p | 0 < p.val.2}
    have ho : IsOpen U := isOpen_lt continuous_const continuous_subtype_val.snd
    obtain ⟨V,hv,hc,hs⟩ := p054_l29.mp hl o U (ho.mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hv
    obtain ⟨x,⟨hx,hx'⟩,hg⟩ := figure_3_3 (π/2) ε hε
    rw [sin_pi_div_two] at hg
    let p : enlargedSine := ⟨(x,1),Or.inl (Or.inr hg)⟩
    have hp : p ∈ V := he (show dist (x,(1 : ℝ)) (0,1) < ε by
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hx,max_lt_iff,hε] using hx')
    have hi := hc.2.image (fun q : enlargedSine => q.val.1) continuous_subtype_val.fst.continuousOn
    obtain ⟨z,hz,v,_,ev⟩ := figure_3_3 0 x hx
    obtain ⟨q,hq,eq⟩ := hi.Icc_subset ⟨o,mem_of_mem_nhds hv,rfl⟩ ⟨p,hp,rfl⟩
      (show z ∈ Icc 0 x from ⟨hz.1.le,hz.2.le⟩)
    have hpos : 0 < q.val.2 := hs hq
    rcases q.property with (ha|⟨u,_,hu⟩)|he
    · exact hz.1.ne (ha.1.symm.trans eq)
    · have huv : u = v := ((congrArg Prod.fst hu).trans eq).trans (congrArg Prod.fst ev).symm
      subst u
      exact hpos.ne' (((congrArg Prod.snd hu).symm.trans (congrArg Prod.snd ev)).trans sin_zero)
    · exact hpos.ne' he
abbrev SineWithHorizontalAxis := figure_6_2_union

theorem exercise_6_2_100_4 : ∃ S : Set SineSpace, IsPathConnected S ∧ ¬ IsPathConnected (closure S) := by
  let q : Ioi (0 : ℝ) → SineSpace := fun x => ⟨(x.val,sin x.val⁻¹),Or.inr ⟨x.val,x.property,rfl⟩⟩
  have hq : Continuous q := (continuous_subtype_val.prodMk (Real.continuous_sin.comp
    (continuous_subtype_val.inv₀ (fun x : Ioi (0 : ℝ) => ne_of_gt x.property)))).subtype_mk _
  letI : PathConnectedSpace (Ioi (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1,mem_Ioi.mpr zero_lt_one⟩)
  refine ⟨range q,isPathConnected_range hq,fun h => p113_l22 (h.joinedIn axis ?_ crest
    (subset_closure ⟨⟨1,mem_Ioi.mpr zero_lt_one⟩,rfl⟩)).joined⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨x,hx,y,hy,e⟩ := figure_3_3 0 ε he
  refine ⟨q ⟨y,hy⟩,mem_range_self _,?_⟩
  change dist ((0,0) : ℝ × ℝ) (y,sin y⁻¹) < ε
  change (y,sin y⁻¹) = (x,sin 0) at e
  rw [e]
  simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hx.1,max_lt_iff,he] using hx.2
abbrev ClosureCanLosePaths := exercise_6_2_100_4

abbrev Signs := ↥({-1,1} : Set Circle)
def signMap : C(Signs,Circle) := ⟨Subtype.val,continuous_subtype_val⟩

def p115_l30 : Signs ≃ₜ FiberProduct (pointInclusion (1 : Circle)) circleSquare := by
  have he : ({-1,1} : Set Circle) = {z : Circle | circleSquare z = 1} := by
    ext z
    constructor
    · rintro (rfl|h)
      · exact Circle.ext (by simp [circleSquare])
      · rw [mem_singleton_iff.mp h]; simp [circleSquare]
    · intro h
      have e : (z : ℂ)^2 = (1 : ℂ)^2 := by
        simpa [circleSquare] using congrArg (fun u : Circle => (u : ℂ)) h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
      · exact Or.inr (Circle.ext (by simpa only [Circle.coe_one] using e))
      · exact Or.inl (Circle.ext (by simpa only [Circle.coe_neg,Circle.coe_one] using e))
  exact (Homeomorph.setCongr he).trans (example_2_2_7_fiber _ circleSquare).symm
abbrev PullbackOfCircleSquare := p115_l30

private theorem distinctSigns :
    mk (⟨-1,Or.inl rfl⟩ : Signs) ≠ mk (⟨1,Or.inr rfl⟩ : Signs) := by
  letI : Finite Signs := (Set.finite_singleton (1 : Circle) |>.insert (-1)).to_subtype
  letI : DiscreteTopology Signs := inferInstance
  intro h
  exact Circle.neg_ne_self 1 (congrArg Subtype.val
    (p113_l26 (ContinuousMap.id Signs) ((p114_l19 _ _).mp h)))

theorem p115_l27 : Injective signMap ∧ ¬ Injective (p114_l21 signMap) :=
  ⟨Subtype.val_injective,fun h => distinctSigns (h (Subsingleton.elim _ _))⟩
abbrev ComponentsCanLoseInjections := p115_l27

theorem p116_l07 : ¬ Injective (fun c : Components Signs =>
    (p114_l21 (ContinuousMap.const Signs (⟨1,rfl⟩ : ↥({1} : Set Circle))) c,
      p114_l21 signMap c)) :=
  fun h => distinctSigns (h (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
abbrev CirclePullbackFailure := p116_l07

theorem exercise_6_2_100_2_pullback : PairwiseJoined ↥({1} : Set Circle) ∧
    PairwiseJoined Circle ∧ ¬ PairwiseJoined (FiberProduct (pointInclusion (1 : Circle)) circleSquare) := by
  refine ⟨fun a b => by rw [Subsingleton.elim a b],
    PathConnectedSpace.joined,fun h => distinctSigns ?_⟩
  let a : Signs := ⟨-1,Or.inl rfl⟩
  let b : Signs := ⟨1,Or.inr rfl⟩
  simpa [a,b] using sound ((h (p115_l30 a) (p115_l30 b)).somePath.map p115_l30.symm.continuous)
abbrev PullbackCanDisconnect := exercise_6_2_100_2_pullback

def upperSlit : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∨ p.2 < 0}
def lowerSlit : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∨ 0 < p.2}
theorem p116_l09 : upperSlit ∩ lowerSlit = {p | p.1 ≠ 0} ∧
    upperSlit ∪ lowerSlit = {(0,0)}ᶜ := by
  constructor <;> ext ⟨x,y⟩ <;> simp [upperSlit,lowerSlit] <;> grind
abbrev SlitCoverIdentities := p116_l09

theorem p116_l12 {T : Type*} [TopologicalSpace T] (f : C(T,upperSlit)) (g : C(T,lowerSlit))
    (h : inc (subset_union_left : upperSlit ⊆ upperSlit ∪ lowerSlit) ∘ f =
      inc subset_union_right ∘ g) :
    ∃! k : C(T,↥(upperSlit ∩ lowerSlit)),
      inc inter_subset_left ∘ k = f ∧ inc inter_subset_right ∘ k = g := by
  have e (t) : (f t).val = (g t).val := congrArg Subtype.val (congrFun h t)
  refine ⟨⟨fun t => ⟨(f t).val,(f t).property,(e t).symm ▸ (g t).property⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩,
    ⟨rfl,funext fun t => Subtype.ext (e t)⟩,?_⟩
  exact fun k hk => ContinuousMap.ext fun t => Subtype.ext
    (congrArg (fun p : upperSlit => p.val) (congrFun hk.1 t))
abbrev SlitPullback := @p116_l12

theorem p116_l14 :
    ¬ Injective (fun c : Components ↥(upperSlit ∩ lowerSlit) =>
      (p114_l21 (inc (inter_subset_left : upperSlit ∩ lowerSlit ⊆ upperSlit)) c,
       p114_l21 (inc (inter_subset_right : upperSlit ∩ lowerSlit ⊆ lowerSlit)) c)) := by
  let a : ↥(upperSlit ∩ lowerSlit) := ⟨(-1,0),by rw [p116_l09.1]; norm_num⟩
  let b : ↥(upperSlit ∩ lowerSlit) := ⟨(1,0),by rw [p116_l09.1]; norm_num⟩
  have leg (c : ℝ) (W : Set (ℝ × ℝ)) (h : ∀ p : ℝ × ℝ, p.1 ≠ 0 ∨ p.2 = c → p ∈ W) :
      JoinedIn W a.val b.val := by
    have v (x : ℝ) (hx : x ≠ 0) : JoinedIn W (x,0) (x,c) :=
      JoinedIn.ofLine (f := fun t => (x,t*c)) (by fun_prop) (by simp) (by simp)
        (by rintro _ ⟨t,_,rfl⟩; exact h _ (.inl hx))
    refine ((v (-1) (by norm_num)).trans ?_).trans (v 1 one_ne_zero).symm
    exact JoinedIn.ofLine (f := fun t => (2*t-1,c)) (by fun_prop) (by norm_num) (by norm_num)
      (by rintro _ ⟨t,_,rfl⟩; exact h _ (.inr rfl))
  have u := leg (-1) upperSlit (by intro p hp; unfold upperSlit; simp; grind)
  have v := leg 1 lowerSlit (by intro p hp; unfold lowerSlit; simp; grind)
  intro hi
  have j : Joined a b := (p114_l19 a b).mp (hi (Prod.ext
    (sound u.joined_subtype.somePath) (sound v.joined_subtype.somePath)))
  let p := j.somePath
  let f := fun t => (p t).val.1
  have hf : Continuous f := (continuous_subtype_val.comp p.continuous).fst
  obtain ⟨t,ht⟩ := intermediate_value_univ (a := (0 : I)) (b := 1) hf
    (show (0 : ℝ) ∈ Icc (f 0) (f 1) by simp [f,p,a,b])
  have h := p116_l09.1.le (p t).property
  exact h ht
abbrev SlitPullbackFailure := p116_l14

end Laures.ABasicCourseInTopology.Chapter06
