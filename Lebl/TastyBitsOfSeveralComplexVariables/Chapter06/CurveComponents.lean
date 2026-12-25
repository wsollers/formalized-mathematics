import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularSeparation
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularComponents
import Mathlib.Analysis.Complex.AbsMax
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.CurveNormalization

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace LineLift

variable {n k : ℕ} {U X Y : Set (Space n)} {q : Space n}

/-- Select a global irreducible component through q, retaining
a regular point of the original variety and all its nearby points. -/
lemma component (a : Subvariety U X) (m : q ∈ X) :
    ∃ Y ⊆ X, Subvariety U Y ∧ q ∈ Y ∧ IsConnected (Reg Y) ∧
      ∃ z ∈ Reg X, Y =ᶠ[𝓝 z] X := by
  obtain ⟨s,data,ir⟩ := proposition_6_7_3 (a.2.2 q (a.2.1 m))
  obtain ⟨T,i,h⟩ := data.2.self_of_nhds.mp m
  obtain ⟨x,r,witness⟩ := RegularSeparation.pieceWitness data ir i
  -- The relative closure of this regular component contains q by
  -- the witness property, and is analytic by the proof on p. 194.
  let C := connectedComponentIn (Reg X) x
  let H := interior {z | z ∈ X → z ∈ C}
  let D := interior {z | z ∈ X → z ∉ C}
  have sub : C ⊆ Reg X := connectedComponentIn_subset _ _
  have reg : Reg X ⊆ X := by rintro _ ⟨_,g⟩; exact g.1
  have near (z) (j : z ∈ C) : z ∈ H := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (RegularComponents.nearComponent (sub j)).mono fun _ t m =>
      (connectedComponentIn_eq j).symm.subset (t m)
  have split : Reg X ⊆ H ∪ D := by
    intro z j
    by_cases b : z ∈ C
    · exact Or.inl (near z b)
    right
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [RegularComponents.nearComponent j] with y u
    exact fun l hit => b ((connectedComponentIn_eq hit).symm.subset
      ((connectedComponentIn_eq (u l)).subset (mem_connectedComponentIn j)))
  have dis : ∀ z ∈ Reg X, z ∈ H → z ∉ D :=
    fun _ j b d => interior_subset d (reg j) (interior_subset b (reg j))
  have id : Reg X ∩ H = C :=
    Subset.antisymm (fun _ t => interior_subset t.2 (reg t.1)) (fun z j => ⟨sub j,near z j⟩)
  let Z := U ∩ closure C
  have analytic : Subvariety U Z := by
    have b := RegularSeparation.analytic a isOpen_interior isOpen_interior dis split
    rw [id] at b
    exact b
  have inside : Z ⊆ X := fun _ j => p183_l15 a ⟨j.1,closure_mono (sub.trans reg) j.2⟩
  have center : x ∈ C := mem_connectedComponentIn r
  have limit := (witness H D isOpen_interior isOpen_interior dis split (near x center)).self_of_nhds h
  rw [id] at limit
  have same (z) (j : z ∈ C) : Z =ᶠ[𝓝 z] X := by
    filter_upwards [isOpen_interior.eventually_mem (near z j)] with y t
    exact propext ⟨fun w => inside w,fun w => ⟨a.2.1 w,subset_closure (interior_subset t w)⟩⟩
  have part : C ⊆ Reg Z := by
    intro z j
    obtain ⟨l,g⟩ := sub j
    exact ⟨l,graph_germ (same z j).symm g⟩
  have dense : Reg Z ⊆ closure C := by rintro _ ⟨_,g⟩; exact g.1.2
  exact ⟨Z,inside,analytic,⟨a.2.1 m,limit⟩,
    (isConnected_connectedComponentIn_iff.mpr r).subset_closure part dense,x,r,same x center⟩

lemma avoidsFiber {E : Type} {f : Space n → E} (fin : {z ∈ Y | f z = f q}.Finite) :
    ∀ᶠ z in 𝓝 q, z ∈ Y → f z = f q → z = q := by
  have off : q ∉ {z ∈ Y | f z = f q} \ {q} := fun h => h.2 rfl
  filter_upwards [(fin.sdiff.isClosed.isOpen_compl).eventually_mem off] with z t
  exact fun j e => by_contra fun ne => t ⟨⟨j,e⟩,ne⟩

/-- Otherwise the scalar projection on the chart has an isolated zero
after centering, contrary to Exercise 1.2.21. -/
lemma atMostOne {l : ℕ} (g : GraphAt Y q l) {f : Space n → ℂ}
    (hol : Differentiable ℂ f) (fin : {z ∈ Y | f z = f q}.Finite) : l ≤ 1 := by
  by_contra! large
  obtain ⟨member,i,b,d,u⟩ := g
  let x := axes i q
  have center := u.self_of_nhds member
  have lim : Tendsto b (𝓝 x) (𝓝 q) := by
    simpa only [center] using d.self_of_nhds.1.continuousAt.tendsto
  obtain ⟨r,rp,j⟩ := Metric.mem_nhds_iff.mp (d.and (lim.eventually (avoidsFiber fin)))
  have diff : DifferentiableOn ℂ (fun y => f (b y) - f q) (ball x r) :=
    fun y t => (((hol _).comp _ (j t).1.1).sub_const _).differentiableWithinAt
  have acc := exercise_1_2_21 large isOpen_ball (of_joint isOpen_ball diff)
    (mem_ball_self rp) (by simp [x,center])
  obtain ⟨y,e,ne,t⟩ := (acc.and_eventually (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ y in 𝓝 x, y ∈ ball x r from ball_mem_nhds _ rp).filter_mono nhdsWithin_le_nhds))).exists
  have eq := (j t).2 (j t).1.2.1 (sub_eq_zero.mp e)
  exact ne ((j t).1.2.2.symm.trans (congrArg (axes i) eq))

lemma positiveDimension {l : ℕ} (g : GraphAt Y q l)
    (acc : ¬ ∀ᶠ z in 𝓝 q, z ∈ Y → z = q) : 0 < l := by
  by_contra! zero
  have e : l = 0 := Nat.eq_zero_of_le_zero zero
  subst l
  obtain ⟨m,i,b,_,u⟩ := g
  apply acc
  filter_upwards [u] with z h
  exact fun j => (h j).symm.trans ((congrArg b (Subsingleton.elim _ _)).trans (u.self_of_nhds m))

/-- Through a point on a pure curve choose a nonisolated irreducible
germ and use the parametrization by an injective disc on p. 195. -/
lemma discThrough (a : EquationsAt q Y) (member : q ∈ Y) (pureY : PureDimension Y 1)
    {f : Space n → ℂ} (hol : Differentiable ℂ f) (finite : ∀ x ∈ Y, {z ∈ Y | f z = f x}.Finite) :
    ∃ γ : ℂ → Space n, γ 0 = q ∧
      ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ γ t ∧ γ t ∈ Y ∧ (t ≠ 0 → γ t ≠ q) := by
  classical
  obtain ⟨s,data,_⟩ := proposition_6_7_3 a
  have nonisolated : ∃ T ∈ s, ¬ ∀ᶠ z in 𝓝 q, z ∈ T → z = q := by
    by_contra! all
    have iso : ∀ᶠ z in 𝓝 q, z ∈ Y → z = q := by
      filter_upwards [data.2,(eventually_all_finset s).mpr all] with z e j
      intro m
      obtain ⟨T,i,t⟩ := e.mp m
      exact j T i t
    have g := p185_l20 member iso
    exact zero_ne_one (exercise_6_5_6 g (pureY _ ⟨0,g⟩))
  obtain ⟨T,i,acc⟩ := nonisolated
  obtain ⟨ana,point,irr⟩ := data.1 T i
  obtain ⟨l,dim⟩ := PureEnvelope.localDim ana point
  have below : ∀ᶠ z in 𝓝 q, z ∈ T → z ∈ Y := data.below i
  have positive : 0 < l := by
    by_contra! zero
    have e := Nat.eq_zero_of_le_zero zero
    subst l
    obtain ⟨L,s,r,d,P,box⟩ := PureEnvelope.cylinder ana dim
    have lim : Tendsto (fun z => (L.symm (z-q)).2) (𝓝 q) (𝓝 0) := by
      simpa using (show Continuous (fun z => (L.symm (z-q)).2) by fun_prop).tendsto q
    apply acc
    filter_upwards [lim.eventually (isOpen_ball.eventually_mem
      (mem_ball_self box.fiberPositive))] with z b
    let y := L.symm (z-q)
    have id : q + L y = z := by simp [y,add_comm q]
    have base : y.1 = 0 := Subsingleton.elim _ _
    intro m
    have height : y.2 = 0 := box.central _ b (by rw [← base,Prod.mk.eta,id];exact m)
    rw [← id,show y = 0 from Prod.ext base height,map_zero,add_zero]
  obtain ⟨z,j,g⟩ := mem_closure_iff_nhds.mp
    (show q ∈ closure {z | GraphAt T z l} from dim.2.1) _ below.eventually_nhds
  obtain ⟨V,sub,o,v⟩ := _root_.mem_nhds_iff.mp j
  have graph : GraphAt (T ∩ V) z l := graph_germ
    ((o.eventually_mem v).mono fun _ m => propext (and_iff_left m).symm) g
  have upper := atMostOne graph hol ((finite z (sub v g.1)).subset
    fun _ h => ⟨sub h.1.2 h.1.1,h.2⟩)
  have eq : l = 1 := le_antisymm upper positive
  subst l
  obtain ⟨r,pos,γ,c,d,embed,inT,_⟩ := p195_l07 ana dim irr
  have center := mem_ball_self (x := (0:ℂ)) pos
  have lim : Tendsto γ (𝓝 0) (𝓝 q) := by
    simpa [c] using d.continuousOn.continuousAt (isOpen_ball.mem_nhds center) |>.tendsto
  refine ⟨γ,c,?_⟩
  filter_upwards [isOpen_ball.eventually_mem center,lim.eventually below] with t h j
  refine ⟨d.differentiableAt (isOpen_ball.mem_nhds h),j (inT (mem_image_of_mem γ h)),?_⟩
  intro ne same
  exact ne (congrArg Subtype.val (embed.injective
    (show γ (⟨t,h⟩ : ball (0:ℂ) r).val = γ (⟨0,center⟩ : ball (0:ℂ) r).val from same.trans c.symm)))

/-- A local minimum of the modulus of a finite scalar projection
away from zero contradicts maximum modulus on a disc through it. -/
lemma minimum (a : EquationsAt q Y) (member : q ∈ Y) (pureY : PureDimension Y 1)
    {f : Space n → ℂ} (hol : Differentiable ℂ f) (finite : ∀ x ∈ Y, {z ∈ Y | f z = f x}.Finite)
    (least : ∀ z ∈ Y, ‖f q‖ ≤ ‖f z‖) : f q = 0 := by
  by_contra ne
  obtain ⟨γ,c,path⟩ := discThrough a member pureY hol finite
  have lim : Tendsto γ (𝓝 0) (𝓝 q) := by
    simpa [c] using path.self_of_nhds.1.continuousAt.tendsto
  let g (t : ℂ) := (f (γ t))⁻¹
  have diff : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ g t := by
    filter_upwards [path,lim.eventually ((hol q).continuousAt.eventually_ne ne)] with t j nz
    exact ((hol _).comp _ j.1).inv nz
  have max : IsLocalMax (norm ∘ g) 0 := by
    filter_upwards [path] with t j
    change ‖(f (γ t))⁻¹‖ ≤ ‖(f (γ 0))⁻¹‖
    rw [c,norm_inv,norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr ne) (least _ j.2.1)
  have eq := Complex.eventually_eq_of_isLocalMax_norm diff max
  have good := path.and (eq.and (lim.eventually (avoidsFiber (finite q member))))
  obtain ⟨t,u,j,e,b⟩ := (eventually_mem_nhdsWithin.and
    (good.filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
  exact j.2.2 u (b j.2.1 ((inv_injective e).trans (congrArg f c)))

end LineLift
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
