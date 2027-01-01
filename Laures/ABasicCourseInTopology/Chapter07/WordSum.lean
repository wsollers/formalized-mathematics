import Laures.ABasicCourseInTopology.Chapter07.RimWords
import Laures.ABasicCourseInTopology.Chapter07.Amalgamation
import Laures.ABasicCourseInTopology.Chapter07.Based
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set CategoryTheory
open scoped unitInterval

section
variable {W U V X T : Type} [Group W] [Group U] [Group V] [Group X] [Group T]
  {a : W →* U} {b : W →* V} {i : U →* X} {j : V →* X} {k : U →* T} {l : V →* T}

/-- Pushouts of the same diagram agree compatibly with the two inclusions. -/
theorem GroupPushout.agree (P : GroupPushout a b i j) (Q : GroupPushout a b k l) :
    ∃ E : X ≃* T, (∀ u, E (i u) = k u) ∧ ∀ v, E (j v) = l v := by
  obtain ⟨f,⟨fi,fj⟩,_⟩ := P.desc k l Q.comm
  obtain ⟨g,⟨gk,gl⟩,_⟩ := Q.desc i j P.comm
  have gf : g.comp f = MonoidHom.id X := P.ext
    (by rw [MonoidHom.comp_assoc,fi,gk]; rfl) (by rw [MonoidHom.comp_assoc,fj,gl]; rfl)
  have fg : f.comp g = MonoidHom.id T := Q.ext
    (by rw [MonoidHom.comp_assoc,gk,fi]; rfl) (by rw [MonoidHom.comp_assoc,gl,fj]; rfl)
  exact ⟨{ toFun := f, invFun := g, map_mul' := f.map_mul,
           left_inv := DFunLike.congr_fun gf, right_inv := DFunLike.congr_fun fg },
    DFunLike.congr_fun fi,DFunLike.congr_fun fj⟩
end

/-- Van Kampen for two open sets with simply connected overlap, with both inclusions. -/
theorem meetIso {M F G : Type} [TopologicalSpace M] [Group F] [Group G] {U V : Set M}
    (o : TwoOpen U V) (x : ↥(U ∩ V)) [SimplyConnectedSpace ↥(U ∩ V)]
    (φ : FundamentalGroup ↥U (inc inter_subset_left x) ≃* F)
    (ψ : FundamentalGroup ↥V (inc inter_subset_right x) ≃* G) :
    ∃ E : FundamentalGroup M x.val ≃* Monoid.Coprod F G,
      (∀ g, E (FundamentalGroup.map (into U) (inc inter_subset_left x) g) = Monoid.Coprod.inl (φ g)) ∧
      ∀ h, E (FundamentalGroup.map (into V) (inc inter_subset_right x) h) = Monoid.Coprod.inr (ψ h) := by
  obtain ⟨A,Al,Ar⟩ := (corollary_7_2_7 o x PathConnectedSpace.joined).agree
    (example_7_2_3_trivial (FundamentalGroup.map (inc inter_subset_left) x)
      (FundamentalGroup.map (inc (inter_subset_right (s := U) (t := V))) x))
  exact ⟨A.trans (φ.coprodCongr ψ),fun g => congrArg (φ.coprodCongr ψ) (Al g),
    fun h => congrArg (φ.coprodCongr ψ) (Ar h)⟩

theorem unionJoined {M : Type*} [TopologicalSpace M] {U V : Set M} (o : TwoOpen U V)
    (x : ↥(U ∩ V)) [PathConnectedSpace ↥U] [PathConnectedSpace ↥V] : PathConnectedSpace M := by
  have join (n : M) : Joined x.val n := by
    rcases o.mem n with h|h
    · exact ⟨(PathConnectedSpace.somePath (inc inter_subset_left x) (⟨n,h⟩ : ↥U)).map
        (into U).continuous⟩
    · exact ⟨(PathConnectedSpace.somePath (inc inter_subset_right x) (⟨n,h⟩ : ↥V)).map
        (into V).continuous⟩
  exact ⟨⟨x.val⟩,fun n m => (join n).symm.trans (join m)⟩

/-- Path connectedness passes backward along a homotopy equivalence. -/
theorem joinedAcross {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (E : A ≃ₕ B)
    [PathConnectedSpace B] : PathConnectedSpace A := by
  obtain ⟨H⟩ := E.left_inv
  have toward (a : A) : _root_.Joined (E.invFun (E.toFun a)) a :=
    ⟨⟨⟨fun t => H (t,a),by fun_prop⟩,H.apply_zero a,H.apply_one a⟩⟩
  refine ⟨⟨E.invFun (Classical.arbitrary B)⟩,fun a b => ?_⟩
  exact (toward a).symm.trans (_root_.Joined.trans
    ⟨(PathConnectedSpace.somePath (E.toFun a) (E.toFun b)).map E.invFun.continuous⟩ (toward b))

/-- Loops in two open sets that meet in a simply connected set concatenate to the product
of their words in the free product. -/
theorem meetWords {M F G : Type} [TopologicalSpace M] [Group F] [Group G] {U V : Set M}
    (o : TwoOpen U V) (x : ↥(U ∩ V)) [SimplyConnectedSpace ↥(U ∩ V)]
    {γ : Path (inc inter_subset_left x) (inc inter_subset_left x)}
    {δ : Path (inc inter_subset_right x) (inc inter_subset_right x)} {w : F} {v : G}
    (R : Spells γ w) (S : Spells δ v) :
    Spells (Path.trans (γ.map (into U).continuous : Path x.val x.val)
      (δ.map (into V).continuous : Path x.val x.val))
      (Monoid.Coprod.inr v * Monoid.Coprod.inl w : Monoid.Coprod F G) := by
  obtain ⟨φ,hφ⟩ := R
  obtain ⟨ψ,hψ⟩ := S
  let P := corollary_7_2_7 o x PathConnectedSpace.joined
  let Q := example_7_2_3_trivial (FundamentalGroup.map (inc inter_subset_left) x)
    (FundamentalGroup.map (inc (inter_subset_right (s := U) (t := V))) x)
  obtain ⟨A,Al,Ar⟩ := P.agree Q
  let E : FundamentalGroup M x.val ≃* Monoid.Coprod F G := A.trans (φ.coprodCongr ψ)
  refine ⟨E,?_⟩
  let g : FundamentalGroup ↥U (inc inter_subset_left x) := ⟦γ⟧
  let h : FundamentalGroup ↥V (inc inter_subset_right x) := ⟦δ⟧
  let g' : FundamentalGroup M x.val := FundamentalGroup.map (into U) _ g
  let h' : FundamentalGroup M x.val := FundamentalGroup.map (into V) _ h
  have q : (⟦Path.trans (γ.map (into U).continuous : Path x.val x.val)
      (δ.map (into V).continuous : Path x.val x.val)⟧ : FundamentalGroup M x.val) =
      h' * g' := rfl
  refine (congrArg E q).trans ?_
  rw [map_mul]
  have l : E g' = Monoid.Coprod.inl w := by
    refine (congrArg (φ.coprodCongr ψ) (Al g)).trans ?_
    exact congrArg Monoid.Coprod.inl hφ
  have r : E h' = Monoid.Coprod.inr v := by
    refine (congrArg (φ.coprodCongr ψ) (Ar h)).trans ?_
    exact congrArg Monoid.Coprod.inr hψ
  rw [l,r]

theorem contractRetract {Z C : Type*} [TopologicalSpace Z] [TopologicalSpace C]
    [ContractibleSpace C] (f : C(Z,C)) (g : C(C,Z)) (h : ∀ z, g (f z) = z) :
    ContractibleSpace Z := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  have q : (g.comp ((ContinuousMap.id C).comp f)) = ContinuousMap.id Z := ContinuousMap.ext h
  rw [← q]
  exact ((id_nullhomotopic C).comp_left f).comp_right g

/-- A circle with one point removed is contractible. -/
instance cutCircle : ContractibleSpace (Without (-1 : Circle)) := by
  have half : Circle.exp Real.pi = -1 := Circle.ext (by
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]; rfl)
  have lt (z : Without (-1 : Circle)) : Complex.arg z.val < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) fun k => z.property (by
      rw [← Circle.exp_arg z.val,k,half])
  letI : ContractibleSpace (Ioo (-Real.pi) Real.pi) :=
    (convex_Ioo _ _).contractibleSpace ⟨0,by constructor <;> linarith [Real.pi_pos]⟩
  refine contractRetract (C := Ioo (-Real.pi) Real.pi)
    ⟨fun z => ⟨Complex.arg z.val,Complex.neg_pi_lt_arg _,lt z⟩,?_⟩
    ⟨fun t => ⟨Circle.exp t.val,fun k => ?_⟩,?_⟩ fun z => ?_
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z => ?_) _
    refine (Complex.continuousAt_arg ?_).comp
      (Continuous.continuousAt (by fun_prop : Continuous fun z : Without (-1 : Circle) =>
        (z.val : ℂ)))
    exact Complex.mem_slitPlane_iff_arg.mpr ⟨(lt z).ne,Circle.coe_ne_zero _⟩
  · have a := Circle.arg_exp t.property.1 t.property.2.le
    rw [k,← half,Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at a
    exact t.property.2.ne a.symm
  · exact (Circle.exp.continuous.comp continuous_subtype_val).subtype_mk _
  · exact Subtype.ext (Circle.exp_arg z.val)

end Laures.ABasicCourseInTopology.Chapter07
