import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.LocalElimination
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Sheets

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Metric SheetSelection FiniteProjection Polynomial
open scoped Topology

namespace LocalElimination
variable {m n l : ℕ} {Y : Set (Space (n+1))} {U : Set (Space n)}

/-- A single holomorphic patch suffices to test containment of an
irreducible germ in any subvariety of the prescribed open set. -/
def Witness (p : Space n) (X U : Set (Space n)) :=
  ∃ (k : ℕ) (V : Set (Space k)) (g : Space k → Space n), Chapter00.Domain V ∧
    DifferentiableOn ℂ g V ∧ MapsTo g V (U ∩ X) ∧
    ∀ Z, Subvariety U Z → MapsTo g V Z → Below p X Z

lemma sheet {ι : Type} [Finite ι] {W : Set (Space l)} (o : IsOpen W) (b : W.Nonempty)
    (L : ι → Space l → Space (n+1)) (c : ∀ i, ContinuousOn (L i) W)
    (a : ∀ i, ∀ x ∈ W, EquationsAt (L i x) Y)
    (cover : ∀ x ∈ W, ∃ i, L i x ∈ Y) :
    ∃ i S, IsOpen S ∧ S.Nonempty ∧ S ⊆ W ∧ MapsTo (L i) S Y := by
  classical
  by_contra bad
  have avoid (s : Set ι) (f : s.Finite) :
      ∃ S, IsOpen S ∧ S.Nonempty ∧ S ⊆ W ∧ ∀ i ∈ s, MapsTo (L i) S Yᶜ := by
    induction s, f using Set.Finite.induction_on with
    | empty => exact ⟨W,o,b,Subset.rfl,by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨S,t,ne,sub,h⟩ := ih
      have miss : ¬ MapsTo (L i) S Y := fun m => bad ⟨i,S,t,ne,sub,m⟩
      unfold MapsTo at miss
      push Not at miss
      obtain ⟨x,k,j⟩ := miss
      obtain ⟨D,F,u,y,d,e⟩ := a i x (sub k)
      rw [e _ y] at j
      push Not at j
      obtain ⟨g,m,v⟩ := j
      have outside : ∀ᶠ z in 𝓝 (L i x), z ∉ Y := by
        filter_upwards [u.eventually_mem y,((d g m).differentiableAt
          (u.mem_nhds y)).continuousAt.eventually_ne v] with z hz r
        exact fun zt => r ((e z hz).mp zt g m)
      obtain ⟨T,r,p,q⟩ := _root_.mem_nhds_iff.mp ((t.eventually_mem k).and
        (((c i).continuousAt (o.mem_nhds (sub k))).eventually outside))
      refine ⟨T,p,⟨_,q⟩,fun _ l => sub (r l).1,?_⟩
      rintro j (rfl|m) x l
      · exact (r l).2
      · exact h _ m (r l).1
  obtain ⟨S,_,⟨x,k⟩,sub,h⟩ := avoid univ (finite_univ)
  obtain ⟨j,t⟩ := cover x (sub k)
  exact h j (mem_univ _) k t

lemma liftSheet {V : Set (Space l)} {g : Space l → Space n} {D : Set ℂ}
    {P : Space n → ℂ[X]} (poly : WeierstrassPolynomial U m P)
    (d : IsOpen D) (v : Chapter00.Domain V) (dg : DifferentiableOn ℂ g V)
    (sub : MapsTo g V U)
    (hit : ∀ z ∈ V, ∃ t ∈ D, (P (g z)).eval t = 0 ∧ join (g z,t) ∈ Y)
    (analytic : ∀ z ∈ V, ∀ t ∈ D, EquationsAt (join (g z,t)) Y) :
    ∃ (S : Set (Space l)) (h : Space l → ℂ), Chapter00.Domain S ∧ S ⊆ V ∧
      DifferentiableOn ℂ h S ∧ MapsTo h S D ∧ (∀ z ∈ S, join (g z,h z) ∈ Y) ∧
      ∃ T, IsOpen T ∧ MapsTo h S T ∧
        ∀ z ∈ S, ∀ t ∈ T, (P (g z)).eval t = 0 → t = h z := by
  classical
  obtain ⟨p,a⟩ := v.2.nonempty
  have o := v.1
  let F := fun y : Space l × ℂ => (P (g y.1)).eval y.2
  have diff : DifferentiableOn ℂ F (V ×ˢ D) := by
    intro y hy
    exact (((weier_diff poly D).differentiableAt ((poly.1.prod d).mem_nhds
      ⟨sub hy.1,hy.2⟩)).comp y
      (((dg.differentiableAt (o.mem_nhds hy.1)).comp y differentiableAt_fst).prodMk differentiableAt_snd)).differentiableWithinAt
  have roots (y) (mbr : y ∈ V) : p176_l46 D (fun t => F (y,t)) ⊆ ((P (g y)).roots.toFinset : Set ℂ) :=
    fun _ h => Multiset.mem_toFinset.mpr
      ((mem_roots (poly.2.2.1 _ (sub mbr)).1.ne_zero).mpr h.2)
  have fin (y) (mbr : y ∈ V) := (Finset.finite_toSet _).subset (roots y mbr)
  let c := fun y => (p176_l46 D (fun t => F (y,t))).ncard
  have bound : BddAbove (c '' V) := by
    refine ⟨m,?_⟩
    rintro _ ⟨y,b,rfl⟩
    have le := ncard_le_ncard (roots y b) (Finset.finite_toSet _)
    rw [ncard_coe_finset] at le
    exact le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq (poly.2.2.1 _ (sub b)).2))
  obtain ⟨k,⟨y,b,rfl⟩,max⟩ := bound.exists_isGreatest_of_nonempty
    (show (c '' V).Nonempty from ⟨_,_,a,rfl⟩)
  let A := {t ∈ V | c y ≤ c t}
  have openA : IsOpen A := p179_l03_open o d diff fin (c y)
  have onA (t) (ht : t ∈ A) : (p176_l46 D (fun u => F (t,u))).Finite ∧ c t = c y :=
    ⟨fin t ht.1,le_antisymm (max (mem_image_of_mem c ht.1)) ht.2⟩
  obtain ⟨W,T,α,_,_,w,my,inc,_,images,data⟩ := exercise_6_3_2 openA d
    (diff.mono (Set.prod_mono (show A ⊆ V from inter_subset_left) Subset.rfl))
    (show y ∈ A from ⟨b,le_rfl⟩) onA
  let L := fun j z => join (g z,α j z)
  have into : W ⊆ V := fun _ i => (inc i).1
  have ht (j) (z) (i : z ∈ W) : α j z ∈ D := ((images z i).symm.subset (mem_range_self j)).1
  have cont (j) : ContinuousOn (L j) W := join_diff.continuous.comp_continuousOn
    ((dg.continuousOn.mono into).prodMk (data j).2.2.2.1.continuousOn)
  have cover (z) (i : z ∈ W) : ∃ j, L j z ∈ Y := by
    obtain ⟨t,m,r,h⟩ := hit z (into i)
    obtain ⟨j,e⟩ := (images z i).subset (show t ∈ p176_l46 D (fun s => F (z,s)) from ⟨m,r⟩)
    exact ⟨j,by simpa [L,e] using h⟩
  obtain ⟨j,S,u,⟨x,i⟩,b,grows⟩ := sheet w.1 w.2.nonempty L cont
    (fun j z h => analytic z (into h) _ (ht j _ h)) cover
  obtain ⟨r,rp,small⟩ := Metric.mem_nhds_iff.mp (u.mem_nhds i)
  refine ⟨_,α j,⟨isOpen_ball,isConnected_ball rp⟩,small.trans (b.trans into),
    (data j).2.2.2.1.mono (small.trans b),fun _ h => ht j _ (b (small h)),fun _ h => grows (small h),
    T j,(data j).1,fun _ h => (data j).2.2.1 (b (small h)),?_⟩
  intro z hz t ht root
  obtain ⟨_,nz,eq⟩ := (data j).2.2.2.2.2 _ (b (small hz)) t ht
  change F (z,t) = 0 at root
  rw [eq] at root
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (mul_eq_zero.mp root |>.resolve_left nz))


def TestsAt (n : ℕ) := ∀ (X U : Set (Space n)), EquationsAt 0 X → 0 ∈ X →
  (VanishingIdeal 0 X).IsPrime → IsOpen U → 0 ∈ U → Witness 0 X U

lemma around {p : Space n} {X : Set (Space n)} (a : EquationsAt p X) :
    ∀ᶠ z in 𝓝 p, EquationsAt z X := by
  obtain ⟨V,F,o,i,d,e⟩ := a
  exact (o.eventually_mem i).mono fun _ k => ⟨V,F,o,k,d,e⟩

lemma adapted (ih : TestsAt n) {B : Set (Space (n+1))}
    (a : EquationsAt 0 Y) (m : 0 ∈ Y) (prime : (VanishingIdeal 0 Y).IsPrime)
    (o : IsOpen B) (b : 0 ∈ B)
    (iso : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0) :
    Witness 0 Y B := by
  classical
  obtain ⟨A⟩ := prepare m a iso
  obtain ⟨r,pos,s⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((join_lim.eventually ((around a).and (o.eventually_mem b))).and A.equations)
  let K := closedBall (0:ℂ) r
  let D := ball (0:ℂ) r
  have h : ∀ᶠ u : Space n × ℂ in 𝓝 0, u.2 ∈ D :=
    continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem (mem_ball_self pos))
  obtain ⟨U,sub,op,origin⟩ := _root_.mem_nhds_iff.mp
    (((isOpen_ball.eventually_mem (mem_ball_self pos : (0:Space n) ∈ ball 0 r)).and
      (A.distinguished.1.eventually_mem A.distinguished.2.1)).and
        ((A.small h).and (A.liftNear h)))
  have box {x} (i : x ∈ U) {t} (j : t ∈ K) := s (show (x,t) ∈ closedBall 0 r by
    rw [mem_closedBall,Prod.dist_eq]; exact max_le (le_of_lt (sub i).1.1) j)
  have pr : (VanishingIdeal 0 A.lower).IsPrime := by
    rw [downstairs A]; exact prime.comap _
  obtain ⟨l,V,g,v,d,into,test⟩ := ih _ U A.baseAnalytic (A.origin m) pr op origin
  have maps : MapsTo g V U := fun _ i => (into i).1
  obtain ⟨S,f,w,inc,df,fD,inside,_⟩ := liftSheet (D := D) (Y := Y) A.distinguished isOpen_ball
    v d (fun _ i => (sub (maps i)).1.2)
    (fun z i => by
      obtain ⟨t,mem,root,j⟩ := (sub (maps i)).2.2 (into i).2
      exact ⟨t,j,root,mem⟩)
    (fun _ i _ j => (box (maps i) (ball_subset_closedBall j)).1.1)
  let L := fun z => join (g z,f z)
  refine ⟨l,S,L,w,join_diff.differentiableOn.comp ((d.mono inc).prodMk df)
    (mapsTo_univ _ _),fun z i => ⟨(box (maps (inc i)) (ball_subset_closedBall (fD i))).1.2,
      inside z i⟩,?_⟩
  intro Z cut all
  let E := imageOver (Y ∩ Z) K
  have proj : Subvariety U (U ∩ E) := by
    refine ⟨op,inter_subset_left,?_⟩
    intro x i
    have eq : EquationsAt x E := by
      apply project (isCompact_closedBall _ _)
      · exact fun _ j => meet_equations (box i j).1.1 (cut.2.2 _ (box i j).1.2)
      · intro t j z
        have k : t ∈ D := (sub i).2.1 t (((box i j).2.mp z.1).1)
        exact mem_of_superset (isOpen_ball.mem_nhds k) ball_subset_closedBall
      exact (Finset.finite_toSet (A.poly x).roots.toFinset).subset fun t j =>
        Multiset.mem_toFinset.mpr ((mem_roots
          (A.distinguished.2.2.1 x (sub i).1.2).1.ne_zero).mpr (((box i j.1).2.mp j.2.1).1))
    exact changeSet eq ((op.eventually_mem i).mono fun _ k => (and_iff_right k).symm)
  have on : MapsTo g V (U ∩ E) :=
    exercise_6_5_5 v d maps proj w.1 w.2.nonempty inc fun z i =>
      ⟨maps (inc i),_,ball_subset_closedBall (fD i),inside _ i,all i⟩
  have lower := test _ proj on
  apply sameGerm a m iso prime (cut.2.2 0 b)
  intro p h
  have lim : Tendsto (@base n) (𝓝 0) (𝓝 0) := by simpa using base.continuous.tendsto (0:Space (n+1))
  filter_upwards [A.projectNear,lim.eventually lower,lim.eventually (A.small (join_lim.eventually h))]
    with z hz above small
  intro i
  obtain ⟨u,t,j,y⟩ := above (hz i)
  exact ⟨_,y,base_join _ _,small _ (((box u j).2.mp y.1).1)⟩


lemma coordinates {X U : Set (Space n)} {p : Space n} (a : EquationsAt p X)
    (m : p ∈ X) (prime : (VanishingIdeal p X).IsPrime) (o : IsOpen U) (b : p ∈ U)
    (T : Space n ≃ Space n) (c : T 0 = p) (d : Differentiable ℂ T)
    (e : Differentiable ℂ T.symm)
    (test : EquationsAt 0 (T ⁻¹' X) → 0 ∈ T ⁻¹' X → (VanishingIdeal 0 (T ⁻¹' X)).IsPrime →
      IsOpen (T ⁻¹' U) → 0 ∈ T ⁻¹' U → Witness 0 (T ⁻¹' X) (T ⁻¹' U)) :
    Witness p X U := by
  subst p
  have l : Tendsto T.symm (𝓝 (T 0)) (𝓝 0) := by simpa using e.continuous.tendsto (T 0)
  let φ := Chapter06.pull T.symm l (Eventually.of_forall e)
  have eq : VanishingIdeal 0 (T ⁻¹' X) = (VanishingIdeal (T 0) X).comap φ := by
    ext u
    obtain ⟨f,h,rfl⟩ := represent u
    change (∀ᶠ z in 𝓝 0, T z ∈ X → f z = 0) ↔ ∀ᶠ x in 𝓝 (T 0), x ∈ X → f (T.symm x) = 0
    constructor
    · exact fun g => (l.eventually g).mono fun x j t => j (by simpa using t)
    intro g
    filter_upwards [(d.continuous.tendsto 0).eventually g] with z j
    simpa using j
  obtain ⟨k,V,g,v,dg,into,w⟩ := test (pull a d) m (by rw [eq]; exact prime.comap _)
    (o.preimage d.continuous) b
  refine ⟨k,V,T ∘ g,v,d.comp_differentiableOn dg,into,?_⟩
  intro Z cut all
  have pre : Subvariety (T ⁻¹' U) (T ⁻¹' Z) :=
    ⟨o.preimage d.continuous,preimage_mono cut.2.1,fun _ i => pull (cut.2.2 _ i) d⟩
  filter_upwards [l.eventually (w _ pre all)] with x i
  simpa using i

lemma interiorCase {X B : Set (Space n)} {p : Space n} (h : X ∈ 𝓝 p)
    (o : IsOpen B) (b : p ∈ B) : Witness p X B := by
  obtain ⟨r,pos,s⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds b) h)
  refine ⟨n,_,id,⟨isOpen_ball,isConnected_ball pos⟩,differentiableOn_id,s,?_⟩
  exact fun _ _ all => (isOpen_ball.eventually_mem (mem_ball_self pos)).mono fun _ i _ => all i

lemma testAll (n : ℕ) : TestsAt n := by
  induction n with
  | zero =>
    intro X U _ m _ o b
    exact interiorCase (Filter.univ_mem' fun z => (Subsingleton.elim z 0).symm ▸ m) o b
  | succ n ih =>
    intro X U a m prime o b
    by_cases h : X ∈ 𝓝 0
    · exact interiorCase h o b
    obtain ⟨f,eq,ne⟩ := AdaptedCylinder.equationAtBoundary a h
    obtain ⟨A,c,d,e,_,k,_,ord⟩ := AdaptedCylinder.coordinates
      (eq.mono fun _ t => t.1) (eq.self_of_nhds.2 m) ne
    let T := AdaptedCylinder.split.trans A
    have center : T 0 = 0 := by
      change A (AdaptedCylinder.split 0) = 0
      rwa [show @AdaptedCylinder.split n 0 = 0 from Prod.ext (map_zero _) rfl]
    refine coordinates a m prime o b T center (d.comp AdaptedCylinder.split_diff)
      (join_diff.comp e) (fun u v w i j => adapted ih u v w i j ?_)
    let axis := fun t : ℂ => A (0,t)
    have diff : Differentiable ℂ axis := d.comp (f := fun t : ℂ => ((0:Space n),t)) (by fun_prop)
    have l : Tendsto axis (𝓝 0) (𝓝 0) := by
      simpa [show axis 0 = 0 from c] using diff.continuous.tendsto 0
    have an : AnalyticAt ℂ (f ∘ axis) 0 :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((l.eventually eq).mono fun _ t => t.1.comp _ (diff _))
    have away := an.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun i => by
      have t := analyticOrderAt_eq_top.mpr i
      change analyticOrderAt (fun w => f (A (0,w))) 0 = ⊤ at t
      rw [ord] at t
      exact ENat.coe_ne_top _ t)
    filter_upwards [eventually_nhdsWithin_iff.mp away,l.eventually eq] with t nz h
    intro y
    by_contra r
    apply nz r
    apply h.2
    simpa [T,FiniteProjection.join,axis] using y

lemma existence {p : Space n} {X U : Set (Space n)} (a : EquationsAt p X) (m : p ∈ X)
    (irr : ¬ definition_6_7_1 X p) (o : IsOpen U) (b : p ∈ U) : Witness p X U :=
  coordinates a m (exercise_6_7_1_forward a m irr) o b (Equiv.addRight p)
    (zero_add p) (by change Differentiable ℂ (fun x => x+p); fun_prop)
    (by change Differentiable ℂ (fun x => x-p); fun_prop) (testAll n _ _)

end LocalElimination


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
