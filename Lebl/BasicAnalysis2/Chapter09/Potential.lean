import Lebl.BasicAnalysis2.Chapter09.Routes
import Lebl.BasicAnalysis2.Chapter08.Higher

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Topology RealInnerProductSpace Matrix
variable {n : ℕ} {U V : Set (E n)} {ω : Form n} {x y p : E n} {f g : E n → ℝ}
  {a b r : ℝ} {γ : ℝ → E n}

abbrev definition_9_3_2 (f : E n → ℝ) : Form n := part f
abbrev Differential := @definition_9_3_2 -- 83:61-70 Represent the total differential of C¹ data by the coordinate partials.

def PotentialOn (U : Set (E n)) (ω : Form n) (f : E n → ℝ) :=
  ContDiffOn ℝ 1 f U ∧ EqOn (Differential f) ω U

theorem formOfPotential (o : IsOpen U) (h : PotentialOn U ω f) : OneFormOn ω U :=
  fun i => (((scalarCriterion o).mp h.1 i).2).congr fun _ hz =>
    congrFun (h.2 hz).symm i

theorem partialPotential (o : IsOpen U) (w : OneFormOn ω U)
    (h : ∀ x ∈ U, ∀ i, HasPartial f (ω x i) x i) : PotentialOn U ω f := by
  refine ⟨(scalarCriterion o).mpr fun i => ⟨fun x hx => ?_,?_⟩,
    fun x hx => funext fun i => (h x hx i).lineDeriv⟩
  · rw [part,(h x hx i).lineDeriv]; exact h x hx i
  exact (w i).congr fun x hx => (h x hx i).lineDeriv

theorem p085_l54 (o : IsOpen U) (h : PotentialOn U ω f)
    (k : Regular γ a b) (m : MapsTo γ (Icc a b) U) :
    Work ω γ a b = f (γ b)-f (γ a) := by
  obtain ⟨p,v,j,_⟩ := k
  have C := workOn (formOfPotential o h) γ v a b m j
  refine (p077_l53 p.le j C).2.trans (theorem_5_3_1 (F := f ∘ γ)
    (h.1.continuousOn.comp (fun _ ht => (j.1 _ ht).continuousWithinAt) m) ?_
    (lemma_5_2_7 p.le C))
  intro t ht
  have X := Ioo_subset_Icc_self ht
  have l := p041_l24 ((h.1.differentiableOn one_ne_zero).differentiableAt (o.mem_nhds (m X)))
    ((j.1 _ X).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  rw [p020_l18] at l
  dsimp only
  rw [pairing,← h.2 (m X)]
  exact l
abbrev SmoothFundamentalTheorem := @p085_l54 -- 85:54-87 Pair the gradient with the interior velocity and apply Newton–Leibniz.

theorem exercise_9_3_3 (o : IsOpen U) (h : PotentialOn U ω f)
    (k : Pieces γ a b) (m : MapsTo γ (Icc a b) U) :
    Work ω γ a b = f (γ b)-f (γ a) := by
  refine k.induct (P := fun x y => Work ω γ x y = f (γ y)-f (γ x)) ?_
    (fun x y l r j => p085_l54 o h j fun _ ht => m (Icc_subset_Icc l r ht))
  intro x y z l i j r u v
  rw [exercise_9_2_3 (k.restrict l (i.trans j) r) ⟨i,j⟩
    (onImage (formOfPotential o h) fun _ ht => m (Icc_subset_Icc l r ht)),u,v]
  ring
abbrev PiecewiseFundamentalTheorem := @exercise_9_3_3 -- 89:8-10 Telescope the endpoint differences over all regular pieces.

theorem Trip.value (o : IsOpen U) (h : PotentialOn U ω f) (k : Trip ω U x y r) :
    r = f y-f x := by
  obtain ⟨γ,a,b,K,m,rfl,rfl,rfl⟩ := k
  exact exercise_9_3_3 o h K m

theorem potentialIndependent (o : IsOpen U) (h : PotentialOn U ω f) : Independent ω U :=
  fun _ _ _ _ k l => (Trip.value o h k).trans (Trip.value o h l).symm

theorem selected (i : Independent ω U) (h : Trip ω U x y r) : EndpointWork ω U x y = r := by
  have t : ∃ s, Trip ω U x y s := ⟨r,h⟩
  rw [EndpointWork,p083_l17,dif_pos t]
  exact i t.choose_spec h

theorem diagonal (w : OneFormOn ω U) (i : Independent ω U) : EndpointWork ω U x x = 0 := by
  unfold EndpointWork p083_l17
  split
  · next h => have := i h.choose_spec (Trip.reverse w h.choose_spec); linarith
  rfl

theorem p084_l07 (o : IsOpen U) (j : Joined U) (h : PotentialOn U ω f) (hx : x ∈ U) (hy : y ∈ U) :
    EndpointWork ω U x y = f y-f x ∧ f y = f x+EndpointWork ω U x y := by
  suffices H : EndpointWork ω U x y = f y-f x from ⟨H,by rw [H]; ring⟩
  have i := potentialIndependent o h
  rcases j x hx y hy with rfl|⟨γ,a,b,k,m,rfl,rfl⟩
  · rw [diagonal (formOfPotential o h) i,sub_self]
  exact (selected i ⟨γ,a,b,k,m,rfl,rfl,rfl⟩).trans (exercise_9_3_3 o h k m)
abbrev PotentialDifference := @p084_l07 -- 84:7-14 A potential is fixed by the costs from a base point and a single additive constant.

theorem p084_l25 (j : Joined U) (w : OneFormOn ω U) (i : Independent ω U)
    (hp : p ∈ U) (hx : x ∈ U) (t : Trip ω U x y r) :
    EndpointWork ω U p y = EndpointWork ω U p x+r := by
  rcases j p hp x hx with rfl|⟨γ,a,b,k,m,e,d⟩
  · rw [diagonal w i,zero_add,selected i t]
  have v : Trip ω U p x (Work ω γ a b) := ⟨γ,a,b,k,m,e,d,rfl⟩
  rw [selected i v,selected i (Trip.append w v t)]
abbrev ExtendEndpointWork := @p084_l25 -- 84:25-62 Passing through an intermediate point adds the cost of the final segment.

theorem p084_l63 (j : Joined U) (w : OneFormOn ω U) (i : Independent ω U)
    (hp : p ∈ U) (x : E n) (u : Fin n) (l : a < b)
    (m : MapsTo (fun t : ℝ => x+t • axis u) (Icc a b) U) :
    EndpointWork ω U p (x+b • axis u) = EndpointWork ω U p (x+a • axis u)+
      area (fun t => ω (x+t • axis u) u) a b := by
  let L := fun t : ℝ => x+t • axis u
  have V : Velocity L (fun _ => axis u) a b := by
    refine ⟨fun t _ => ?_,continuousOn_const⟩
    simpa [L] using (((hasDerivAt_id' t).smul_const (axis u)).const_add x).hasDerivWithinAt
      (s := Icc a b)
  refine p084_l25 j w i hp (m (left_mem_Icc.mpr l.le)) ⟨L,a,b,
    Regular.pieces ⟨l,_,V,fun _ _ => by simp [axis]⟩,m,rfl,rfl,?_⟩
  simpa [pairing,axis,EuclideanSpace.single_apply,L] using!
    (p077_l53 l.le V (workOn w L _ _ _ m V)).2
abbrev CoordinateSegmentCost := @p084_l63 -- 84:63-85:16 On a coordinate segment only its matching coefficient contributes, with oriented real bounds.

theorem p085_l52 (o : IsOpen U) (j : Joined U) (w : OneFormOn ω U)
    (i : Independent ω U) (hp : p ∈ U) : PotentialOn U ω (EndpointWork ω U p) := by
  refine partialPotential o w fun x hx u => ?_
  let L := fun t : ℝ => x+t • axis u
  have C : Continuous L := by unfold L; fun_prop
  obtain ⟨δ,hδ,M⟩ := Metric.mem_nhds_iff.mp ((C.tendsto 0)
    (o.mem_nhds (show L 0 ∈ U by simpa [L] using hx)))
  let a := -δ/2
  let b := δ/2
  have z : (0:ℝ) ∈ Ioo a b := ⟨by unfold a; linarith,half_pos hδ⟩
  have m : MapsTo L (Icc a b) U := by
    intro t ht; apply M
    simp only [mem_Icc,a,b] at ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith [ht.1,ht.2]
  have H := exercise_5_3_4 ((w u).comp C.continuousOn m)
    (left_mem_Icc.mpr (z.1.trans z.2).le) 0 (Ioo_subset_Icc_self z)
  have d := (H.hasDerivAt (Icc_mem_nhds z.1 z.2)).const_add (EndpointWork ω U p (L a))
  have D := d.congr_of_eventuallyEq (f₁ := fun t => EndpointWork ω U p (L t))
    (eventually_of_mem (isOpen_Ioo.mem_nhds z) fun t ht =>
      p084_l63 j w i hp x u ht.1 (fun _ hu => m (Icc_subset_Icc le_rfl ht.2.le hu)))
  simpa [HasPartial,definition_8_3_8,HasLineDerivAt,L] using D
abbrev EndpointWorkPrimitive := @p085_l52 -- 85:3-53 On a short axis interval the selected cost is an ordinary primitive; continuity of its partials gives C¹.

theorem proposition_9_3_3 (o : IsOpen U) (j : Joined U) (w : OneFormOn ω U) :
    Independent ω U ↔ ∃ f, PotentialOn U ω f := by
  refine ⟨fun i => ?_,fun ⟨_,h⟩ => potentialIndependent o h⟩
  rcases U.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · exact ⟨fun _ => 0,contDiffOn_const,fun _ h => False.elim h⟩
  exact ⟨_,p085_l52 o j w i hp⟩
abbrev ExactIffIndependent := @proposition_9_3_3 -- 84:3-85:90 For a continuous one-form on a path-connected open set, endpoint independence and existence of a C¹ potential are equivalent.

theorem proposition_9_3_4 (o : IsOpen U) (j : Joined U) (w : OneFormOn ω U) :
    (∃ f, PotentialOn U ω f) ↔ ∀ x r, Trip ω U x x r → r = 0 := by
  constructor
  · rintro ⟨f,h⟩ x r k
    rw [Trip.value o h k,sub_self]
  intro h
  exact (proposition_9_3_3 o j w).mp fun x _ _ _ k l => sub_eq_zero.mp (h x _ (p085_l105 w k l))
abbrev ZeroPeriods := @proposition_9_3_4 -- 85:92-86:24 A continuous form on a joined open domain is exact precisely when every closed traversal has zero work.

abbrev definition_9_3_8 (v : E n → E n) (U : Set (E n)) := ContinuousOn v U
abbrev VectorFieldOn := @definition_9_3_8 -- 88:33-37 Continuous vector assignment on the specified set.
def p088_l38 (v : E n → E n) := integral (fun x y => ⟪v x,y⟫)
abbrev FieldWork := @p088_l38 -- 88:38-51 Integrate the Euclidean dot product of field and velocity over the pieces.

theorem p088_l52 (v : E n → E n) : FieldWork v = Work (fun x i => v x i) := by
  have e : (fun x y => ⟪v x,y⟫) = pairing (fun x i => v x i) :=
    funext fun x => funext fun y => p020_l18 _ _
  unfold FieldWork p088_l38 Work definition_9_2_9
  rw [e]
abbrev FieldAsForm := @p088_l52 -- 88:52-60 Expanding the dot product identifies the scalar work with the corresponding one-form integral.

def p088_l67 (v : E n → E n) (U : Set (E n)) := Independent (fun x i => v x i) U
abbrev Conservative := @p088_l67 -- 88:67-69 For a conservative field its work depends only on the endpoints.

theorem p088_l65 (o : IsOpen U) (j : Joined U) {v : E n → E n} (w : VectorFieldOn v U) :
    Conservative v U ↔ ∃ f, ContDiffOn ℝ 1 f U ∧ EqOn (Gradient f) v U := by
  rw [Conservative,p088_l67,proposition_9_3_3 o j (continuousCoords.mp w)]
  apply exists_congr; intro f
  exact and_congr_right fun _ => ⟨fun e _ hx => by ext i; exact congrFun (e hx) i,
    fun e _ hx => funext fun i => congrArg (fun z : E n => z i) (e hx)⟩
abbrev ConservativeGradient := @p088_l65 -- 88:59-66 Under the same domain hypotheses conservative fields are precisely gradients of C¹ functions.

end Lebl.BasicAnalysis2.Chapter09
