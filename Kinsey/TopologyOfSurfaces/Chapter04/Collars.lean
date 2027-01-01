import Kinsey.TopologyOfSurfaces.Chapter04.Sums
import Kinsey.TopologyOfSurfaces.Chapter04.Capping

/-! Sums along discs which sit at half radius inside larger discs are again surfaces. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc

variable {X Y A B G S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace G]

lemma round_iff {n : ℕ} {x : X} :
    RoundAt n x ↔ ∃ f : Chapter02.Point n → X, IsOpenEmbedding f ∧ x ∈ range f := by
  rw [p071_l04]
  constructor
  · rintro ⟨U,hU,hx,⟨e⟩⟩
    exact ⟨Subtype.val ∘ e.symm,hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding,
      e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩
  · rintro ⟨f,hf,hx⟩
    exact ⟨range f,hf.isOpen_range,hx,⟨hf.toIsEmbedding.toHomeomorph.symm⟩⟩

lemma round_push {n : ℕ} {f : X → Y} (hf : IsOpenEmbedding f) {x : X} (h : RoundAt n x) :
    RoundAt n (f x) := by
  obtain ⟨g,hg,y,rfl⟩ := round_iff.mp h
  exact round_iff.mpr ⟨f ∘ g,hf.comp hg,y,rfl⟩

lemma round_pull {n : ℕ} {O T : Set X} (hO : IsOpen O) (OT : O ⊆ T) (x : T) (hx : x.val ∈ O)
    (h : RoundAt n x.val) : RoundAt n x := by
  obtain ⟨g,hg,y,hy⟩ := round_iff.mp h
  have hV : IsOpen (g ⁻¹' O) := hO.preimage hg.continuous
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp hV y (by change g y ∈ O; rw [hy]; exact hx)
  let u := OpenPartialHomeomorph.univBall y r
  have us : u.source = univ := OpenPartialHomeomorph.univBall_source y r
  have ut : u.target = ball y r := OpenPartialHomeomorph.univBall_target y r0
  have hu : IsOpenEmbedding u := u.to_isOpenEmbedding us
  have inT (z) : g (u z) ∈ T := OT (hr (ut ▸ u.map_source (us ▸ mem_univ z)))
  have gu := hg.comp hu
  refine round_iff.mpr ⟨fun z => ⟨g (u z),inT z⟩,⟨gu.toIsEmbedding.codRestrict _ inT,?_⟩,0,
    Subtype.ext ?_⟩
  · convert gu.isOpen_range.preimage (continuous_subtype_val (p := fun z => z ∈ T)) using 1
    ext z
    exact exists_congr fun w => Subtype.ext_iff
  · change g (OpenPartialHomeomorph.univBall y r 0) = _
    rw [OpenPartialHomeomorph.univBall_apply_zero,hy]

lemma round_plane {O : Set ℂ} (hO : IsOpen O) (z : O) : RoundAt 2 z := by
  let e : ℂ ≃L[ℝ] Chapter02.Point 2 := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Chapter02.Point,Chapter02.p013_l25])
  exact round_pull hO subset_rfl z z.property (round_iff.mpr ⟨e.symm,e.symm.toHomeomorph.isOpenEmbedding,
    e.symm.surjective z.val⟩)

/-- Two closed pieces meeting exactly along matched points of their seams. -/
structure RimJoined (a : S → A) (b : S → B) (i : A → G) (j : B → G) : Prop where
  quot : IsQuotientMap (Sum.elim i j)
  left : Injective i
  right : Injective j
  meet : ∀ x y, i x = j y ↔ ∃ s, x = a s ∧ y = b s

namespace RimJoined
variable {a : S → A} {b : S → B} {i : A → G} {j : B → G}

lemma swap (h : RimJoined a b i j) : RimJoined b a j i := by
  refine ⟨?_,h.right,h.left,fun x y => ?_⟩
  · have : Sum.elim j i = Sum.elim i j ∘ Homeomorph.sumComm B A := by
      ext (x | x) <;> rfl
    rw [this]
    exact h.quot.comp (Homeomorph.sumComm B A).isQuotientMap
  · rw [eq_comm,h.meet]
    exact exists_congr fun s => and_comm

lemma cont_left (h : RimJoined a b i j) : Continuous i := h.quot.continuous.comp continuous_inl
lemma cont_right (h : RimJoined a b i j) : Continuous j := h.quot.continuous.comp continuous_inr

lemma open_iff (h : RimJoined a b i j) {U : Set G} :
    IsOpen U ↔ IsOpen (i ⁻¹' U) ∧ IsOpen (j ⁻¹' U) := by
  rw [← h.quot.isOpen_preimage,isOpen_sum_iff]
  rfl

lemma closed_iff (h : RimJoined a b i j) {U : Set G} :
    IsClosed U ↔ IsClosed (i ⁻¹' U) ∧ IsClosed (j ⁻¹' U) := by
  simp only [← isOpen_compl_iff,h.open_iff,preimage_compl]

lemma off (h : RimJoined a b i j) {x : A} (hx : x ∉ range a) (y : B) : i x ≠ j y := fun e => by
  obtain ⟨s,rfl,_⟩ := (h.meet _ _).mp e
  exact hx (mem_range_self s)

lemma open_piece (h : RimJoined a b i j) {U : Set A} (hU : IsOpen U) (d : Disjoint U (range a)) :
    IsOpen (i '' U) := by
  rw [h.open_iff,preimage_image_eq _ h.left]
  refine ⟨hU,?_⟩
  convert isOpen_empty
  refine eq_empty_of_forall_notMem ?_
  rintro y ⟨x,hx,e⟩
  exact h.off (disjoint_left.mp d hx) y e

lemma round (h : RimJoined a b i j) {n : ℕ} (ha : IsClosed (range a)) {x : A} (hx : x ∉ range a)
    (r : RoundAt n x) : RoundAt n (i x) := by
  have f : IsOpenEmbedding fun z : ↥(range a)ᶜ => i z.val := by
    refine .of_continuous_injective_isOpenMap (h.cont_left.comp continuous_subtype_val)
      (h.left.comp Subtype.val_injective) fun U hU => ?_
    rw [show (fun z : ↥(range a)ᶜ => i z.val) = i ∘ Subtype.val from rfl,image_comp]
    refine h.open_piece (ha.isOpen_compl.isOpenMap_subtype_val U hU) ?_
    rw [disjoint_left]
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  exact round_push f (round_pull ha.isOpen_compl subset_rfl ⟨x,hx⟩ hx r)

lemma closed_left [TopologicalSpace S] [CompactSpace S] [T2Space B]
    (h : RimJoined a b i j) (ca : Continuous a) (cb : Continuous b) : IsClosedMap i := by
  intro C hC
  rw [h.closed_iff,preimage_image_eq _ h.left]
  refine ⟨hC,?_⟩
  have : j ⁻¹' (i '' C) = b '' (a ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨s,rfl,rfl⟩ := (h.meet _ _).mp e
      exact ⟨s,hx,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨a s,hs,(h.meet _ _).mpr ⟨s,rfl,rfl⟩⟩
  rw [this]
  exact ((hC.preimage ca).isCompact.image cb).isClosed

lemma hausdorff [TopologicalSpace S] [CompactSpace S] [CompactSpace A] [T2Space A]
    [CompactSpace B] [T2Space B]
    (h : RimJoined a b i j) (ca : Continuous a) (cb : Continuous b) : T2Space G := by
  let f := Sum.elim i j
  have cf : IsClosedMap f := (h.closed_left ca cb).sumElim (h.swap.closed_left cb ca)
  have single (x : G) : IsClosed ({x} : Set G) := by
    obtain ⟨z,rfl⟩ := h.quot.surjective x
    rw [← image_singleton]
    exact cf _ isClosed_singleton
  refine ⟨fun x y ne => ?_⟩
  have d : Disjoint (f ⁻¹' {x}) (f ⁻¹' {y}) :=
    Disjoint.preimage _ (disjoint_singleton.mpr ne)
  obtain ⟨U,V,oU,oV,hU,hV,hd⟩ := normal_separation ((single x).preimage h.quot.continuous)
    ((single y).preimage h.quot.continuous) d
  refine ⟨(f '' Uᶜ)ᶜ,(f '' Vᶜ)ᶜ,(cf _ oU.isClosed_compl).isOpen_compl,
    (cf _ oV.isClosed_compl).isOpen_compl,?_,?_,disjoint_left.mpr fun z hz hw => ?_⟩
  · rintro ⟨z,hz,e⟩; exact hz (hU e)
  · rintro ⟨z,hz,e⟩; exact hz (hV e)
  · obtain ⟨t,rfl⟩ := h.quot.surjective z
    exact disjoint_left.mp hd (not_not.mp fun k => hz ⟨t,k,rfl⟩) (not_not.mp fun k => hw ⟨t,k,rfl⟩)

end RimJoined

lemma glue_joined {a : S → A} {b : S → B} (ha : Injective a) (hb : Injective b) :
    RimJoined a b (fun x => (Quotient.mk _ (.inl x) : Glue a b)) fun y => Quotient.mk _ (.inr y) := by
  let R : Setoid (A ⊕ B) := ⟨fun x y => x = y ∨ (∃ s, x = .inl (a s) ∧ y = .inr (b s)) ∨
      ∃ s, y = .inl (a s) ∧ x = .inr (b s),by
    refine ⟨fun x => .inl rfl,?_,?_⟩
    · rintro x y (h | h | h)
      · exact .inl h.symm
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rintro x y z (rfl | ⟨s,rfl,rfl⟩ | ⟨s,rfl,rfl⟩) k
      · exact k
      · rcases k with rfl | ⟨t,e,rfl⟩ | ⟨t,rfl,e⟩
        · exact .inr (.inl ⟨s,rfl,rfl⟩)
        · exact nomatch e
        · exact .inl (by rw [hb (Sum.inr_injective e)])
      · rcases k with rfl | ⟨t,e,rfl⟩ | ⟨t,rfl,e⟩
        · exact .inr (.inr ⟨s,rfl,rfl⟩)
        · exact .inl (by rw [ha (Sum.inl_injective e)])
        · exact nomatch e⟩
  have key {x y : A ⊕ B} (e : (Quotient.mk _ x : Glue a b) = Quotient.mk _ y) : R.r x y := by
    refine Setoid.eqvGen_le (s := R) ?_ (Quotient.exact e)
    exact fun x y h => .inr (.inl h)
  refine ⟨?_,fun x y e => ?_,fun x y e => ?_,fun x y => ⟨fun e => ?_,?_⟩⟩
  · convert isQuotientMap_quotient_mk' using 1
    ext (x | x) <;> rfl
  · rcases key e with h | ⟨_,_,h⟩ | ⟨_,_,h⟩
    · exact Sum.inl_injective h
    · exact nomatch h
    · exact nomatch h
  · rcases key e with h | ⟨_,h,_⟩ | ⟨_,h,_⟩
    · exact Sum.inr_injective h
    · exact nomatch h
    · exact nomatch h
  · rcases key e with h | ⟨s,h,k⟩ | ⟨_,h,_⟩
    · exact nomatch h
    · exact ⟨s,Sum.inl_injective h,Sum.inr_injective k⟩
    · exact nomatch h
  · rintro ⟨s,rfl,rfl⟩
    exact Quotient.sound (.rel _ _ ⟨s,rfl,rfl⟩)

/-- A map of the disc which is a coordinate on the open disc; the rim may be folded up. -/
structure Collar (X : Type*) [TopologicalSpace X] where
  map : C(D,X)
  rigid : ∀ {x y : D}, ‖x.val‖ < 1 → map x = map y → x = y
  opens : ∀ V : Set D, IsOpen V → V ⊆ {z | ‖z.val‖ < 1} → IsOpen (map '' V)

namespace Collar

lemma half_lt (z : D) : ‖(halfDisc z).val‖ < 1 := by
  have := mem_closedBall_zero_iff.mp z.property
  rw [half_norm]
  linarith

lemma half_cont : Continuous halfDisc := by unfold halfDisc; fun_prop
lemma half_inj : Injective halfDisc := fun x y h => by
  have e : x.val/2 = y.val/2 := congrArg Subtype.val h
  exact Subtype.ext ((div_left_inj' two_ne_zero).mp e)

lemma half_image {r : ℝ} (hr : r ≤ 1) :
    halfDisc '' {z | ‖z.val‖ < r} = {z | ‖z.val‖ < r/2} := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change ‖(halfDisc w).val‖ < r/2
    rw [half_norm]
    exact div_lt_div_of_pos_right hw two_pos
  · intro hz
    change ‖z.val‖ < r/2 at hz
    have n : ‖2*z.val‖ < r := by rw [norm_mul,Complex.norm_ofNat]; linarith
    exact ⟨⟨2*z.val,mem_closedBall_zero_iff.mpr (by linarith)⟩,n,
      Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero)⟩

def patch [T2Space X] (P : Collar X) : Patch X where
  map := P.map ∘ halfDisc
  embedding := ((P.map.continuous.comp half_cont).isClosedEmbedding fun x y h =>
    half_inj (P.rigid (half_lt x) h)).toIsEmbedding
  openCore := by
    rw [image_comp,half_image le_rfl]
    exact P.opens _ (isOpen_lt (by fun_prop) continuous_const) fun z (hz : ‖z.val‖ < 1/2) => by
      change ‖z.val‖ < 1
      linarith

lemma outside [T2Space X] (P : Collar X) {z : D} (hz : 1/2 ≤ ‖z.val‖) :
    P.map z ∉ P.patch.core := by
  rintro ⟨w,hw,e⟩
  have := P.rigid (half_lt w) e
  subst this
  rw [half_norm] at hz
  change ‖w.val‖ < 1 at hw
  linarith

lemma outer [T2Space X] (P : Collar X) {z : D} (h : P.map z ∉ P.patch.core) :
    1/2 ≤ ‖z.val‖ := by
  by_contra hz
  have : z ∈ halfDisc '' {z | ‖z.val‖ < 1} := by
    rw [half_image le_rfl]
    exact not_le.mp hz
  obtain ⟨w,hw,rfl⟩ := this
  exact h ⟨w,hw,rfl⟩

lemma edge_val [T2Space X] (P : Collar X) (z : Circle) :
    (P.patch.edge z).val = P.map (halfDisc (Chapter01.rim z)) := rfl

lemma edge_cont [T2Space X] (P : Collar X) : Continuous P.patch.edge := by
  have : Continuous fun z => P.map (halfDisc (Chapter01.rim z)) :=
    P.map.continuous.comp (half_cont.comp (by unfold Chapter01.rim; fun_prop))
  exact this.subtype_mk _

lemma edge_inj [T2Space X] (P : Collar X) : Injective P.patch.edge := fun _ _ h =>
  Circle.ext (congrArg (fun u : D => u.val)
    (half_inj (P.rigid (half_lt _) (congrArg Subtype.val h))))

lemma edge_of [T2Space X] (P : Collar X) (x : P.patch.rest) (hx : x.val ∈ range P.patch.map) :
    ∃ z, x = P.patch.edge z := by
  obtain ⟨w,hw⟩ := hx
  have n := mem_closedBall_zero_iff.mp w.property
  have m : ¬ ‖w.val‖ < 1 := fun h => x.property ⟨w,h,hw⟩
  exact ⟨⟨w.val,mem_sphere_zero_iff_norm.mpr (le_antisymm n (not_lt.mp m))⟩,Subtype.ext hw.symm⟩

lemma rest_round [T2Space X] (P : Collar X) (h : Surface X) (x : P.patch.rest)
    (hx : x.val ∉ range P.patch.map) : RoundAt 2 x := by
  have c : IsClosed (range P.patch.map) := (isCompact_range P.patch.embedding.continuous).isClosed
  exact round_pull c.isOpen_compl (compl_subset_compl.mpr (image_subset_range _ _)) x hx (h.2 x.val)

end Collar

/-- The closed annulus on which the two collars are spliced. -/
def Ring : Set ℂ := {z | 3/5 ≤ ‖z‖ ∧ ‖z‖ ≤ 5/3}

instance : CompactSpace Ring := isCompact_iff_compactSpace.mp (by
  have : Ring = closedBall 0 (5/3) ∩ {z | 3/5 ≤ ‖z‖} := by
    ext z
    rw [mem_inter_iff,mem_closedBall_zero_iff]
    exact and_comm
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))

abbrev Zone : Type := ↥Ring

lemma Zone.pos (z : Zone) : 0 < ‖z.val‖ := by linarith [z.property.1]

def Zone.inv (z : Zone) : Zone := ⟨z.val⁻¹,by
  have h := z.pos
  constructor
  · rw [norm_inv,le_inv_comm₀ (by norm_num) h]
    linarith [z.property.2]
  · rw [norm_inv,inv_le_comm₀ h (by norm_num)]
    linarith [z.property.1]⟩

lemma Zone.inv_cont : Continuous Zone.inv :=
  (continuous_subtype_val.inv₀ fun z : Zone => norm_pos_iff.mp z.pos).subtype_mk _
lemma Zone.inv_inv (z : Zone) : z.inv.inv = z := Subtype.ext (_root_.inv_inv z.val)
lemma Zone.inv_norm (z : Zone) : ‖z.inv.val‖ = ‖z.val‖⁻¹ := norm_inv _

lemma lens_norm (z : Zone) : ‖z.val / ((2*min 1 ‖z.val‖ : ℝ) : ℂ)‖ = max (1/2) (‖z.val‖/2) := by
  have h := z.pos
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rcases le_total 1 ‖z.val‖ with k | k
  · rw [min_eq_left k,max_eq_right (by linarith),mul_one]
  · rw [min_eq_right k,max_eq_left (by linarith)]
    field_simp

/-- Halving, with the part inside the unit circle pushed out to it. -/
def lens (z : Zone) : D := ⟨z.val / ((2*min 1 ‖z.val‖ : ℝ) : ℂ),by
  rw [mem_closedBall_zero_iff,lens_norm]
  exact max_le (by norm_num) (by linarith [z.property.2])⟩

lemma lens_cont : Continuous lens := by
  refine Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop) fun z : Zone => ?_) _
  have := z.pos
  exact_mod_cast (by positivity : 2*min 1 ‖z.val‖ ≠ 0)

lemma lens_low (z : Zone) : 1/2 ≤ ‖(lens z).val‖ := (le_max_left _ _).trans (lens_norm z).ge
lemma lens_lt (z : Zone) : ‖(lens z).val‖ < 1 := (lens_norm z).trans_lt
  (max_lt (by norm_num) (by linarith [z.property.2]))
lemma lens_far {z : Zone} (h : 1 ≤ ‖z.val‖) : (lens z).val = z.val/2 := by
  change _/_ = _
  rw [min_eq_left h,mul_one]
  norm_num
lemma lens_far_norm {z : Zone} (h : 1 ≤ ‖z.val‖) : ‖(lens z).val‖ = ‖z.val‖/2 := by
  rw [lens_far h,norm_div,Complex.norm_ofNat]
lemma lens_inj {z w : Zone} (hz : 1 ≤ ‖z.val‖) (hw : 1 ≤ ‖w.val‖) (h : lens z = lens w) : z = w := by
  have := congrArg Subtype.val h
  rw [lens_far hz,lens_far hw] at this
  exact Subtype.ext ((div_left_inj' two_ne_zero).mp this)
lemma lens_rim {z : Zone} (h : ‖z.val‖ = 1) :
    lens z = halfDisc (Chapter01.rim ⟨z.val,mem_sphere_zero_iff_norm.mpr h⟩) :=
  Subtype.ext (lens_far h.ge)

section
variable [T2Space X] [T2Space Y] (P : Collar X) (Q : Collar Y)
  (i : P.patch.rest → G) (j : Q.patch.rest → G)

abbrev Meets := RimJoined P.patch.edge (Q.patch.edge ∘ Homeomorph.inv Circle) i j

def outerPoint (z : Zone) : P.patch.rest := ⟨P.map (lens z),P.outside (lens_low z)⟩

lemma outer_cont : Continuous (outerPoint P) := (P.map.continuous.comp lens_cont).subtype_mk _

open Classical in
def splice (z : Zone) : G :=
  if 1 ≤ ‖z.val‖ then i (outerPoint P z) else j (outerPoint Q z.inv)

variable {P Q i j}

lemma Meets.swap (h : Meets P Q i j) : Meets Q P j i := by
  refine ⟨(RimJoined.swap h).quot,h.right,h.left,fun x y => ?_⟩
  rw [eq_comm,h.meet]
  constructor
  · rintro ⟨s,rfl,rfl⟩
    exact ⟨s⁻¹,rfl,congrArg P.patch.edge (inv_inv s).symm⟩
  · rintro ⟨s,rfl,rfl⟩
    exact ⟨s⁻¹,rfl,congrArg Q.patch.edge (inv_inv s).symm⟩

lemma Meets.agree (h : Meets P Q i j) {z : Zone} (hz : ‖z.val‖ = 1) :
    i (outerPoint P z) = j (outerPoint Q z.inv) := by
  have hw : ‖z.inv.val‖ = 1 := by rw [z.inv_norm,hz,inv_one]
  refine (h.meet _ _).mpr ⟨⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · exact congrArg P.map (lens_rim hz)
  · refine congrArg Q.map ((lens_rim hw).trans ?_)
    refine congrArg (fun c => halfDisc (Chapter01.rim c)) (Circle.ext ?_)
    exact (Circle.coe_inv ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩).symm

lemma Meets.flip (h : Meets P Q i j) (z : Zone) : splice P Q i j z = splice Q P j i z.inv := by
  have p := z.pos
  unfold splice
  rw [z.inv_norm,z.inv_inv]
  rcases lt_trichotomy ‖z.val‖ 1 with k | k | k
  · rw [if_neg k.not_ge,if_pos ((one_le_inv₀ p).mpr k.le)]
  · rw [if_pos k.ge,k,if_pos inv_one.ge]
    exact h.agree k
  · rw [if_pos k.le,if_neg (not_le.mpr (inv_lt_one_of_one_lt₀ k))]

lemma Meets.splice_cont (h : Meets P Q i j) : Continuous (splice P Q i j) := by
  unfold splice
  exact Continuous.if_le (h.cont_left.comp (outer_cont P))
    (h.cont_right.comp ((outer_cont Q).comp Zone.inv_cont)) continuous_const (by fun_prop)
    fun z hz => h.agree hz.symm

lemma Meets.apart (h : Meets P Q i j) {z w : Zone} (hw : ‖w.val‖ < 1) :
    i (outerPoint P z) ≠ j (outerPoint Q w.inv) := fun e => by
  obtain ⟨s,_,k⟩ := (h.meet _ _).mp e
  have k := Q.rigid (lens_lt _) (congrArg Subtype.val k)
  have big : 1 < ‖w.inv.val‖ := by
    rw [w.inv_norm]
    exact (one_lt_inv₀ w.pos).mpr hw
  have := congrArg (fun z : D => ‖z.val‖) k
  change ‖(lens _).val‖ = ‖(halfDisc (Chapter01.rim _)).val‖ at this
  rw [lens_far_norm big.le,half_norm,show ‖(Chapter01.rim _).val‖ = 1 from Circle.norm_coe _] at this
  linarith

lemma Meets.splice_inj (h : Meets P Q i j) : Injective (splice P Q i j) := by
  intro z w e
  unfold splice at e
  split_ifs at e with hz hw hw
  · exact lens_inj hz hw (P.rigid (lens_lt z) (congrArg Subtype.val (h.left e)))
  · exact (h.apart (not_le.mp hw) e).elim
  · exact (h.apart (not_le.mp hz) e.symm).elim
  · have l (z : Zone) (hz : ¬ 1 ≤ ‖z.val‖) : 1 ≤ ‖z.inv.val‖ := by
      rw [z.inv_norm]
      exact (one_le_inv₀ z.pos).mpr (not_le.mp hz).le
    have := lens_inj (l z hz) (l w hw) (Q.rigid (lens_lt _) (congrArg Subtype.val (h.right e)))
    rw [← z.inv_inv,this,w.inv_inv]

def Middle : Set Zone := {z | 3/5 < ‖z.val‖ ∧ ‖z.val‖ < 5/3}

lemma middle_inv {z : Zone} (h : z ∈ Middle) : z.inv ∈ Middle := by
  have p := z.pos
  constructor
  · rw [z.inv_norm,lt_inv_comm₀ (by norm_num) p]
    linarith [h.2]
  · rw [z.inv_norm,inv_lt_comm₀ p (by norm_num)]
    linarith [h.1]

lemma Meets.trace (h : Meets P Q i j) :
    i ⁻¹' (splice P Q i j '' Middle) = Subtype.val ⁻¹' (P.map '' {v | ‖v.val‖ < 5/6}) := by
  ext x
  constructor
  · rintro ⟨z,hz,e⟩
    unfold splice at e
    split_ifs at e with k
    · refine ⟨lens z,?_,congrArg Subtype.val (h.left e)⟩
      change ‖(lens z).val‖ < 5/6
      rw [lens_far_norm k]
      linarith [hz.2]
    · obtain ⟨s,rfl,_⟩ := (h.meet _ _).mp e.symm
      refine ⟨halfDisc (Chapter01.rim s),?_,rfl⟩
      change ‖(halfDisc (Chapter01.rim s)).val‖ < 5/6
      rw [half_norm,show ‖(Chapter01.rim _).val‖ = 1 from Circle.norm_coe _]
      norm_num
  · rintro ⟨v,hv,e⟩
    change ‖v.val‖ < 5/6 at hv
    have lo : 1/2 ≤ ‖v.val‖ := P.outer (by rw [e]; exact x.property)
    have n : ‖2*v.val‖ = 2*‖v.val‖ := by rw [norm_mul,Complex.norm_ofNat]
    let z : Zone := ⟨2*v.val,by rw [n]; linarith,by rw [n]; linarith⟩
    have hz : 1 ≤ ‖z.val‖ := by change 1 ≤ ‖2*v.val‖; rw [n]; linarith
    refine ⟨z,⟨by linarith,by change ‖2*v.val‖ < _; rw [n]; linarith⟩,?_⟩
    rw [splice,if_pos hz]
    refine congrArg i (Subtype.ext ?_)
    change P.map (lens z) = x.val
    rw [← e]
    exact congrArg P.map (Subtype.ext ((lens_far hz).trans (mul_div_cancel_left₀ _ two_ne_zero)))

lemma inner_open {W : Type*} [TopologicalSpace W] [T2Space W] (R : Collar W) :
  IsOpen ((Subtype.val : R.patch.rest → W) ⁻¹' (R.map '' {v | ‖v.val‖ < 5/6})) := by
  refine (R.opens _ (isOpen_lt (by fun_prop) continuous_const) fun v hv => ?_).preimage
    continuous_subtype_val
  change ‖v.val‖ < 5/6 at hv
  change ‖v.val‖ < 1
  linarith

lemma Meets.splice_open (h : Meets P Q i j) : IsOpen (splice P Q i j '' Middle) := by
  have f : splice P Q i j '' Middle = splice Q P j i '' Middle := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.inv,middle_inv hz,(h.flip z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.inv,middle_inv hz,(h.swap.flip z).symm⟩
  rw [h.open_iff]
  refine ⟨by rw [h.trace]; exact inner_open P,?_⟩
  rw [f,h.swap.trace]
  exact inner_open Q

lemma Meets.seam_round [T2Space G] (h : Meets P Q i j) (s : Circle) :
    RoundAt 2 (i (P.patch.edge s)) := by
  let O : Set ℂ := {z | 3/5 < ‖z‖ ∧ ‖z‖ < 5/3}
  have oO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have sub : O ⊆ Ring := fun z hz => ⟨hz.1.le,hz.2.le⟩
  have f : IsOpenEmbedding (splice P Q i j ∘ inclusion sub) := by
    refine ⟨(h.splice_cont.isClosedEmbedding h.splice_inj).toIsEmbedding.comp
      (IsEmbedding.inclusion sub),?_⟩
    rw [range_comp,range_inclusion]
    exact h.splice_open
  have n : ‖(s : ℂ)‖ = 1 := s.norm_coe
  have hs : (s : ℂ) ∈ O := ⟨by rw [n]; norm_num,by rw [n]; norm_num⟩
  have := round_push f (round_plane oO ⟨s,hs⟩)
  convert this using 1
  change _ = splice P Q i j ⟨s,sub hs⟩
  rw [splice,if_pos n.ge]
  exact congrArg i (Subtype.ext (congrArg P.map (lens_rim (z := ⟨s,sub hs⟩) n).symm))

lemma Meets.hausdorff [CompactSpace X] [CompactSpace Y] (h : Meets P Q i j) : T2Space G := by
  letI : CompactSpace P.patch.rest :=
    isCompact_iff_compactSpace.mp P.patch.openCore.isClosed_compl.isCompact
  letI : CompactSpace Q.patch.rest :=
    isCompact_iff_compactSpace.mp Q.patch.openCore.isClosed_compl.isCompact
  exact RimJoined.hausdorff h P.edge_cont (Q.edge_cont.comp (Homeomorph.inv Circle).continuous)

lemma Meets.left_round [T2Space G] (h : Meets P Q i j) (hX : Surface X) (x : P.patch.rest) :
    RoundAt 2 (i x) := by
  by_cases hx : x.val ∈ range P.patch.map
  · obtain ⟨s,rfl⟩ := P.edge_of x hx
    exact h.seam_round s
  · refine h.round (isCompact_range P.edge_cont).isClosed ?_ (P.rest_round hX x hx)
    rintro ⟨s,rfl⟩
    exact hx ⟨Chapter01.rim s,rfl⟩

theorem Meets.surface [CompactSpace X] [CompactSpace Y] (h : Meets P Q i j)
    (hX : Surface X) (hY : Surface Y) : Surface G := by
  letI := h.hausdorff
  refine ⟨h.hausdorff,fun g => ?_⟩
  obtain ⟨x | y,rfl⟩ := h.quot.surjective g
  · exact h.left_round hX x
  · exact h.swap.left_round hY y

end

end
end Kinsey.TopologyOfSurfaces.Chapter04
