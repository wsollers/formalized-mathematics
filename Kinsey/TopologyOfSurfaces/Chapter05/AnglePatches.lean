import Kinsey.TopologyOfSurfaces.Chapter05.AngleRank
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Homotopy.Lifting

/-! A compact space with finitely many disjoint open plane patches. Maps to the circle on what
is left over (the frame) are the same, up to angles, as maps off the patch centres. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter Module
noncomputable section

/-- Radial push out of the disc of radius `R`. -/
def outward (R : ℝ) (z : ℂ) : ℂ := (max 1 (R/‖z‖) : ℝ)*z

lemma outward_cont (R : ℝ) : ContinuousOn (outward R) {0}ᶜ := by
  have : ContinuousOn (fun z : ℂ => max 1 (R/‖z‖)) {0}ᶜ :=
    continuousOn_const.sup (continuousOn_const.div continuous_norm.continuousOn
      fun z hz => norm_ne_zero_iff.mpr hz)
  exact (Complex.continuous_ofReal.comp_continuousOn this).mul continuousOn_id

lemma outward_far {R : ℝ} {z : ℂ} (hz : z ≠ 0) : R ≤ ‖outward R z‖ := by
  have n := norm_pos_iff.mpr hz
  rw [outward,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  calc R = R/‖z‖*‖z‖ := (div_mul_cancel₀ _ n.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) n.le

lemma outward_same {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R ≤ ‖z‖) : outward R z = z := by
  rw [outward,max_eq_left ((div_le_one (hR.trans_le hz)).mpr hz)]; simp

abbrev Off := {z : ℂ // z ∈ ({0}ᶜ : Set ℂ)}

/-- An angle far from the origin continues inward to the punctured plane. -/
lemma angle_inward {f : ℂ → Circle} (hf : f ∈ cont {0}ᶜ) {R : ℝ} (hR : 0 < R) {a : ℂ → ℝ}
    (ha : ContinuousOn a {z | R ≤ ‖z‖}) (e : ∀ z, R ≤ ‖z‖ → Circle.exp (a z) = f z) :
    ∃ b : ℂ → ℝ, ContinuousOn b {0}ᶜ ∧ (∀ z ∈ ({0}ᶜ : Set ℂ), Circle.exp (b z) = f z) ∧
      ∀ z, R ≤ ‖z‖ → b z = a z := by
  let s (p : unitInterval × Off) : ℝ := (1-p.1)*max 1 (R/‖p.2.val‖)+p.1
  have cm : Continuous fun z : Off => max 1 (R/‖z.val‖) :=
    continuous_const.max (continuous_const.div (by fun_prop) fun z => norm_ne_zero_iff.mpr z.2)
  have c1 : Continuous fun p : unitInterval × Off => (p.1 : ℝ) := by fun_prop
  have cs : Continuous s := ((continuous_const.sub c1).mul (cm.comp continuous_snd)).add c1
  have s1 (p) : 1 ≤ s p := by
    have a := p.1.2.1
    have b := p.1.2.2
    have c := le_max_left 1 (R/‖p.2.val‖)
    change 1 ≤ (1-(p.1 : ℝ))*max 1 (R/‖p.2.val‖)+p.1
    nlinarith
  let j (p : unitInterval × Off) : ℂ := (s p : ℂ)*p.2.val
  have cj : Continuous j := by unfold j; fun_prop
  have jn (p) : j p ∈ ({0}ᶜ : Set ℂ) :=
    mul_ne_zero (by exact_mod_cast (zero_lt_one.trans_le (s1 p)).ne') p.2.2
  have mem (z : Off) : outward R z.val ∈ {z : ℂ | R ≤ ‖z‖} := outward_far z.2
  let H : C(unitInterval × Off,Circle) := ⟨fun p => f (j p),ContinuousOn.comp_continuous hf cj jn⟩
  let α : C(Off,ℝ) := ⟨fun z => a (outward R z.val),
    ha.comp_continuous ((outward_cont R).comp_continuous continuous_subtype_val fun z => z.2) mem⟩
  have H0 (z : Off) : H (0,z) = Circle.exp (α z) := by
    refine Eq.trans ?_ (e _ (mem z)).symm
    change f (j (0,z)) = _
    congr 1
    change (((1-((0 : unitInterval) : ℝ))*max 1 (R/‖z.val‖)+((0 : unitInterval) : ℝ) : ℝ) : ℂ)*z.val = _
    simp [outward]
  let L := Circle.isCoveringMap_exp.liftHomotopy H α H0
  have lift (p) : Circle.exp (L p) = f (j p) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H α H0) p
  have j1 (z : Off) : j (1,z) = z.val := by
    change (((1-((1 : unitInterval) : ℝ))*max 1 (R/‖z.val‖)+((1 : unitInterval) : ℝ) : ℝ) : ℂ)*z.val = _
    simp
  classical
  let b (z : ℂ) : ℝ := if h : z ∈ ({0}ᶜ : Set ℂ) then L (1,⟨z,h⟩) else 0
  have bL (z : Off) : b z.val = L (1,z) := dif_pos z.2
  refine ⟨b,?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (L.continuous.comp (continuous_const.prodMk continuous_id) : Continuous fun z : Off => L (1,z)).congr ?_
    exact fun z => (bL z).symm
  · rw [bL ⟨z,hz⟩,lift,j1]
  · have z0 : z ∈ ({0}ᶜ : Set ℂ) := norm_pos_iff.mp (hR.trans_le hz)
    have js (t : unitInterval) : j (t,⟨z,z0⟩) = z := by
      change (((1-(t : ℝ))*max 1 (R/‖z‖)+(t : ℝ) : ℝ) : ℂ)*z = z
      rw [max_eq_left ((div_le_one (hR.trans_le hz)).mpr hz)]; simp
    rw [bL ⟨z,z0⟩,Circle.isCoveringMap_exp.const_of_comp
      (g := fun t : unitInterval => L (t,⟨z,z0⟩)) (L.continuous.comp (by fun_prop))
      (fun s t => by rw [lift,lift,js,js]) 1 0]
    refine (Circle.isCoveringMap_exp.liftHomotopy_zero H α H0 _).trans ?_
    change a (outward R z) = a z
    rw [outward_same hR hz]

/-- Disjoint open plane patches. -/
structure Patches (F X : Type*) [TopologicalSpace X] where
  face : F → ℂ → X
  emb : ∀ i, IsOpenEmbedding (face i)
  apart : ∀ i j z w, face i z = face j w → i = j

namespace Patches
variable {F X : Type*} [TopologicalSpace X] (P : Patches F X)

def frame : Set X := (⋃ i, range (P.face i))ᶜ
def centres : Set X := range fun i => P.face i 0

lemma frame_closed : IsClosed P.frame := (isOpen_iUnion fun i => (P.emb i).isOpen_range).isClosed_compl

lemma face_frame (i : F) (z : ℂ) : P.face i z ∉ P.frame := fun h => h (mem_iUnion.mpr ⟨i,mem_range_self z⟩)

lemma cases (x : X) : x ∈ P.frame ∨ ∃ i z, P.face i z = x := by
  by_cases h : x ∈ P.frame
  · exact .inl h
  · obtain ⟨i,z,e⟩ := mem_iUnion.mp (not_not.mp h)
    exact .inr ⟨i,z,e⟩

lemma assemble {Z : Type*} (a : X → Z) (b : F → ℂ → Z) :
    ∃ W : X → Z, (∀ x ∈ P.frame, W x = a x) ∧ ∀ i z, W (P.face i z) = b i z := by
  classical
  let W (x : X) : Z := if h : ∃ p : F × ℂ, P.face p.1 p.2 = x then b h.choose.1 h.choose.2 else a x
  refine ⟨W,fun x hx => dif_neg (by rintro ⟨p,rfl⟩; exact P.face_frame p.1 p.2 hx),fun i z => ?_⟩
  have h : ∃ p : F × ℂ, P.face p.1 p.2 = P.face i z := ⟨(i,z),rfl⟩
  have e : h.choose = (i,z) := by
    have s := h.choose_spec
    have a := P.apart _ _ _ _ s
    exact Prod.ext a ((P.emb i).injective (by rw [a] at s; exact s))
  refine (dif_pos h).trans ?_
  rw [e]

lemma centre_iff (i : F) (z : ℂ) : P.face i z ∈ P.centresᶜ ↔ z ≠ 0 := by
  rw [mem_compl_iff,not_iff_not]
  constructor
  · rintro ⟨j,h⟩
    obtain rfl := P.apart _ _ _ _ h
    exact ((P.emb j).injective h).symm
  · rintro rfl; exact ⟨i,rfl⟩

lemma frame_off : P.frame ⊆ P.centresᶜ := by
  rintro x hx ⟨i,rfl⟩; exact P.face_frame i 0 hx

lemma centres_closed [Finite F] [T1Space X] : IsClosed P.centres := (finite_range _).isClosed

/-- Each patch runs into every neighborhood of the frame. -/
lemma far [CompactSpace X] {N : Set X} (oN : IsOpen N) (hN : P.frame ⊆ N) (i : F) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, R ≤ ‖z‖ → P.face i z ∈ N := by
  let K := (N ∪ ⋃ j : {j // j ≠ i}, range (P.face j.val))ᶜ
  have cK : IsCompact K :=
    (oN.union (isOpen_iUnion fun j : {j // j ≠ i} => (P.emb j.val).isOpen_range)).isClosed_compl.isCompact
  have sub : K ⊆ range (P.face i) := by
    intro x hx
    rcases P.cases x with h | ⟨j,z,rfl⟩
    · exact (hx (.inl (hN h))).elim
    · by_cases e : j = i
      · subst e; exact mem_range_self z
      · exact (hx (.inr (mem_iUnion.mpr ⟨⟨j,e⟩,mem_range_self z⟩))).elim
  have := ((P.emb i).isInducing.isCompact_preimage_iff sub).mpr cK
  obtain ⟨r,hr⟩ := this.isBounded.subset_closedBall 0
  refine ⟨max r 0+1,by positivity,fun z hz => ?_⟩
  by_contra hn
  have : z ∈ P.face i ⁻¹' K := by
    rintro (h | h)
    · exact hn h
    · obtain ⟨j,w,e⟩ := mem_iUnion.mp h
      exact j.2 (P.apart _ _ _ _ e)
  have := mem_closedBall_zero_iff.mp (hr this)
  linarith [le_max_left r 0]

lemma glue [Finite F] [T2Space X] {Z : Type*} [TopologicalSpace Z] {N S : Set X} (oN : IsOpen N)
    (hN : P.frame ⊆ N) (oS : IsOpen S) {u W : X → Z} (hu : ContinuousOn u N)
    (h : EqOn W u P.frame) (hW : ∀ i, ContinuousOn (W ∘ P.face i) (P.face i ⁻¹' S))
    (hf : ∀ i, ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → W (P.face i z) = u (P.face i z)) : ContinuousOn W S := by
  choose R hR using hf
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases P.cases x with hG | ⟨i,z,rfl⟩
  · have cl : IsClosed (⋃ i, P.face i '' Metric.closedBall 0 (R i)) :=
      isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image (P.emb i).continuous).isClosed
    have nx : x ∉ ⋃ i, P.face i '' Metric.closedBall 0 (R i) := by
      rintro hm
      obtain ⟨i,z,-,rfl⟩ := mem_iUnion.mp hm
      exact P.face_frame i z hG
    refine (hu.continuousAt (oN.mem_nhds (hN hG))).congr ?_
    filter_upwards [cl.isOpen_compl.mem_nhds nx] with y hy
    rcases P.cases y with hy' | ⟨i,z,rfl⟩
    · exact (h hy').symm
    · refine (hR i z ?_).symm
      by_contra hn
      exact hy (mem_iUnion.mpr ⟨i,z,by simpa using (not_le.mp hn).le,rfl⟩)
  · exact (P.emb i).continuousAt_iff.mp
      ((hW i).continuousAt ((oS.preimage (P.emb i).continuous).mem_nhds hx))

variable [Finite F] [CompactSpace X] [T2Space X]

/-- A map on the frame extends off the centres. -/
theorem extend_map {f : X → Circle} (hf : f ∈ cont P.frame) :
    ∃ k ∈ cont P.centresᶜ, EqOn k f P.frame := by
  classical
  let f' : C(P.frame,ℂ) := ⟨fun x => (f x.val : ℂ),
    (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp
      (continuousOn_iff_continuous_restrict.mp hf)⟩
  obtain ⟨G,hG⟩ := f'.exists_restrict_eq P.frame_closed
  have Gf {x} (hx : x ∈ P.frame) : G x = f x := congr_fun (congrArg DFunLike.coe hG) ⟨x,hx⟩
  let u := fun x => dir (G x)
  have uf {x} (hx : x ∈ P.frame) : u x = f x := by
    change dir (G x) = f x
    rw [Gf hx]; simpa using dir_scale one_pos (f x)
  let N := {x | G x ≠ 0}
  have oN : IsOpen N := isOpen_ne_fun G.continuous continuous_const
  have hN : P.frame ⊆ N := fun x hx => by
    change G x ≠ 0; rw [Gf hx]; exact Circle.coe_ne_zero _
  have cu : ContinuousOn u N := dir_cont.comp G.continuous.continuousOn fun x hx => hx
  choose R R0 hR using P.far oN hN
  obtain ⟨W,Wf,Wψ⟩ := P.assemble f fun i z => u (P.face i (outward (R i) z))
  refine ⟨W,P.glue oN hN P.centres_closed.isOpen_compl cu (fun x hx => (Wf x hx).trans (uf hx).symm)
    (fun i => ?_) fun i => ⟨R i,fun z hz => by rw [Wψ,outward_same (R0 i) hz]⟩,Wf⟩
  have : P.face i ⁻¹' P.centresᶜ = {0}ᶜ := ext fun z => P.centre_iff i z
  rw [this]
  refine ContinuousOn.congr (f := fun z => u (P.face i (outward (R i) z))) ?_ fun z _ => Wψ i z
  exact cu.comp ((P.emb i).continuous.comp_continuousOn (outward_cont _))
    fun z hz => hR i _ (outward_far hz)

/-- An angle on the frame extends off the centres. -/
theorem extend_angle {f : X → Circle} (hf : f ∈ cont P.centresᶜ) {θ : X → ℝ}
    (hθ : ContinuousOn θ P.frame) (e : ∀ x ∈ P.frame, Circle.exp (θ x) = f x) :
    ∃ η : X → ℝ, ContinuousOn η P.centresᶜ ∧ (∀ x ∈ P.centresᶜ, Circle.exp (η x) = f x) ∧
      EqOn η θ P.frame := by
  classical
  let θ' : C(P.frame,ℝ) := ⟨fun x => θ x.val,continuousOn_iff_continuous_restrict.mp hθ⟩
  obtain ⟨L,hL⟩ := θ'.exists_restrict_eq P.frame_closed
  have Lθ {x} (hx : x ∈ P.frame) : L x = θ x := congr_fun (congrArg DFunLike.coe hL) ⟨x,hx⟩
  let g : X → Circle := fun x => f x*(Circle.exp (L x))⁻¹
  have cg : ContinuousOn g P.centresᶜ :=
    ContinuousOn.mul hf (Circle.exp.continuous.comp L.continuous).inv.continuousOn
  have g1 {x} (hx : x ∈ P.frame) : g x = 1 := by
    change f x*(Circle.exp (L x))⁻¹ = 1
    rw [Lθ hx,e x hx,mul_inv_cancel]
  let N := P.centresᶜ ∩ g ⁻¹' {z | (z : ℂ) ∈ Complex.slitPlane}
  have oN : IsOpen N := cg.isOpen_inter_preimage P.centres_closed.isOpen_compl slit_open
  have hN : P.frame ⊆ N := fun x hx => ⟨P.frame_off hx,by
    change ((g x : Circle) : ℂ) ∈ Complex.slitPlane; rw [g1 hx]; exact slit_one⟩
  let u : X → ℝ := fun x => L x+Complex.arg (g x)
  have cu : ContinuousOn u N := by
    refine L.continuous.continuousOn.add fun x hx => ?_
    refine ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun x => (g x : ℂ))
      (Complex.continuousAt_arg hx.2) ?_
    exact (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).continuousAt.comp_continuousWithinAt
      ((cg.mono inter_subset_left) x hx)
  have ue {x} (hx : x ∈ N) : Circle.exp (u x) = f x := by
    change Circle.exp (L x+Complex.arg (g x)) = f x
    rw [Circle.exp_add,Circle.exp_arg]
    change Circle.exp (L x)*(f x*(Circle.exp (L x))⁻¹) = f x
    rw [mul_left_comm,mul_inv_cancel,mul_one]
  have uθ {x} (hx : x ∈ P.frame) : u x = θ x := by
    change L x+Complex.arg (g x) = θ x
    rw [g1 hx,Lθ hx]; simp
  choose R R0 hR using P.far oN hN
  have pre (i : F) : P.face i ⁻¹' P.centresᶜ = {0}ᶜ := ext fun z => P.centre_iff i z
  have step (i : F) := angle_inward (f := f ∘ P.face i) (a := u ∘ P.face i)
    (ContinuousOn.comp hf (P.emb i).continuous.continuousOn fun z hz => (P.centre_iff i z).mpr hz)
    (R0 i) (cu.comp (P.emb i).continuous.continuousOn fun z hz => hR i z hz)
    fun z hz => ue (hR i z hz)
  choose b cb eb hb using step
  obtain ⟨W,Wf,Wψ⟩ := P.assemble θ b
  refine ⟨W,P.glue oN hN P.centres_closed.isOpen_compl cu (fun x hx => (Wf x hx).trans (uθ hx).symm)
    (fun i => ?_) (fun i => ⟨R i,fun z hz => by rw [Wψ,hb i z hz]; rfl⟩),fun x hx => ?_,Wf⟩
  · rw [pre]
    exact (cb i).congr fun z _ => Wψ i z
  · rcases P.cases x with h | ⟨i,z,rfl⟩
    · rw [Wf _ h,e x h]
    · rw [Wψ]; exact eb i z ((P.centre_iff i z).mp hx)

theorem frame_rank : Nonempty (Winding P.centresᶜ ≃ₗ[ℤ] Winding P.frame) := by
  refine ⟨LinearEquiv.ofBijective (restrict P.frame_off).toIntLinearMap ⟨?_,?_⟩⟩
  · refine (injective_iff_map_eq_zero (restrict P.frame_off)).mpr fun a ha => ?_
    obtain ⟨f,rfl⟩ := wind_onto _ a
    obtain ⟨θ,hθ,e⟩ := (wind_zero (S := P.frame) ⟨f.toMul.val,cont_mono P.frame_off f.toMul.2⟩).mp ha
    obtain ⟨η,cη,eη,-⟩ := P.extend_angle f.toMul.2 hθ e
    exact (wind_zero f.toMul).mpr ⟨η,cη,eη⟩
  · intro a
    obtain ⟨f,rfl⟩ := wind_onto _ a
    obtain ⟨k,hk,e⟩ := P.extend_map f.toMul.2
    refine ⟨wind _ (.ofMul ⟨k,hk⟩),?_⟩
    change wind P.frame (.ofMul ⟨k,cont_mono P.frame_off hk⟩) = wind _ f
    rw [← sub_eq_zero,← map_sub]
    refine (wind_zero (⟨k,cont_mono P.frame_off hk⟩/f.toMul)).mpr ?_
    refine ang_congr (one_mem _) fun x hx => ?_
    change 1 = k x/f.toMul.val x
    rw [e hx,div_self']

/-- On a connected space, a locally constant angle on the frame is constant. -/
theorem frame_const [PreconnectedSpace X] {θ : X → ℝ} (hθ : ContinuousOn θ P.frame)
    (e : ∀ x ∈ P.frame, Circle.exp (θ x) = 1) : ∀ x ∈ P.frame, ∀ y ∈ P.frame, θ x = θ y := by
  have all : ∀ Q : Set X, Q.Finite → Q ⊆ P.centres → ∀ η : X → ℝ, ContinuousOn η Qᶜ →
      (∀ x ∈ Qᶜ, Circle.exp (η x) = 1) → ∃ ζ : X → ℝ, Continuous ζ ∧ (∀ x, Circle.exp (ζ x) = 1) ∧
        EqOn ζ η Qᶜ := by
    intro Q hQ
    induction Q, hQ using Set.Finite.induction_on with
    | empty =>
      intro _ η cη eη
      exact ⟨η,by simpa [continuousOn_univ] using cη,fun x => eη x (by simp),fun _ _ => rfl⟩
    | @insert q Q hq fin ih =>
      intro sub η cη eη
      obtain ⟨i,hi⟩ := sub (mem_insert _ _)
      have s : ((insert q Q)ᶜ : Set X) = Qᶜ \ {q} := by ext x; simp; tauto
      rw [s] at cη eη
      obtain ⟨ζ,cζ,eζ,h⟩ := angle_extends ⟨P.face i,P.emb i,hi⟩ (fin.isClosed.isOpen_compl.mem_nhds hq)
        (f := 1) (one_mem _) cη eη
      obtain ⟨ξ,cξ,eξ,k⟩ := ih ((subset_insert _ _).trans sub) ζ cζ eζ
      refine ⟨ξ,cξ,eξ,fun x hx => ?_⟩
      rw [s] at hx
      exact (k hx.1).trans (h hx)
  obtain ⟨η,cη,eη,h⟩ := P.extend_angle (f := 1) (one_mem _) hθ e
  obtain ⟨ζ,cζ,eζ,k⟩ := all _ (finite_range _) Subset.rfl η cη eη
  intro x hx y hy
  rw [← h hx,← h hy,← k (P.frame_off hx),← k (P.frame_off hy)]
  exact integral_const isPreconnected_univ cζ.continuousOn (fun x _ => eζ x) x (mem_univ _) y (mem_univ _)

end Patches
end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
