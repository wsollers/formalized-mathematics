import Kinsey.TopologyOfSurfaces.Chapter08.Approximation
import Kinsey.TopologyOfSurfaces.Chapter08.SubdivisionMap
import Mathlib.Analysis.Convex.StdSimplex

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter06 Chapter07 Chapter08 Set
open scoped Classical
noncomputable section

variable {V X : Type} [TopologicalSpace X]

private lemma emptyNonzero : word ([] : List V) ≠ 0 := by
  let f := definition_6_7 (fun t : List V => if t = [] then (1 : ℤ) else 0)
  have kills (z : Chain (List V)) (h : Rel V z) : f z = 0 := by
    induction h with
    | zero => exact map_zero _
    | plus _ _ a b => rw [map_add,a,b,add_zero]
    | scale _ _ a => rw [map_smul,a,smul_zero]
    | head v _ _ =>
      have e : f.comp (prepend v) = 0 := by
        apply cells_ext
        intro t
        simp [f,prepend]
      rw [← LinearMap.comp_apply,e,LinearMap.zero_apply]
    | repeated v t => simp [f]
    | flip v w t => simp [f]
  intro h
  have k := kills _ (show Rel V (atom []) from (Submodule.Quotient.mk_eq_zero _).mp h)
  simp [f] at k

private lemma wordNonzero (t : List V) (ht : t.Nodup) : word t ≠ 0 := by
  induction t with
  | nil => exact emptyNonzero
  | cons v t ih =>
    obtain ⟨hv,ht⟩ := List.nodup_cons.mp ht
    let P : Op V V := varying (fun s => if v ∈ s then 0 else LinearMap.id)
    have e : P.comp (cone v) = 0 := by
      apply alternating_ext
      intro u
      simp [P,coneWord,varyingWord,letters]
    intro h
    rw [← coneWord] at h
    have k := congrArg P (congrArg (diff V) h)
    rw [coneDiff,map_sub,← LinearMap.comp_apply P (cone v),e] at k
    exact ih ht (by simpa [P,varyingWord,letters,hv] using k)

private lemma oversized {t : List V} {z : Alternating V}
    (hz : z ∈ block (fun s => s ⊆ letters t) (t.length+1)) : z = 0 := by
  change z ∈ (⊥ : Submodule ℤ (Alternating V))
  refine viaWords hz (LinearMap.id : Op V V) ?_
  intro u hu hs
  change word u = 0
  apply p160_l02
  intro nd
  have sub : u.toFinset ⊆ t.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hv))
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le (l := t))
  rw [List.toFinset_card_of_nodup nd] at h
  omega

/-- A face-preserving augmentation-preserving chain map on a simplex is rigid:
there is no room in that same face for the chain homotopy. -/
private lemma rigid {K : Supports V X} (a : Morph K K)
    (ha : (selfCarrier K).carries a) (t : List V) (ht : Fits K (letters t)) :
    a.m t.length (word t) = word t := by
  let b := Morph.identity K
  have hb : (selfCarrier K).carries b :=
    fun u _ => inBlock rfl (show letters u ⊆ letters u from Subset.rfl)
  let G := (selfCarrier K).bridge a b
  have vanish (u : List V) (hu : Fits K (letters u)) : G u.length (word u) = 0 :=
    oversized (t := u) (((selfCarrier K).bridgeStep a b ha hb _).1 u rfl hu)
  have van : G (t.length-1) (diff V (word t)) = 0 := by
    change G (t.length-1) (diff V (word t)) ∈ (⊥ : Submodule ℤ (Alternating V))
    apply onOmissions
    intro u hu hs
    rw [show t.length - 1 = u.length by omega]
    exact vanish u (Carrier.smaller hs ht)
  have e := ((selfCarrier K).bridgeStep a b ha hb t.length).2 _ (inBlock rfl ht)
  change diff V (G t.length (word t)) + G (t.length-1) (diff V (word t)) =
    word t - a.m t.length (word t) at e
  rw [vanish t ht,van,map_zero,add_zero] at e
  exact (sub_eq_zero.mp e.symm).symm

private lemma oldSubset (K : Frame X) {x y : X}
    (h : K.sd.active x ⊆ K.sd.active y) : K.active x ⊆ K.active y := by
  intro v hv
  obtain ⟨s,hs,lo,hi⟩ := Frame.reaches ((K.mem_active x v).mp hv)
  have live : s ∈ K.sd.active x :=
    (Frame.in_sd s x).mpr ((Frame.gap_pos s x).mpr (by rw [lo]; exact hi))
  exact Frame.oldFace (h live) ((hs v).mpr le_rfl)

private lemma earlier (K : Frame X) (n : ℕ) {x y : X}
    (h : (K.iter n).active x ⊆ (K.iter n).active y) : K.active x ⊆ K.active y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (oldSubset (K.iter n) h)

private def over (K L : Frame X) (s : Set K.V) (t : Set L.V) :=
  ∃ x, t ⊆ L.support.face x ∧ K.support.face x ⊆ s

private lemma refineFace (K : Frame X) (n : ℕ) :
    ∃ a : Morph K.support (K.iter n).support, ∀ t : List K.V, t ≠ [] →
      Fits K.support (letters t) →
      a.m t.length (word t) ∈ block (over K (K.iter n) (letters t)) t.length := by
  induction n with
  | zero =>
    refine ⟨Morph.identity _,fun t hn ht => ?_⟩
    obtain ⟨x,hx⟩ := ht
    have ne : (letters t).Nonempty := by
      cases t with
      | nil => contradiction
      | cons v _ => exact ⟨v,List.mem_cons_self⟩
    obtain ⟨y,hy⟩ := K.support.lower x _ hx ne
    exact inBlock rfl ⟨y,hy.ge,hy.le⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    let L := K.iter n
    refine ⟨a.thenMap L.subdivide,fun t hn ht => ?_⟩
    change L.subdivide.m t.length (a.m t.length (word t)) ∈ _
    apply viaWords (ha t hn ht)
    rintro u hu ⟨x,hx,hxt⟩
    have hf := L.flags.subdivides L.seed u ⟨x,hx⟩
    rw [hu] at hf
    apply viaWords hf LinearMap.id
    intro w hw hf'
    apply inBlock hw
    have fit := L.flags.valid (show Fits L.support (letters u) from ⟨x,hx⟩) hf'
    obtain ⟨y,hy⟩ := fit
    rcases (letters w).eq_empty_or_nonempty with h|h
    · exact ⟨x,by rw [h]; exact empty_subset _,hxt⟩
    obtain ⟨z,hz⟩ := L.sd.support.lower y _ hy h
    refine ⟨z,hz.ge,Subset.trans (show K.support.face z ⊆ K.support.face x from earlier K n ?_) hxt⟩
    intro v hv
    obtain ⟨s,hs,lo,hi⟩ := Frame.reaches ((L.mem_active z v).mp hv)
    have live : s ∈ L.sd.support.face z :=
      (Frame.in_sd s z).mpr ((Frame.gap_pos s z).mpr (by rw [lo]; exact hi))
    exact hx (hf'.1 ⟨s,hz ▸ live,(hs v).mpr le_rfl⟩)

private def simplex (V : Type) [Fintype V] : Frame (stdSimplex ℝ V) where
  V := V
  w x := x.val
  cont v := (continuous_apply v).comp continuous_subtype_val
  inj := Subtype.val_injective
  nn x := x.property.1
  total x := x.property.2
  used v := ⟨⟨Pi.single v 1,single_mem_stdSimplex ℝ v⟩,by simp⟩
  fill _ a h e _ := ⟨⟨a,h,e⟩,rfl⟩

lemma simplexFixed (V : Type) [Fintype V] [Nonempty V]
    (f : stdSimplex ℝ V → stdSimplex ℝ V) (hf : Continuous f) : ∃ x, f x = x := by
  by_contra hn
  let K := simplex V
  let U (i : V) := {x : stdSimplex ℝ V | (f x).val i < x.val i}
  have cover (x) : ∃ i, x ∈ U i := by
    by_contra h
    have le (i : V) (_ : i ∈ Finset.univ) : x.val i ≤ (f x).val i :=
      le_of_not_gt (fun hi => h ⟨i,hi⟩)
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp (x.property.2.trans (f x).property.2.symm)
    exact hn ⟨x,Subtype.ext (funext fun i => (eq i (Finset.mem_univ _)).symm)⟩
  obtain ⟨n,deg⟩ := p184_l17 K U (fun i =>
    isOpen_lt ((K.cont i).comp hf) (K.cont i)) cover
  choose c hc using deg
  let L := K.iter n
  have good (x) (v : L.V) (hv : v ∈ L.support.face x) : c v ∈ K.support.face x :=
    (K.mem_active x _).mpr (((f x).property.1 _).trans_lt (hc v hv))
  have onF : OnFaces L.support K.support c := by
    intro x
    obtain ⟨v,hv⟩ := L.support.inhabited x
    exact K.support.lower x _ (image_subset_iff.mpr (fun v hv => good x v hv))
      ⟨c v,mem_image_of_mem _ hv⟩
  obtain ⟨a,ha⟩ := refineFace K n
  let b := a.thenMap (Morph.vertex onF)
  have carried : (selfCarrier K.support).carries b := by
    intro t ht
    by_cases e : t = []
    · subst t
      rw [List.length_nil,b.empty]
      exact inBlock rfl (show letters ([] : List V) ⊆ letters [] from Subset.rfl)
    let coloring : (K.iter n).V → K.V := c
    change push coloring (a.m t.length (word t)) ∈ _
    refine viaWords (ha t e ht) (push coloring) ?_
    rintro u hu ⟨x,hx,hs⟩
    rw [pushWord coloring u]
    apply inBlock (by simpa using hu)
    rw [Frame.lettersMap]
    exact image_subset_iff.mpr fun v hv => hs (good x v (hx hv))
  let t := (Finset.univ : Finset V).toList
  have len : t.length = Fintype.card V := by simp [t]
  have ne : t ≠ [] := by
    intro he
    have hp := Fintype.card_pos (α := V)
    simp [he] at len
    omega
  have fit : Fits K.support (letters t) := by
    have hp : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    let x : stdSimplex ℝ V :=
      ⟨fun _ => (Fintype.card V : ℝ)⁻¹,fun _ => (inv_pos.mpr hp).le,
        by simp [nsmul_eq_mul,mul_inv_cancel₀ hp.ne']⟩
    exact ⟨x,fun v _ => (K.mem_active x v).mpr (inv_pos.mpr hp)⟩
  apply wordNonzero t (Finset.nodup_toList (Finset.univ : Finset V))
  refine (rigid b carried t fit).symm.trans ?_
  change push c (a.m t.length (word t)) ∈ (⊥ : Submodule ℤ (Alternating V))
  refine viaWords (ha t ne fit) (push c) ?_
  rintro u hu ⟨x,hx,_⟩
  rw [pushWord c u]
  apply p160_l02
  intro nd
  have allColors : (u.map c).toFinset = Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).mp (by
      rw [List.toFinset_card_of_nodup nd,List.length_map]
      exact hu.trans len)
  have lt (i : V) (_ : i ∈ Finset.univ) : (f x).val i < x.val i := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp
      (show i ∈ (u.map c).toFinset by rw [allColors]; simp))
    exact hc v (hx hv)
  have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty lt
  rw [(f x).property.2,x.property.2] at h
  exact lt_irrefl _ h

end
end Kinsey.TopologyOfSurfaces.Chapter10
