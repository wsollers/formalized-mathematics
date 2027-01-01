import Kinsey.TopologyOfSurfaces.Chapter04.FlagStars
import Kinsey.TopologyOfSurfaces.Chapter04.SecondSubdivision

/-! The barycentric subdivision of a given triangulation is a triangulation of the same space. If
edges and vertex stars of the old one are as on a surface with boundary, the new one also has no
inner edge between two boundary vertices. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Function Set Topology Bary
noncomputable section

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X)
namespace Triangulation

/-- The corners of triangle `i`, numbered. -/
def num (i : I) : Fin 3 ≃ ↥(T.labels i) := (Finset.equivFinOfCardEq (T.three i)).symm

def cut (i : I) (k : Fin 3) : Pair V :=
  ⟨(T.labels i).erase (T.num i k).val,by
    rw [Finset.card_erase_of_mem (T.num i k).property,T.three]⟩

omit [DecidableEq V] in
lemma pair_ends (a : Pair V) : ∃ g : Bool → V, Injective g ∧ ∀ v, v ∈ a.val ↔ ∃ b, g b = v := by
  classical
  obtain ⟨x,y,n,e⟩ := Finset.card_eq_two.mp a.property
  refine ⟨fun b => if b then y else x,?_,fun v => ?_⟩
  · intro b c h
    cases b <;> cases c <;> simp_all
  · rw [e]
    simp [eq_comm]

def tipOf (a : Pair V) : Bool → V := (pair_ends a).choose
omit [DecidableEq V] in
lemma tipOf_inj (a : Pair V) : Injective (tipOf a) := (pair_ends a).choose_spec.1
omit [DecidableEq V] in
lemma tipOf_mem (a : Pair V) (v : V) : v ∈ a.val ↔ ∃ b, tipOf a b = v := (pair_ends a).choose_spec.2 v

lemma tip_in (i : I) (k : Fin 3) (b : Bool) : tipOf (T.cut i k) b ∈ T.labels i ∧
    tipOf (T.cut i k) b ≠ (T.num i k).val := by
  have := (tipOf_mem (T.cut i k) _).mpr ⟨b,rfl⟩
  exact (Finset.mem_erase.mp this).symm

/-- The triangles of a triangulation as a pattern of triangles glued along sides. -/
def pattern : Incidences V (Pair V) I where
  tip := tipOf
  side := T.cut
  corner i k := (T.num i k).val
  cornerAt i k b := (T.num i).symm ⟨_,(T.tip_in i k b).1⟩
  tipMatchesCorner i k b := by rw [Equiv.apply_symm_apply]
  distinct i k h := by
    have := congrArg Subtype.val ((T.num i).symm.injective h)
    exact Bool.false_ne_true (tipOf_inj _ this)
  opposite i k b h := (T.tip_in i k b).2 (congrArg Subtype.val ((Equiv.symm_apply_eq _).mp h))

lemma pattern_regular : regularIncidence T.pattern := by
  refine ⟨tipOf_inj,fun i k j h => ?_⟩
  by_contra n
  have e : (T.cut i k).val = (T.cut i j).val := congrArg Subtype.val h
  have : (T.num i j).val ∈ (T.cut i k).val :=
    Finset.mem_erase.mpr ⟨fun h => n ((T.num i).injective (Subtype.ext h)).symm,(T.num i j).property⟩
  rw [e] at this
  exact (Finset.mem_erase.mp this).1 rfl

/-- The point of triangle `i` with given weights at its numbered corners. -/
def toFace (i : I) (P : Tri) : Face (T.labels i) :=
  ⟨fun v => P.val ((T.num i).symm v),fun _ => P.property.1 _,
    (Equiv.sum_comp (T.num i).symm P.val).trans P.property.2⟩

lemma toFace_cont (i : I) : Continuous (T.toFace i) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  exact (continuous_apply ((T.num i).symm v)).comp continuous_subtype_val

lemma toFace_onto (i : I) : Surjective (T.toFace i) := fun p =>
  ⟨⟨fun k => p.val (T.num i k),fun _ => p.property.1 _,
    (Equiv.sum_comp (T.num i) p.val).trans p.property.2⟩,Subtype.ext (funext fun v => by simp [toFace])⟩

lemma weight_num (i : I) (P : Tri) (k : Fin 3) : weight (T.toFace i P) (T.num i k).val = P.val k := by
  simp [weight,toFace]

lemma weight_off (i : I) (P : Tri) {v : V} (h : v ∉ T.labels i) : weight (T.toFace i P) v = 0 := by
  simp [weight,h]

lemma toFace_inj (i : I) {P Q : Tri} (h : weight (T.toFace i P) = weight (T.toFace i Q)) : P = Q :=
  Subtype.ext (funext fun k => by rw [← T.weight_num i,h,T.weight_num])

lemma weight_vert (i : I) (k : Fin 3) (v : V) :
    weight (T.toFace i (vert k)) v = if v = (T.num i k).val then 1 else 0 := by
  by_cases h : v ∈ T.labels i
  · obtain ⟨j,hj⟩ := (T.num i).surjective ⟨v,h⟩
    obtain rfl : (T.num i j).val = v := congrArg Subtype.val hj
    rw [T.weight_num]
    by_cases e : j = k
    · subst e; simp [vert]
    · rw [if_neg fun h => e ((T.num i).injective (Subtype.ext h))]
      simp [vert,e]
  · rw [T.weight_off i _ h,if_neg]
    rintro rfl
    exact h (T.num i k).property

lemma weight_along (i : I) (k : Fin 3) (t : unitInterval) (v : V) :
    weight (T.toFace i (along T.pattern i k t)) v =
      (if v = tipOf (T.cut i k) false then 1-t.val else 0) +
        if v = tipOf (T.cut i k) true then t.val else 0 := by
  by_cases h : v ∈ T.labels i
  · obtain ⟨j,hj⟩ := (T.num i).surjective ⟨v,h⟩
    obtain rfl : (T.num i j).val = v := congrArg Subtype.val hj
    rw [T.weight_num]
    have at' (b) : j = T.pattern.cornerAt i k b ↔ (T.num i j).val = tipOf (T.cut i k) b := by
      rw [show T.pattern.cornerAt i k b = (T.num i).symm ⟨_,(T.tip_in i k b).1⟩ from rfl,
        Equiv.eq_symm_apply,Subtype.ext_iff]
    change (if j = _ then _ else _) + (if j = _ then _ else _) = _
    simp only [at']
  · rw [T.weight_off i _ h,if_neg,if_neg,add_zero] <;>
      (rintro rfl; exact h (T.tip_in i k _).1)

def spread (x : Σ _ : I, Tri) : X := T.chart x.1 (T.toFace x.1 x.2)

lemma spread_quotient : IsQuotientMap T.spread := by
  refine isQuotientMap_iff_isClosed.mpr ⟨fun x => ?_,fun U => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨i,p,rfl⟩ := mem_iUnion.mp (T.cover.ge (mem_univ x))
    obtain ⟨P,rfl⟩ := T.toFace_onto i p
    exact ⟨⟨i,P⟩,rfl⟩
  · exact h.preimage (continuous_sigma fun i => (T.continuous i).comp (T.toFace_cont i))
  · refine T.finalTopology U fun i => ?_
    have c : IsClosed ((fun P : Tri => (⟨i,P⟩ : Σ _ : I, Tri)) ⁻¹' (T.spread ⁻¹' U)) :=
      h.preimage continuous_sigmaMk
    have e : T.chart i ⁻¹' U = T.toFace i ''
        ((fun P : Tri => (⟨i,P⟩ : Σ _ : I, Tri)) ⁻¹' (T.spread ⁻¹' U)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨P,rfl⟩ := T.toFace_onto i p
        exact ⟨P,hp,rfl⟩
      · rintro ⟨P,hP,rfl⟩; exact hP
    rw [e]
    exact (c.isCompact.image (T.toFace_cont i)).isClosed

lemma spread_glued {x y : Σ _ : I, Tri} (h : Glued T.pattern x y) : T.spread x = T.spread y := by
  refine (T.fibers _ _ _ _).mpr (funext fun v => ?_)
  cases h with
  | @side i k j l h t =>
    have h' : T.cut i k = T.cut j l := h
    rw [T.weight_along,T.weight_along,h']
  | @corner i k j l h =>
    have h' : (T.num i k).val = (T.num j l).val := h
    rw [T.weight_vert,T.weight_vert,h']

lemma corner_of (j : I) {v : V} (h : v ∈ T.labels j) : ∃ k, (T.num j k).val = v := by
  obtain ⟨k,hk⟩ := (T.num j).surjective ⟨v,h⟩
  exact ⟨k,congrArg Subtype.val hk⟩

lemma spread_same {x y : Σ _ : I, Tri} (h : T.spread x = T.spread y) :
    (Quot.mk (Glued T.pattern) x) = Quot.mk _ y := by
  obtain ⟨i,P⟩ := x
  obtain ⟨j,Q⟩ := y
  have w : weight (T.toFace i P) = weight (T.toFace j Q) := (T.fibers _ _ _ _).mp h
  by_cases ij : i = j
  · subst ij
    rw [T.toFace_inj i w]
  obtain ⟨k,hk⟩ : ∃ k, P.val k = 0 := by
    by_contra n
    push Not at n
    refine ij (T.unique (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [T.three,T.three])))
    obtain ⟨k,rfl⟩ := T.corner_of i hv
    by_contra out
    have := congrFun w (T.num i k).val
    rw [T.weight_num,T.weight_off j Q out] at this
    exact n k this
  let c := T.pattern.cornerAt i k false
  let d := T.pattern.cornerAt i k true
  have cd : c ≠ d := T.pattern.distinct i k
  have ck : c ≠ k := T.pattern.opposite i k false
  have dk : d ≠ k := T.pattern.opposite i k true
  have sum : P.val c + P.val d = 1 := by
    have s := P.property.2
    rw [Fin.sum_univ_three] at s
    generalize c = c at *
    generalize d = d at *
    fin_cases c <;> fin_cases d <;> fin_cases k <;> simp_all <;> linarith
  let t : unitInterval := ⟨P.val d,P.property.1 d,by linarith [P.property.1 c]⟩
  have Pt : P = along T.pattern i k t := by
    refine Subtype.ext (funext fun m => ?_)
    change _ = (if m = c then 1-P.val d else 0) + if m = d then P.val d else 0
    have : m = c ∨ m = d ∨ m = k := by omega
    rcases this with rfl | rfl | rfl
    · simp [cd]; linarith
    · simp [cd.symm]
    · simp [ck.symm,dk.symm,hk]
  have vc : (T.num i c).val = tipOf (T.cut i k) false := (T.pattern.tipMatchesCorner i k false).symm
  have vd : (T.num i d).val = tipOf (T.cut i k) true := (T.pattern.tipMatchesCorner i k true).symm
  have inside (m) (hm : P.val m ≠ 0) : (T.num i m).val ∈ T.labels j := by
    by_contra out
    have := congrFun w (T.num i m).val
    rw [T.weight_num,T.weight_off j Q out] at this
    exact hm this
  have point (m : Fin 3) (hP : P = vert m) :
      (Quot.mk (Glued T.pattern) ⟨i,P⟩) = Quot.mk _ ⟨j,Q⟩ := by
    obtain ⟨l,hl⟩ := T.corner_of j (inside m (by rw [hP]; simp [vert]))
    have hQ : Q = vert l := by
      refine T.toFace_inj j (funext fun v => ?_)
      rw [← w,hP,T.weight_vert,T.weight_vert,hl]
    rw [hP,hQ]
    exact Quot.sound (.corner hl.symm)
  have others (m n : Fin 3) (mn : m ≠ n) (mk : m ≠ k) (nk : n ≠ k) (h0 : P.val m = 0)
      (h1 : P.val n = 1) : P = vert n := by
    refine Subtype.ext (funext fun u => ?_)
    have : u = m ∨ u = n ∨ u = k := by omega
    rcases this with rfl | rfl | rfl
    · rw [h0]; simp [vert,mn]
    · rw [h1]; simp [vert]
    · rw [hk]; simp [vert,nk.symm]
  by_cases hc : P.val c = 0
  · exact point d (others c d cd ck dk hc (by linarith))
  by_cases hd : P.val d = 0
  · exact point c (others d c cd.symm dk ck hd (by linarith))
  have sub : (T.cut i k).val ⊆ T.labels j := by
    intro v hv
    obtain ⟨b,rfl⟩ := (tipOf_mem _ _).mp hv
    cases b
    · exact vc ▸ inside c hc
    · exact vd ▸ inside d hd
  have one : (T.labels j \ (T.cut i k).val).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub,T.three,(T.cut i k).property]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
  have zj := Finset.mem_sdiff.mp (hz.ge (Finset.mem_singleton_self z))
  obtain ⟨l,rfl⟩ := T.corner_of j zj.1
  have side : T.cut i k = T.cut j l := by
    refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
      (by rw [(T.cut i k).property,(T.cut j l).property]))
    exact Finset.mem_erase.mpr ⟨fun e => zj.2 (e ▸ hv),sub hv⟩
  have hQ : Q = along T.pattern j l t := by
    refine T.toFace_inj j (funext fun v => ?_)
    rw [← w,Pt,T.weight_along,T.weight_along,side]
  rw [hQ]
  conv_lhs => rw [Pt]
  exact Quot.sound (.side side t)

/-- The glued pattern of a triangulation is its space. -/
theorem pattern_space : ∃ e : Realized T.pattern ≃ₜ X,
    ∀ i P, e (point T.pattern i P) = T.chart i (T.toFace i P) := by
  let g : Realized T.pattern → X := Quot.lift T.spread fun _ _ => T.spread_glued
  have gc : Continuous g := continuous_quot_lift _ T.spread_quotient.continuous
  have gq : IsQuotientMap g := .of_comp continuous_quot_mk gc T.spread_quotient
  have gi : Injective g := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact T.spread_same h
  let q := Equiv.ofBijective g ⟨gi,gq.surjective⟩
  refine ⟨⟨q,gc,gq.continuous_iff.mpr ?_⟩,fun _ _ => rfl⟩
  rw [show q.invFun ∘ g = id from funext q.left_inv]
  exact continuous_id

lemma pattern_flags [DecidableEq I] : ∃ P : Flags T.labels (Flag I),
    ∀ p, flagLabels T.pattern p = (P.v p,P.e p,P.f p) := by
  refine ⟨⟨fun p => (flagLabels T.pattern p).1,fun p => (flagLabels T.pattern p).2.1,Prod.fst,?_,?_,?_,?_⟩,
    fun _ => rfl⟩
  · exact fun p => (tipOf_mem _ _).mpr ⟨p.2.2,rfl⟩
  · exact fun p => Finset.erase_subset _ _
  · intro x a i hx hs
    have one : (T.labels i \ a.val).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs,T.three,a.property]
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
    have zj := Finset.mem_sdiff.mp (hz.ge (Finset.mem_singleton_self z))
    obtain ⟨l,rfl⟩ := T.corner_of i zj.1
    have side : T.cut i l = a := by
      refine (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
        (by rw [a.property,(T.cut i l).property]))).symm
      exact Finset.mem_erase.mpr ⟨fun e => zj.2 (e ▸ hv),hs hv⟩
    subst side
    obtain ⟨b,hb⟩ := (tipOf_mem _ _).mp hx
    exact ⟨(i,l,b),hb,rfl,rfl⟩
  · exact fun p q hv he hf => p081_l12 T.pattern T.pattern_regular (Prod.ext hv (Prod.ext he hf))

end Triangulation

/-- If a triangulation satisfies the first two conditions of Definition 4.16, its barycentric
subdivision triangulates the same space and satisfies all three. Each new triangle lies in the
old triangle it is named after. -/
theorem p093_l17 [DecidableEq I]
    (edges : ∀ e : Finset V, e.card = 2 → (edgeStar T.labels e).Nonempty →
      BoundaryEdge T.labels e ∨ ∃ i j, i ≠ j ∧ edgeStar T.labels e = {i,j})
    (stars : ∀ v, (incident T.labels v).Nonempty → cyclicStar T.labels v ∨ openStar T.labels v) :
    ∃ S : Triangulation (Flag I) (NewPoint V (Pair V) I) X,
      S.labels = names T.pattern ∧ (∀ p, range (S.chart p) ⊆ range (T.chart p.1)) ∧
      definition_4_16 S := by
  obtain ⟨e,he⟩ := T.pattern_space
  let S := (firstSubdivision T.pattern T.pattern_regular).rename (.refl _) (.refl _) e
  have labels : S.labels = names T.pattern := funext fun _ => Finset.map_refl
  refine ⟨S,labels,?_,?_⟩
  · rintro p _ ⟨q,rfl⟩
    exact ⟨_,(he _ _).symm⟩
  · obtain ⟨P,hP⟩ := T.pattern_flags
    have c := P.conditions T.three
    obtain rfl : ‹DecidableEq V› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    classical
    have n : S.labels = P.names := labels.trans (funext fun p => by
      have f : p.1 = P.f p := congrArg (fun q => q.2.2) (hP p)
      rw [names,hP,f,Flags.names])
    rw [definition_4_16,n]
    exact c edges stars
abbrev BarycentricSubdivisionSeparatesRims := @p093_l17

end
end Kinsey.TopologyOfSurfaces.Chapter04
