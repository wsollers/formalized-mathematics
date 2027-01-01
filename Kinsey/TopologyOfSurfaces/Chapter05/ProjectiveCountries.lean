import Kinsey.TopologyOfSurfaces.Chapter04.ProjectiveMesh
import Kinsey.TopologyOfSurfaces.Chapter05.Heawood

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Set Function
noncomputable section

theorem projectiveCensus :
    ∃ T : Triangulation (Fin 10) (Fin 6) ProjectivePlane, T.labels = mesh₃ ∧
      TriangulatedSurface T ∧ census T.labels = ⟨6,15,10⟩ := by
  obtain ⟨T,eq,h⟩ := exercise_4_10
  exact ⟨T,eq,h,by rw [eq]; exact exercise_5_15_2_examples.2.1⟩

namespace DualCountries

variable {m n : ℕ} {L : Mesh m n}

local notation "V" => Fin n
local notation "M" => MeshSpace L

def country (v : V) := {x : M | ∀ u, u ≠ v → x.val u < x.val v}
def Wins (v : V) (x : M) := ∀ u, x.val u ≤ x.val v

lemma opened (v : V) : IsOpen (country (L := L) v) := by
  have eq : country (L := L) v = ⋂ u : {w : V // w ≠ v}, {x : M | x.val u.val < x.val v} := by
    ext x
    simp [country]
  rw [eq]
  exact isOpen_iInter_of_finite fun u => isOpen_lt
    ((continuous_apply u.val).comp continuous_subtype_val)
    ((continuous_apply v).comp continuous_subtype_val)

lemma apart {a b : V} (ne : a ≠ b) : Disjoint (country (L := L) a) (country b) :=
  disjoint_left.mpr fun _ ha hb => (ha b ne.symm).not_ge (hb a ne).le

private def corner (v : V) (incident : ∃ i, v ∈ L i) : M := by
  refine ⟨fun u => if u = v then 1 else 0,fun u => by
    by_cases h : u = v <;> simp [h],?_,by simp⟩
  obtain ⟨i,hi⟩ := incident
  exact ⟨i,fun u hu => if_neg (fun h : u = v => hu (h.symm ▸ hi))⟩

private lemma corner_val (v u : V) (hv : ∃ i, v ∈ L i) : (corner v hv).val u = if u = v then 1 else 0 := by
  simp [corner]

private lemma win {v : V} {x : M} (hx : x ∈ country v) : Wins v x := by
  intro u
  by_cases eq : u = v
  · rw [eq]
  · exact (hx u eq).le

-- Move straight from the winning vertex to the point, staying in a
-- single triangle. A tie is possible only at the final endpoint.
private def spoke (v : V) (x : M) (hi : ∃ i, v ∈ L i) (h : Wins v x) :
    Path (corner v hi) x := by
  have pos : 0 < x.val v := by
    by_contra! hn
    have zero (u) : x.val u = 0 := le_antisymm ((h u).trans hn) (x.property.1 u)
    have total := x.property.2.2
    simp [zero] at total
  let f (t : unitInterval) := (1-t.val) • (corner v hi).val + t.val • x.val
  have good (t : unitInterval) :
      (∀ u, 0 ≤ f t u) ∧ OnMesh L (f t) ∧ ∑ u, f t u = 1 := by
    refine ⟨fun u => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
      ((corner v hi).property.1 u)) (mul_nonneg t.property.1 (x.property.1 u)),?_,?_⟩
    · obtain ⟨i,off⟩ := x.property.2.1
      have hv : v ∈ L i := Classical.byContradiction fun hn => pos.ne' (off v hn)
      refine ⟨i,fun u hu => ?_⟩
      have ne : u ≠ v := fun e => hu (e.symm ▸ hv)
      simp [f,corner_val,ne,off u hu]
    · simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,(corner v hi).property.2.2,x.property.2.2]
      ring
  exact { toFun := fun t => ⟨f t,good t⟩
          continuous_toFun := (show Continuous f by unfold f; fun_prop).subtype_mk _
          source' := Subtype.ext (by simp [f])
          target' := Subtype.ext (by simp [f]) }

private lemma inside {v : V} {x : M} (hi : ∃ i, v ∈ L i) (h : Wins v x) {t : unitInterval} (ht : t < 1) :
    spoke v x hi h t ∈ country v := by
  intro u ne
  change (1-t.val) * (corner v hi).val u + t.val * x.val u <
    (1-t.val) * (corner v hi).val v + t.val * x.val v
  rw [corner_val,corner_val,if_neg ne,if_pos rfl]
  have lt : t.val < 1 := ht
  linarith [mul_le_mul_of_nonneg_left (h u) t.property.1]

lemma connected (v : V) (hi : ∃ i, v ∈ L i) : IsPathConnected (country (L := L) v) := by
  refine ⟨corner v hi,fun u ne => by simp [corner_val,ne],?_⟩
  intro x hx
  refine ⟨spoke v x hi (win hx),fun t => ?_⟩
  rcases lt_or_eq_of_le (show t ≤ (1 : unitInterval) from t.property.2) with ht|rfl
  · exact inside hi (win hx) ht
  · rw [Path.target]; exact hx

lemma incident_of {v : V} {x : M} (h : Wins v x) : ∃ i, v ∈ L i := by
  obtain ⟨i,off⟩ := x.property.2.1
  refine ⟨i,Classical.byContradiction fun hn => ?_⟩
  have zero (u) : x.val u = 0 := le_antisymm ((h u).trans (off v hn).le) (x.property.1 u)
  have total := x.property.2.2
  simp [zero] at total

lemma touches {v : V} {x : M} (h : Wins v x) : x ∈ closure (country v) := by
  have hi := incident_of h
  have endpt : (1 : unitInterval) ∈ closure (Ico 0 1) := by
    rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
  let f := spoke v x hi h
  have sub : f '' Ico 0 1 ⊆ country v := by
    rintro _ ⟨t,ht,rfl⟩
    exact inside hi h ht.2
  have hit := closure_mono sub (image_closure_subset_closure_image f.continuous
    (mem_image_of_mem f endpt))
  simpa using hit

-- A point of the closure has no coordinate above that of the country.
lemma wins {v : V} {x : M} (h : x ∈ closure (country v)) : Wins v x := by
  intro u
  have closed : IsClosed {y : M | y.val u ≤ y.val v} := isClosed_le
    ((continuous_apply u).comp continuous_subtype_val)
    ((continuous_apply v).comp continuous_subtype_val)
  exact closure_minimal (fun y hy => win hy u) closed h

lemma meets {a b : V} {x : M} (ha : x ∈ closure (country a)) (hb : x ∈ closure (country b)) :
    ∃ i, a ∈ L i ∧ b ∈ L i := by
  have same : x.val a = x.val b := le_antisymm (wins hb a) (wins ha b)
  have pos : x.val a ≠ 0 := fun h => by
    have zero (u) : x.val u = 0 := le_antisymm ((wins ha u).trans h.le) (x.property.1 u)
    have total := x.property.2.2
    simp [zero] at total
  obtain ⟨i,off⟩ := x.property.2.1
  exact ⟨i,Classical.byContradiction fun h => pos (off a h),
    Classical.byContradiction fun h => pos (same.trans (off b h))⟩

-- Half of each dual edge runs from a side midpoint to the barycenter.
lemma border (three : ∀ i, (L i).card = 3) (a b : V) (ne : a ≠ b) {i : Fin m}
    (ha : a ∈ L i) (hb : b ∈ L i) :
    ∃ g : unitInterval → M, Continuous g ∧ Injective g ∧
      ∀ t, g t ∈ closure (country a) ∩ closure (country b) := by
  obtain ⟨c,hc,ca,cb⟩ : ∃ c ∈ L i, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have sub : L i ⊆ {a,b} := fun c hc => by
      by_cases ca : c = a
      · simp [ca]
      · simp [h c hc ca]
    have := Finset.card_le_card sub
    rw [three,Finset.card_pair ne] at this
    omega
  let r (t : unitInterval) := (3-t.val)/6
  let w (t : unitInterval) (u : V) := (if u = a then r t else 0) +
    (if u = b then r t else 0) + (if u = c then t.val/3 else 0)
  have bounds (t : unitInterval) : 0 ≤ t.val/3 ∧ t.val/3 ≤ r t := by
    unfold r
    constructor <;> linarith [t.property.1,t.property.2]
  have good (t) : (∀ u, 0 ≤ w t u) ∧ OnMesh L (w t) ∧ ∑ u, w t u = 1 := by
    have hr := (bounds t).1.trans (bounds t).2
    refine ⟨?_,⟨i,?_⟩,?_⟩
    · intro u
      unfold w
      split_ifs <;> linarith [(bounds t).1]
    · intro u hu
      have miss (v : V) (hv : v ∈ L i) : u ≠ v := fun e => hu (e.symm ▸ hv)
      simp [w,miss a ha,miss b hb,miss c hc]
    · simp [w,r,Finset.sum_add_distrib]
      <;> ring
  let g : unitInterval → M := fun t => ⟨w t,good t⟩
  have third (t) : (g t).val c = t.val/3 := by simp [g,w,ca,cb]
  refine ⟨g,?_,?_,?_⟩
  · suffices Continuous w from this.subtype_mk _
    apply continuous_pi
    intro u
    unfold w r
    split_ifs <;> fun_prop
  · intro t s eq
    have same := congrArg (fun x : M => x.val c) eq
    rw [third,third] at same
    exact Subtype.ext (by linarith)
  · intro t
    have high (u : V) : w t u ≤ r t := by
      by_cases ua : u = a
      · subst u; simp [w,ne,ca.symm]
      by_cases ub : u = b
      · subst u; simp [w,ne.symm,cb.symm]
      by_cases uc : u = c
      · subst u; simpa [w,ca,cb] using (bounds t).2
      · simpa [w,ua,ub,uc] using (bounds t).1.trans (bounds t).2
    refine ⟨touches (fun u => ?_),touches (fun u => ?_)⟩
    · exact (high u).trans_eq (by change r t = w t a; simp [w,ne,ca.symm])
    · exact (high u).trans_eq (by change r t = w t b; simp [w,ne.symm,cb.symm])

/-- The countries dual to the vertices of a mesh, drawn on any space the mesh represents. -/
theorem drawn {X : Type*} [TopologicalSpace X] [Nonempty V] (e : MeshSpace L ≃ₜ X)
    (three : ∀ i, (L i).card = 3) (inc : ∀ v, ∃ i, v ∈ L i) :
    ∃ U : V → Set X,
      (∀ v, IsOpen (U v) ∧ IsPathConnected (U v)) ∧
      (∀ a b, a ≠ b → Disjoint (U a) (U b)) ∧
      (⋃ v, closure (U v)) = univ ∧
      (∀ a b, (contacts L).Adj a b ↔ a ≠ b ∧
        ∃ g : unitInterval → X, Continuous g ∧ Injective g ∧
          ∀ t, g t ∈ closure (U a) ∩ closure (U b)) := by
  let U := fun v => e '' country v
  have carry (v) : closure (U v) = e '' closure (country v) := (e.image_closure _).symm
  refine ⟨U,fun v => ⟨e.isOpenMap _ (opened v),(connected v (inc v)).image e.continuous⟩,
    ?_,?_,?_⟩
  · intro a b ne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (apart ne) hx (e.injective eq ▸ hy)
  · apply iUnion_eq_univ_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ x.val Finset.univ_nonempty
    exact ⟨v,by
      rw [carry]; exact mem_image_of_mem e (touches (fun u => hv u (Finset.mem_univ _)))⟩
  · intro a b
    constructor
    · rintro ⟨ne,i,ha,hb⟩
      obtain ⟨g,hg,hi,hit⟩ := border three a b ne ha hb
      refine ⟨ne,e ∘ g,e.continuous.comp hg,e.injective.comp hi,fun t => ?_⟩
      rw [carry,carry]
      exact ⟨mem_image_of_mem e (hit t).1,mem_image_of_mem e (hit t).2⟩
    · rintro ⟨ne,g,_,_,hit⟩
      have h := hit 0
      rw [carry,carry] at h
      obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := h
      rw [← ex] at ey
      exact ⟨ne,meets hx (e.injective ey ▸ hy)⟩

end DualCountries

open DualCountries in
theorem exercise_5_19 :
    ∃ U : Fin 6 → Set ProjectivePlane,
      (∀ v, IsOpen (U v) ∧ IsPathConnected (U v)) ∧
      (∀ a b, a ≠ b → Disjoint (U a) (U b)) ∧
      (⋃ v, closure (U v)) = univ ∧
      (∀ a b, (contacts mesh₃).Adj a b ↔ a ≠ b ∧
        ∃ g : unitInterval → ProjectivePlane, Continuous g ∧ Injective g ∧
          ∀ t, g t ∈ closure (U a) ∩ closure (U b)) ∧
      ∀ k, (contacts mesh₃).Colorable k ↔ 6 ≤ k := by
  obtain ⟨e⟩ := exercise_4_13_3
  obtain ⟨U,h₁,h₂,h₃,h₄⟩ := drawn e (by decide) (by decide)
  exact ⟨U,h₁,h₂,h₃,h₄,exercise_5_19_incidence⟩
abbrev SixCountriesOnTheProjectivePlane := exercise_5_19

end
end Kinsey.TopologyOfSurfaces.Chapter05
