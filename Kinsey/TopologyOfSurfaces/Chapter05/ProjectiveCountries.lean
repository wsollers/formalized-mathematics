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

abbrev M := MeshSpace mesh₃
abbrev V := Fin 6

def country (v : V) := {x : M | ∀ u, u ≠ v → x.val u < x.val v}
def Wins (v : V) (x : M) := ∀ u, x.val u ≤ x.val v

lemma opened (v : V) : IsOpen (country v) := by
  have eq : country v = ⋂ u : {w : V // w ≠ v}, {x : M | x.val u.val < x.val v} := by
    ext x
    simp [country]
  rw [eq]
  exact isOpen_iInter_of_finite fun u => isOpen_lt
    ((continuous_apply u.val).comp continuous_subtype_val)
    ((continuous_apply v).comp continuous_subtype_val)

lemma apart {a b : V} (ne : a ≠ b) : Disjoint (country a) (country b) :=
  disjoint_left.mpr fun _ ha hb => (ha b ne.symm).not_ge (hb a ne).le

private lemma incident : ∀ v : V, ∃ i, v ∈ mesh₃ i := by decide

private def corner (v : V) : M := by
  refine ⟨fun u => if u = v then 1 else 0,fun u => by
    by_cases h : u = v <;> simp [h],?_,by simp⟩
  obtain ⟨i,hi⟩ := incident v
  exact ⟨i,fun u hu => if_neg (fun h : u = v => hu (h.symm ▸ hi))⟩

private lemma corner_val (v u : V) : (corner v).val u = if u = v then 1 else 0 := by
  simp [corner]

private lemma win {v : V} {x : M} (hx : x ∈ country v) : Wins v x := by
  intro u
  by_cases eq : u = v
  · rw [eq]
  · exact (hx u eq).le

-- Move straight from the winning vertex to the point, staying in a
-- single triangle. A tie is possible only at the final endpoint.
private def spoke (v : V) (x : M) (h : Wins v x) : Path (corner v) x := by
  have pos : 0 < x.val v := by
    by_contra! hn
    have zero (u) : x.val u = 0 := le_antisymm ((h u).trans hn) (x.property.1 u)
    have total := x.property.2.2
    simp [zero] at total
  let f (t : unitInterval) := (1-t.val) • (corner v).val + t.val • x.val
  have good (t : unitInterval) :
      (∀ u, 0 ≤ f t u) ∧ OnMesh mesh₃ (f t) ∧ ∑ u, f t u = 1 := by
    refine ⟨fun u => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2)
      ((corner v).property.1 u)) (mul_nonneg t.property.1 (x.property.1 u)),?_,?_⟩
    · obtain ⟨i,off⟩ := x.property.2.1
      have hv : v ∈ mesh₃ i := Classical.byContradiction fun hn => pos.ne' (off v hn)
      refine ⟨i,fun u hu => ?_⟩
      have ne : u ≠ v := fun e => hu (e.symm ▸ hv)
      simp [f,corner_val,ne,off u hu]
    · simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,(corner v).property.2.2,x.property.2.2]
      ring
  exact { toFun := fun t => ⟨f t,good t⟩
          continuous_toFun := (show Continuous f by unfold f; fun_prop).subtype_mk _
          source' := Subtype.ext (by simp [f])
          target' := Subtype.ext (by simp [f]) }

private lemma inside {v : V} {x : M} (h : Wins v x) {t : unitInterval} (ht : t < 1) :
    spoke v x h t ∈ country v := by
  intro u ne
  change (1-t.val) * (corner v).val u + t.val * x.val u <
    (1-t.val) * (corner v).val v + t.val * x.val v
  rw [corner_val,corner_val,if_neg ne,if_pos rfl]
  have lt : t.val < 1 := ht
  linarith [mul_le_mul_of_nonneg_left (h u) t.property.1]

lemma connected (v : V) : IsPathConnected (country v) := by
  refine ⟨corner v,fun u ne => by simp [corner_val,ne],?_⟩
  intro x hx
  refine ⟨spoke v x (win hx),fun t => ?_⟩
  rcases lt_or_eq_of_le (show t ≤ (1 : unitInterval) from t.property.2) with ht|rfl
  · exact inside (win hx) ht
  · rw [Path.target]; exact hx

lemma touches {v : V} {x : M} (h : Wins v x) : x ∈ closure (country v) := by
  have endpt : (1 : unitInterval) ∈ closure (Ico 0 1) := by
    rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
  let f := spoke v x h
  have sub : f '' Ico 0 1 ⊆ country v := by
    rintro _ ⟨t,ht,rfl⟩
    exact inside h ht.2
  have hit := closure_mono sub (image_closure_subset_closure_image f.continuous
    (mem_image_of_mem f endpt))
  simpa using hit

private lemma triangle : ∀ a b : V, a ≠ b →
    ∃ i, a ∈ mesh₃ i ∧ b ∈ mesh₃ i ∧ ∃ c ∈ mesh₃ i, c ≠ a ∧ c ≠ b := by decide

-- Half of each dual edge runs from a side midpoint to the barycenter.
lemma border (a b : V) (ne : a ≠ b) :
    ∃ g : unitInterval → M, Continuous g ∧ Injective g ∧
      ∀ t, g t ∈ closure (country a) ∩ closure (country b) := by
  obtain ⟨i,ha,hb,c,hc,ca,cb⟩ := triangle a b ne
  let r (t : unitInterval) := (3-t.val)/6
  let w (t : unitInterval) (u : V) := (if u = a then r t else 0) +
    (if u = b then r t else 0) + (if u = c then t.val/3 else 0)
  have bounds (t : unitInterval) : 0 ≤ t.val/3 ∧ t.val/3 ≤ r t := by
    unfold r
    constructor <;> linarith [t.property.1,t.property.2]
  have good (t) : (∀ u, 0 ≤ w t u) ∧ OnMesh mesh₃ (w t) ∧ ∑ u, w t u = 1 := by
    have hr := (bounds t).1.trans (bounds t).2
    refine ⟨?_,⟨i,?_⟩,?_⟩
    · intro u
      unfold w
      split_ifs <;> linarith [(bounds t).1]
    · intro u hu
      have miss (v : V) (hv : v ∈ mesh₃ i) : u ≠ v := fun e => hu (e.symm ▸ hv)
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
  let U := fun v => e '' country v
  have carry {x : M} {v} (h : x ∈ closure (country v)) : e x ∈ closure (U v) :=
    image_closure_subset_closure_image e.continuous (mem_image_of_mem e h)
  refine ⟨U,fun v => ⟨e.isOpenMap _ (opened v),(connected v).image e.continuous⟩,
    ?_,?_,?_,exercise_5_19_incidence⟩
  · intro a b ne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp (apart ne) hx (e.injective eq ▸ hy)
  · apply iUnion_eq_univ_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ x.val Finset.univ_nonempty
    exact ⟨v,carry (touches (fun u => hv u (Finset.mem_univ _)))⟩
  · intro a b
    constructor
    · intro adj
      obtain ⟨g,hg,hi,hit⟩ := border a b adj.ne
      exact ⟨adj.ne,e ∘ g,e.continuous.comp hg,e.injective.comp hi,
        fun t => ⟨carry (hit t).1,carry (hit t).2⟩⟩
    · rintro ⟨ne,_⟩
      have full : ∀ v w : Fin 6, v ≠ w → ∃ i, v ∈ mesh₃ i ∧ w ∈ mesh₃ i := by decide
      exact ⟨ne,full a b ne⟩
abbrev SixCountriesOnTheProjectivePlane := exercise_5_19

end
end Kinsey.TopologyOfSurfaces.Chapter05
