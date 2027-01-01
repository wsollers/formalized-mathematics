import Kinsey.TopologyOfSurfaces.Chapter04.StarCharts
import Kinsey.TopologyOfSurfaces.Chapter05.Triangulations

/-! The open simplices of a finite triangulation form a cell complex, and its
Euler characteristic is the count of vertices, edges and triangles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Set Function Topology
noncomputable section

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X)

/-- The open simplex on `s`: the points whose positive coordinates are those of `s`. -/
def openSimplex (s : Finset V) : Set X := {x | ∀ v, 0 < coordinate T x v ↔ v ∈ s}

lemma open_zero {s : Finset V} {x : X} (h : x ∈ openSimplex T s) {v : V} (hv : v ∉ s) :
    coordinate T x v = 0 :=
  le_antisymm (not_lt.mp fun a => hv ((h v).mp a)) (coordinate_nonneg T x v)

lemma open_same {s t : Finset V} {x : X} (h : x ∈ openSimplex T s) (k : x ∈ openSimplex T t) : s = t :=
  Finset.ext fun v => (h v).symm.trans (k v)

lemma open_total {s : Finset V} {i : I} (hs : s ⊆ T.labels i) {x : X} (off : ∀ v, v ∉ s → coordinate T x v = 0) :
    ∑ v ∈ s, coordinate T x v = 1 := by
  rw [← coordinate_total T (tile_of_support T fun v hv => off v fun a => hv (hs a))]
  exact Finset.sum_subset hs fun v _ h => off v h

/-- Unnormalized coordinates with value one at the chosen vertex. -/
def spreadAt (s : Finset V) (a : V) (u : ↥(s.erase a) → ℝ) (v : V) : ℝ :=
  if h : v ∈ s.erase a then Real.exp (u ⟨v,h⟩) else if v = a then 1 else 0

lemma spread_cont (s : Finset V) (a v : V) : Continuous fun u => spreadAt s a u v := by
  unfold spreadAt
  by_cases h : v ∈ s.erase a
  · simp only [dif_pos h]
    exact Real.continuous_exp.comp (continuous_apply _)
  · simp only [dif_neg h]
    exact continuous_const

lemma spread_pos {s : Finset V} {a : V} (ha : a ∈ s) (u v) : 0 < spreadAt s a u v ↔ v ∈ s := by
  unfold spreadAt
  by_cases h : v ∈ s.erase a
  · rw [dif_pos h]
    exact iff_of_true (Real.exp_pos _) (Finset.mem_of_mem_erase h)
  · rw [dif_neg h]
    by_cases e : v = a
    · rw [if_pos e]
      exact iff_of_true one_pos (e ▸ ha)
    · rw [if_neg e]
      exact iff_of_false (lt_irrefl _) fun hv => h (Finset.mem_erase.mpr ⟨e,hv⟩)

lemma spread_nonneg (s : Finset V) (a : V) (u v) : 0 ≤ spreadAt s a u v := by
  unfold spreadAt
  split
  · exact (Real.exp_pos _).le
  · split <;> norm_num

lemma spread_off {s : Finset V} {a : V} (ha : a ∈ s) (u) {v : V} (hv : v ∉ s) : spreadAt s a u v = 0 :=
  le_antisymm (not_lt.mp fun h => hv ((spread_pos ha u v).mp h)) (spread_nonneg _ _ _ _)

lemma spread_sum {s t : Finset V} {a : V} (ha : a ∈ s) (hs : s ⊆ t) (u) : 0 < ∑ v ∈ t, spreadAt s a u v :=
  Finset.sum_pos' (fun _ _ => spread_nonneg _ _ _ _) ⟨a,hs ha,(spread_pos ha u a).mpr ha⟩

/-- Normalized exponentials, as a point of a triangle containing the simplex. -/
def soft {s t : Finset V} {a : V} (ha : a ∈ s) (hs : s ⊆ t) (u : ↥(s.erase a) → ℝ) : Face t :=
  ⟨fun v : ↥t => spreadAt s a u v.val / ∑ w ∈ t, spreadAt s a u w,
    fun _ => div_nonneg (spread_nonneg _ _ _ _) (spread_sum ha hs u).le,by
      rw [← Finset.sum_div,Finset.sum_coe_sort t (spreadAt s a u)]
      exact div_self (spread_sum ha hs u).ne'⟩

lemma soft_cont {s t : Finset V} {a : V} (ha : a ∈ s) (hs : s ⊆ t) : Continuous (soft ha hs) :=
  Continuous.subtype_mk (continuous_pi fun v : ↥t => (spread_cont s a v.val).div
    (continuous_finsetSum _ fun w _ => spread_cont s a w) fun u => (spread_sum ha hs u).ne') _

lemma soft_weight {s t : Finset V} {a : V} (ha : a ∈ s) (hs : s ⊆ t) (u) (v : V) :
    weight (soft ha hs u) v = spreadAt s a u v / ∑ w ∈ t, spreadAt s a u w := by
  by_cases h : v ∈ t
  · simp [weight,h,soft]
  · rw [spread_off ha u fun a => h (hs a),zero_div]
    exact dif_neg h

lemma soft_mem {s : Finset V} {a : V} (ha : a ∈ s) {i : I} (hs : s ⊆ T.labels i) (u) :
    T.chart i (soft ha hs u) ∈ openSimplex T s := fun v => by
  rw [coordinate_chart,soft_weight,div_pos_iff_of_pos_right (spread_sum ha hs u)]
  exact spread_pos ha u v

/-- Logarithms of coordinate ratios identify an open simplex with a Euclidean space. -/
def openChart {s : Finset V} {a : V} (ha : a ∈ s) {i : I} (hs : s ⊆ T.labels i) :
    ↥(openSimplex T s) ≃ₜ (↥(s.erase a) → ℝ) where
  toFun x v := Real.log (coordinate T x.val v.val / coordinate T x.val a)
  invFun u := ⟨T.chart i (soft ha hs u),soft_mem T ha hs u⟩
  left_inv x := by
    have pa := (x.property a).mpr ha
    have key (v) : spreadAt s a (fun v => Real.log (coordinate T x.val v.val / coordinate T x.val a)) v =
        coordinate T x.val v / coordinate T x.val a := by
      unfold spreadAt
      by_cases h : v ∈ s.erase a
      · rw [dif_pos h]
        exact Real.exp_log (div_pos ((x.property v).mpr (Finset.mem_of_mem_erase h)) pa)
      · rw [dif_neg h]
        by_cases e : v = a
        · rw [if_pos e,e,div_self pa.ne']
        · rw [if_neg e,open_zero T x.property fun hv => h (Finset.mem_erase.mpr ⟨e,hv⟩),zero_div]
    have tot : ∑ v ∈ T.labels i, coordinate T x.val v = 1 :=
      coordinate_total T (tile_of_support T fun v hv => open_zero T x.property fun a => hv (hs a))
    refine Subtype.ext (coordinate_inj T (funext fun v => ?_))
    change coordinate T (T.chart i (soft ha hs _)) v = _
    rw [coordinate_chart,soft_weight,key,Finset.sum_congr rfl fun w _ => key w,← Finset.sum_div,tot,
      div_div_div_cancel_right₀ pa.ne',div_one]
  right_inv u := by
    funext v
    change Real.log (coordinate T (T.chart i (soft ha hs u)) v.val / coordinate T (T.chart i (soft ha hs u)) a) = u v
    rw [coordinate_chart,soft_weight,soft_weight,div_div_div_cancel_right₀ (spread_sum ha hs u).ne']
    have one : spreadAt s a u a = 1 := by simp [spreadAt]
    rw [one,div_one]
    unfold spreadAt
    rw [dif_pos v.property,Real.log_exp]
  continuous_toFun := continuous_pi fun v => by
    have c (w : V) : Continuous fun x : ↥(openSimplex T s) => coordinate T x.val w :=
      (coordinate_cont T w).comp continuous_subtype_val
    exact ((c v.val).div (c a) fun x => ((x.property a).mpr ha).ne').log fun x =>
      (div_pos ((x.property v.val).mpr (Finset.mem_of_mem_erase v.property)) ((x.property a).mpr ha)).ne'
  continuous_invFun := Continuous.subtype_mk ((T.continuous i).comp (soft_cont ha hs)) _

lemma open_disc {s : Finset V} (hn : s.Nonempty) {i : I} (hs : s ⊆ T.labels i) :
    Nonempty (↥(openSimplex T s) ≃ₜ Disc (s.card - 1)) := by
  obtain ⟨a,ha⟩ := hn
  have c : Fintype.card ↥(s.erase a) = s.card - 1 := by rw [Fintype.card_coe,Finset.card_erase_of_mem ha]
  let e : ↥(s.erase a) ≃ Fin (s.card - 1) := Fintype.equivFinOfCardEq c
  exact ⟨(openChart T ha hs).trans ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).trans
    ((PiLp.homeomorph 2 (fun _ : Fin (s.card - 1) => ℝ)).symm.trans Homeomorph.unitBall))⟩

/-- A closed simplex is the closure of its open simplex. -/
lemma open_closure {s : Finset V} (hn : s.Nonempty) {i : I} (hs : s ⊆ T.labels i) :
    closure (openSimplex T s) = {x | ∀ v, v ∉ s → coordinate T x v = 0} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x h v hv => open_zero T h hv) ?_
    simp only [setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (coordinate_cont T v) continuous_const
  · intro x hx
    obtain ⟨a,ha⟩ := hn
    obtain ⟨p,hp⟩ := tile_of_support T fun v hv => hx v fun a => hv (hs a)
    let q := soft ha hs 0
    let γ : unitInterval → Face (T.labels i) := fun t =>
      ⟨fun v => (1-t.val) * p.val v + t.val * q.val v,
        (convex_stdSimplex ℝ _) p.property q.property (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩
    have γc : Continuous γ := Continuous.subtype_mk (continuous_pi fun v => by fun_prop) _
    have γw (t v) : weight (γ t) v = (1-t.val) * weight p v + t.val * weight q v := by
      by_cases h : v ∈ T.labels i
      · simp [weight,h,γ]
      · simp [weight,h]
    have start : T.chart i (γ 0) = x := by
      rw [← hp]
      congr 1
      exact weight_ext (funext fun v => by rw [γw]; simp)
    have inside (t : unitInterval) (ht : 0 < t.val) : T.chart i (γ t) ∈ openSimplex T s := fun v => by
      rw [coordinate_chart,γw,← coordinate_chart T i p,hp]
      have hq := soft_mem T ha hs 0 v
      rw [coordinate_chart] at hq
      by_cases h : v ∈ s
      · exact iff_of_true (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr t.property.2) (coordinate_nonneg T x v)) (mul_pos ht (hq.mpr h))) h
      · refine iff_of_false ?_ h
        have zq : weight q v = 0 := by
          rw [← coordinate_chart T i q]; exact open_zero T (soft_mem T ha hs 0) h
        rw [hx v h,zq]; simp
    have z : (0 : unitInterval) ∈ closure {t : unitInterval | 0 < t.val} := by
      have : closure {t : unitInterval | (0 : unitInterval) < t} = Ici 0 := closure_Ioi' ⟨1,mem_Ioi.mpr zero_lt_one⟩
      exact this.ge (self_mem_Ici)
    rw [← start]
    have whole : Continuous fun t => T.chart i (γ t) := (T.continuous i).comp γc
    exact map_mem_closure (f := fun t => T.chart i (γ t)) whole z inside

/-- The simplices of a triangulation as cells. -/
def simplexCells : Cells (Finset V) X where
  dim s := s.card - 1
  core := openSimplex T
  faces s := {t | t.Nonempty ∧ t ⊂ s}

lemma simplex_data {s : Finset V} (h : Simplex T.labels s) : CellData (simplexCells T) s := by
  obtain ⟨hn,i,hs⟩ := h
  refine ⟨open_disc T hn hs,(s.finite_toSet.finite_subsets.preimage
      (Finset.coe_injective.injOn)).subset fun t ht => Finset.coe_subset.mpr ht.2.1,
    fun t ht => ⟨?_,fun u hu => ⟨hu.1,hu.2.trans ht.2⟩⟩,?_⟩
  · have a := Finset.card_lt_card ht.2
    have b := Finset.card_pos.mpr ht.1
    change t.card - 1 < s.card - 1
    omega
  · change closure (openSimplex T s) \ openSimplex T s = _
    rw [open_closure T hn hs]
    ext x
    simp only [mem_sdiff,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨off,no⟩
      let t := s.filter fun v => 0 < coordinate T x v
      have ht : x ∈ openSimplex T t := fun v => by
        simp only [t,Finset.mem_filter]
        exact ⟨fun p => ⟨by_contra fun a => p.ne' (off v a),p⟩,And.right⟩
      refine ⟨t,⟨?_,(Finset.filter_subset _ _).ssubset_of_ne fun e => no (e ▸ ht)⟩,ht⟩
      by_contra e
      have tot := open_total T hs off
      rw [Finset.sum_eq_zero fun v _ => open_zero T ht (v := v) (by
        rw [Finset.not_nonempty_iff_eq_empty.mp e]; exact Finset.notMem_empty v)] at tot
      exact zero_ne_one tot
    · rintro ⟨t,ht,hx⟩
      exact ⟨fun v hv => open_zero T hx fun a => hv (ht.2.1 a),fun k => ht.2.ne (open_same T hx k)⟩

lemma simplex_sub {s t : Finset V} (h : Simplex T.labels s) (hn : t.Nonempty) (ht : t ⊆ s) : Simplex T.labels t :=
  ⟨hn,h.2.imp fun _ a => ht.trans a⟩

/-- The open simplices of a finite triangulation form a cell complex. -/
theorem simplex_complex [Finite I] : CellComplex (simplexCells T) {s | Simplex T.labels s} := by
  have apart (s t : Finset V) (h : s ≠ t) : Disjoint ((simplexCells T).core s) ((simplexCells T).core t) :=
    disjoint_left.mpr fun x a b => h (open_same T a b)
  refine ⟨?_,fun s hs => ⟨simplex_data T hs,fun t ht => simplex_data T (simplex_sub T hs ht.1 ht.2.1),
    fun _ _ _ _ h => apart _ _ h⟩,fun s hs t ht => simplex_sub T hs ht.1 ht.2.1,fun _ _ _ _ h => apart _ _ h⟩
  refine (finite_iUnion fun i => (T.labels i).finite_toSet.finite_subsets.preimage
    (Finset.coe_injective.injOn)).subset fun s hs => ?_
  obtain ⟨_,i,hi⟩ := hs
  exact mem_iUnion.mpr ⟨i,Finset.coe_subset.mpr hi⟩

theorem simplex_fills [Finite I] : Realization (simplexCells T) {s | Simplex T.labels s} = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i,p,hp⟩ := covered T x
  have hx : x ∈ tile T i := ⟨p,hp⟩
  let t := (T.labels i).filter fun v => 0 < coordinate T x v
  have ht : x ∈ openSimplex T t := fun v => by
    simp only [t,Finset.mem_filter]
    exact ⟨fun p => ⟨by_contra fun a => p.ne' (coordinate_off T hx a),p⟩,And.right⟩
  refine mem_iUnion₂.mpr ⟨t,⟨?_,i,Finset.filter_subset _ _⟩,subset_closure ht⟩
  by_contra e
  have tot := coordinate_total T hx
  rw [Finset.sum_eq_zero fun v _ => open_zero T ht (v := v) (by
    rw [Finset.not_nonempty_iff_eq_empty.mp e]; exact Finset.notMem_empty v)] at tot
  exact zero_ne_one tot

lemma simplex_flat {s : Finset V} (h : Simplex T.labels s) : (simplexCells T).dim s ≤ 2 := by
  obtain ⟨_,i,hi⟩ := h
  have := Finset.card_le_card hi
  rw [T.three] at this
  change s.card - 1 ≤ 2
  omega

/-- Definition 5.9 for the open simplices is the vertex, edge and triangle count. -/
theorem simplex_euler [Fintype I] :
    CellEuler (simplexCells T) _ (simplex_complex T) = meshEuler T.labels := by
  have mem (s) : s ∈ (simplex_complex T).1.toFinset ↔ Simplex T.labels s := by simp
  unfold CellEuler definition_5_9
  rw [p103_l17 _ _ fun s hs => simplex_flat T ((mem s).mp hs)]
  have zero : level (simplexCells T).dim (simplex_complex T).1.toFinset 0 = (used T.labels).card := by
    refine (Finset.card_bij (fun v _ => ({v} : Finset V)) ?_ (fun _ _ _ _ h => Finset.singleton_injective h) ?_).symm
    · intro v hv
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_filter.mpr ⟨(mem _).mpr ⟨Finset.singleton_nonempty v,i,Finset.singleton_subset_iff.mpr hi⟩,rfl⟩
    · intro s hs
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hs
      obtain ⟨hn,i,hi⟩ := (mem s).mp a
      have b : s.card - 1 = 0 := b
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by have := Finset.card_pos.mpr hn; omega)
      exact ⟨v,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.singleton_subset_iff.mp hi⟩,rfl⟩
  have one : level (simplexCells T).dim (simplex_complex T).1.toFinset 1 = (sides T.labels).card := by
    refine congrArg Finset.card (Finset.ext fun s => ?_)
    rw [Finset.mem_filter,mem,in_sides]
    change _ ∧ s.card - 1 = 1 ↔ _
    exact ⟨fun h => ⟨by omega,h.1.2⟩,fun h => ⟨⟨Finset.card_pos.mp (by omega),h.2⟩,by omega⟩⟩
  have two : level (simplexCells T).dim (simplex_complex T).1.toFinset 2 = Fintype.card I := by
    refine (Finset.card_bij (fun i _ => T.labels i) ?_ (fun _ _ _ _ h => T.unique h) ?_).symm
    · intro i _
      refine Finset.mem_filter.mpr ⟨(mem _).mpr ⟨Finset.card_pos.mp (by rw [T.three]; norm_num),i,subset_rfl⟩,?_⟩
      change (T.labels i).card - 1 = 2
      rw [T.three]
    · intro s hs
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hs
      obtain ⟨hn,i,hi⟩ := (mem s).mp a
      have b : s.card - 1 = 2 := b
      exact ⟨i,Finset.mem_univ i,(Finset.eq_of_subset_of_card_le hi (by rw [T.three]; omega)).symm⟩
  rw [zero,one,two]
  rfl

end
end Kinsey.TopologyOfSurfaces.Chapter05
