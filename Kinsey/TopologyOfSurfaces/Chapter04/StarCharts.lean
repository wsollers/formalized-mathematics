import Kinsey.TopologyOfSurfaces.Chapter04.Stars
import Kinsey.TopologyOfSurfaces.Chapter04.Collars

/-! Disc neighborhoods of edge points and of vertices in a triangulated surface.
The family of triangles may be infinite. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Topology
noncomputable section

private abbrev D := Chapter01.Disc

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X)

lemma covered (x : X) : ∃ i p, T.chart i p = x := iUnion_eq_univ_iff.mp T.cover x

/-- The barycentric coordinate of a point at a vertex, zero away from its triangle. -/
def coordinate (x : X) (v : V) : ℝ := weight (covered T x).choose_spec.choose v

lemma coordinate_chart (i : I) (p : Face (T.labels i)) : coordinate T (T.chart i p) = weight p :=
  (T.fibers _ _ _ _).mp (covered T (T.chart i p)).choose_spec.choose_spec

lemma weight_cont {s : Finset V} (v : V) : Continuous fun p : Face s => weight p v := by
  by_cases h : v ∈ s
  · simp only [weight,dif_pos h]
    exact (continuous_apply _).comp continuous_subtype_val
  · simp only [weight,dif_neg h]
    exact continuous_const

lemma coordinate_cont (v : V) : Continuous fun x => coordinate T x v := by
  refine continuous_iff_isClosed.mpr fun U hU => T.finalTopology _ fun i => ?_
  have : T.chart i ⁻¹' ((fun x => coordinate T x v) ⁻¹' U) = (fun p => weight p v) ⁻¹' U := by
    ext p
    change coordinate T (T.chart i p) v ∈ U ↔ _
    rw [coordinate_chart]; rfl
  rw [this]
  exact hU.preimage (weight_cont v)

lemma coordinate_inj {x y : X} (h : coordinate T x = coordinate T y) : x = y := by
  obtain ⟨i,p,rfl⟩ := covered T x
  obtain ⟨j,q,rfl⟩ := covered T y
  rw [coordinate_chart,coordinate_chart] at h
  exact (T.fibers _ _ _ _).mpr h

lemma coordinate_off {x : X} {i : I} (h : x ∈ tile T i) {v : V} (hv : v ∉ T.labels i) :
    coordinate T x v = 0 := by
  obtain ⟨p,rfl⟩ := h
  rw [coordinate_chart]
  exact dif_neg hv

lemma coordinate_nonneg (x : X) (v : V) : 0 ≤ coordinate T x v := by
  obtain ⟨i,p,rfl⟩ := covered T x
  rw [coordinate_chart]
  unfold weight
  split
  · exact p.property.1 _
  · rfl

lemma coordinate_total {x : X} {i : I} (h : x ∈ tile T i) : ∑ v ∈ T.labels i, coordinate T x v = 1 := by
  obtain ⟨p,rfl⟩ := h
  rw [coordinate_chart,← Finset.sum_coe_sort]
  exact (Finset.sum_congr rfl fun v _ => by simp [weight,v.property]).trans p.property.2

/-- Any admissible coordinates on a triangle are attained there. -/
lemma coordinate_onto (i : I) (f : V → ℝ) (pos : ∀ v, 0 ≤ f v) (off : ∀ v, v ∉ T.labels i → f v = 0)
    (total : ∑ v ∈ T.labels i, f v = 1) : ∃ x ∈ tile T i, coordinate T x = f := by
  let p : Face (T.labels i) := ⟨fun v => f v.val,fun v => pos _,by
    rw [← total]; exact Finset.sum_coe_sort _ f⟩
  refine ⟨T.chart i p,⟨p,rfl⟩,?_⟩
  rw [coordinate_chart]
  funext v
  by_cases h : v ∈ T.labels i
  · simp [weight,h,p]
  · simp [weight,h,off v h]

lemma tile_compact (i : I) : IsCompact (tile T i) := isCompact_range (T.continuous i)

lemma in_tile {x : X} {v : V} (h : 0 < coordinate T x v) : ∃ i, v ∈ T.labels i ∧ x ∈ tile T i := by
  obtain ⟨i,p,rfl⟩ := covered T x
  refine ⟨i,?_,p,rfl⟩
  by_contra hn
  exact h.ne' (coordinate_off T ⟨p,rfl⟩ hn)

/-- A point whose coordinates vanish off a triangle lies in that triangle. -/
lemma tile_of_support {x : X} {i : I} (off : ∀ v, v ∉ T.labels i → coordinate T x v = 0) : x ∈ tile T i := by
  obtain ⟨k,p,hp⟩ := covered T x
  have hk : x ∈ tile T k := ⟨p,hp⟩
  obtain ⟨y,hy,e⟩ := coordinate_onto T i (coordinate T x) (coordinate_nonneg T x) off (by
    rw [← coordinate_total T hk,
      Finset.sum_subset (Finset.subset_union_left (s₂ := T.labels k)) fun v _ h => off v h]
    exact (Finset.sum_subset Finset.subset_union_right fun v _ h => coordinate_off T hk h).symm)
  exact coordinate_inj T e ▸ hy

/-- Two of the three coordinates determine a point of a triangle. -/
lemma tile_ext {x y : X} {i : I} {a b c : V} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (hi : T.labels i = {a,b,c}) (hx : x ∈ tile T i) (hy : y ∈ tile T i)
    (ea : coordinate T x a = coordinate T y a) (eb : coordinate T x b = coordinate T y b) : x = y := by
  have s := coordinate_total T hx
  have t := coordinate_total T hy
  rw [hi,Finset.sum_insert (by simp [ab,ca.symm]),Finset.sum_insert (by simp [cb.symm]),
    Finset.sum_singleton] at s t
  apply coordinate_inj T
  funext v
  by_cases hv : v ∈ T.labels i
  · rw [hi] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ea
    · exact eb
    · linarith
  · rw [coordinate_off T hx hv,coordinate_off T hy hv]

/-! ### Edge points -/

/-- The open square with corners `1`, `-1`, `i` and `-i`. -/
def rhombus : Set ℂ := {z | |z.re|+|z.im| < 1}

lemma rhombus_open : IsOpen rhombus :=
  isOpen_lt (by fun_prop) continuous_const

/-- The two triangles along a side fill a square around the open side. The side goes to the real axis,
one triangle to the upper half and the other to the lower half. -/
theorem edge_square (h : TriangulatedSurface T) {a b : V} (ab : a ≠ b) {i : I}
    (ha : a ∈ T.labels i) (hb : b ∈ T.labels i) :
    ∃ j, j ≠ i ∧ a ∈ T.labels j ∧ b ∈ T.labels j ∧
      IsOpen {x | 0 < coordinate T x a ∧ 0 < coordinate T x b} ∧
      (∃ e : {x | 0 < coordinate T x a ∧ 0 < coordinate T x b} ≃ₜ rhombus,
        (∀ x, 0 ≤ (e x).val.im ↔ x.val ∈ tile T i) ∧ (∀ x, (e x).val.im ≤ 0 ↔ x.val ∈ tile T j)) := by
  have opened : IsOpen {x | 0 < coordinate T x a ∧ 0 < coordinate T x b} :=
    (isOpen_lt continuous_const (coordinate_cont T a)).inter
      (isOpen_lt continuous_const (coordinate_cont T b))
  have pair : ({a,b} : Finset V).card = 2 := Finset.card_pair ab
  have sub {k} (ka : a ∈ T.labels k) (kb : b ∈ T.labels k) : k ∈ edgeStar T.labels {a,b} := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ka
    · exact (Finset.mem_singleton.mp hv) ▸ kb
  obtain ⟨j,ji,star⟩ : ∃ j, j ≠ i ∧ edgeStar T.labels {a,b} = {i,j} := by
    obtain ⟨p,q,pq,e⟩ := h.2.2.1 _ pair ⟨i,sub ha hb⟩
    have hi : i ∈ ({p,q} : Set I) := e ▸ sub ha hb
    rcases hi with rfl | hi
    · exact ⟨q,pq.symm,e⟩
    · obtain rfl := mem_singleton_iff.mp hi
      exact ⟨p,pq,e.trans (pair_comm _ _)⟩
  have hj : j ∈ edgeStar T.labels {a,b} := star ▸ Or.inr rfl
  have ja : a ∈ T.labels j := hj (by simp)
  have jb : b ∈ T.labels j := hj (by simp)
  have third {k} (ka : a ∈ T.labels k) (kb : b ∈ T.labels k) :
      ∃ c, c ≠ a ∧ c ≠ b ∧ T.labels k = {a,b,c} := by
    obtain ⟨c,hc,e⟩ := Finset.exists_eq_insert_iff.mpr ⟨(sub ka kb : {a,b} ⊆ T.labels k),by
      rw [pair,T.three]⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
    refine ⟨c,hc.1,hc.2,e.symm.trans ?_⟩
    ext v; simp; tauto
  obtain ⟨c,ca,cb,hi⟩ := third ha hb
  obtain ⟨d,da,db,hj⟩ := third ja jb
  have cd : c ≠ d := fun e => ji (T.unique (by rw [hi,hj,e]))
  have sum {k} {x} {r : V} (ra : r ≠ a) (rb : r ≠ b) (hk : T.labels k = {a,b,r}) (hx : x ∈ tile T k) :
      coordinate T x a + coordinate T x b + coordinate T x r = 1 := by
    have := coordinate_total T hx
    rw [hk,Finset.sum_insert (by simp [ab,ra.symm]),Finset.sum_insert (by simp [rb.symm]),
      Finset.sum_singleton] at this
    linarith
  have offi {x} (hx : x ∈ tile T i) : coordinate T x d = 0 :=
    coordinate_off T hx (by rw [hi]; simp [da,db,cd.symm])
  have offj {x} (hx : x ∈ tile T j) : coordinate T x c = 0 :=
    coordinate_off T hx (by rw [hj]; simp [ca,cb,cd])
  have where_ {x} (xa : 0 < coordinate T x a) (xb : 0 < coordinate T x b) : x ∈ tile T i ∪ tile T j := by
    obtain ⟨k,ka,hx⟩ := in_tile T xa
    have kb : b ∈ T.labels k := by
      by_contra hn
      exact xb.ne' (coordinate_off T hx hn)
    have : k ∈ ({i,j} : Set I) := star ▸ sub ka kb
    rcases this with rfl | hk
    · exact Or.inl hx
    · exact Or.inr (mem_singleton_iff.mp hk ▸ hx)
  let f : X → ℂ := fun x => ⟨coordinate T x a-coordinate T x b,coordinate T x c-coordinate T x d⟩
  have fc : Continuous f := by
    have : f = fun x => ((coordinate T x a-coordinate T x b : ℝ) : ℂ)+
        ((coordinate T x c-coordinate T x d : ℝ) : ℂ)*Complex.I := by
      funext x; apply Complex.ext <;> simp [f]
    rw [this]
    have h1 := coordinate_cont T a
    have h2 := coordinate_cont T b
    have h3 := coordinate_cont T c
    have h4 := coordinate_cont T d
    exact (Complex.continuous_ofReal.comp (h1.sub h2)).add
      ((Complex.continuous_ofReal.comp (h3.sub h4)).mul continuous_const)
  have apart {x y} (hx : x ∈ tile T i) (hy : y ∈ tile T j) (e : f x = f y) : x = y := by
    have re : coordinate T x a-coordinate T x b = coordinate T y a-coordinate T y b := congrArg Complex.re e
    have im : coordinate T x c-coordinate T x d = coordinate T y c-coordinate T y d := congrArg Complex.im e
    have s := sum ca cb hi hx
    have t := sum da db hj hy
    have o := offi hx
    have o' := offj hy
    have p := coordinate_nonneg T x c
    have q := coordinate_nonneg T y d
    apply coordinate_inj T
    funext v
    by_cases hv : v = a ∨ v = b ∨ v = c ∨ v = d
    · rcases hv with rfl | rfl | rfl | rfl <;> linarith
    · simp only [not_or] at hv
      rw [coordinate_off T hx (by rw [hi]; simp [hv]),coordinate_off T hy (by rw [hj]; simp [hv])]
  have inj : InjOn f (tile T i ∪ tile T j) := by
    rintro x (hx | hx) y (hy | hy) e
    · have re : coordinate T x a-coordinate T x b = coordinate T y a-coordinate T y b := congrArg Complex.re e
      have im : coordinate T x c-coordinate T x d = coordinate T y c-coordinate T y d := congrArg Complex.im e
      have := offi hx; have := offi hy
      have := sum ca cb hi hx; have := sum ca cb hi hy
      exact tile_ext T ab ca cb hi hx hy (by linarith) (by linarith)
    · exact apart hx hy e
    · exact (apart hy hx e.symm).symm
    · have re : coordinate T x a-coordinate T x b = coordinate T y a-coordinate T y b := congrArg Complex.re e
      have im : coordinate T x c-coordinate T x d = coordinate T y c-coordinate T y d := congrArg Complex.im e
      have := offj hx; have := offj hy
      have := sum da db hj hx; have := sum da db hj hy
      exact tile_ext T ab da db hj hx hy (by linarith) (by linarith)
  let U : Set X := {x | 0 < coordinate T x a ∧ 0 < coordinate T x b}
  have inside : U ⊆ tile T i ∪ tile T j := fun x hx => where_ hx.1 hx.2
  haveI : CompactSpace ↥(tile T i ∪ tile T j) :=
    isCompact_iff_compactSpace.mp ((tile_compact T i).union (tile_compact T j))
  have emb : IsEmbedding (fun x : ↥(tile T i ∪ tile T j) => f x.val) :=
    ((fc.comp continuous_subtype_val).isClosedEmbedding
      (fun x y e => Subtype.ext (inj x.property y.property e))).isEmbedding
  have embU : IsEmbedding (fun x : U => f x.val) := emb.comp (IsEmbedding.inclusion inside)
  have full : range (fun x : U => f x.val) = rhombus := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,xa,xb⟩,rfl⟩
      change |coordinate T x a-coordinate T x b|+|coordinate T x c-coordinate T x d| < 1
      have n1 := coordinate_nonneg T x c
      have n2 := coordinate_nonneg T x d
      rcases where_ xa xb with hx | hx
      · have := offi hx
        have := sum ca cb hi hx
        rw [‹coordinate T x d = 0›,sub_zero,abs_of_nonneg n1]
        have : |coordinate T x a-coordinate T x b| < coordinate T x a+coordinate T x b :=
          abs_lt.mpr ⟨by linarith,by linarith⟩
        linarith
      · have := offj hx
        have := sum da db hj hx
        rw [‹coordinate T x c = 0›,zero_sub,abs_neg,abs_of_nonneg n2]
        have : |coordinate T x a-coordinate T x b| < coordinate T x a+coordinate T x b :=
          abs_lt.mpr ⟨by linarith,by linarith⟩
        linarith
    · rintro ⟨s,t⟩ hz
      change |s|+|t| < 1 at hz
      have build {k} {r : V} (ra : r ≠ a) (rb : r ≠ b) (hk : T.labels k = {a,b,r}) :
          ∃ x ∈ tile T k, coordinate T x a = (1-|t|+s)/2 ∧ coordinate T x b = (1-|t|-s)/2 ∧
            coordinate T x r = |t| := by
        have := abs_lt.mp (show |s| < 1-|t| by linarith)
        have := abs_nonneg t
        obtain ⟨x,hx,e⟩ := coordinate_onto T k
          (fun v => if v = a then (1-|t|+s)/2 else if v = b then (1-|t|-s)/2 else if v = r then |t| else 0)
          (fun v => by split_ifs <;> linarith)
          (fun v hv => by
            rw [hk] at hv
            simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
            simp [hv])
          (by
            rw [hk,Finset.sum_insert (by simp [ab,ra.symm]),Finset.sum_insert (by simp [rb.symm]),
              Finset.sum_singleton]
            simp [ab.symm,ra,rb]; ring)
        refine ⟨x,hx,?_,?_,?_⟩ <;> rw [e] <;> simp [ab.symm,ra,rb]
      have := abs_lt.mp (show |s| < 1-|t| by linarith)
      rcases le_total 0 t with pos | neg
      · obtain ⟨x,hx,ea,eb,ec⟩ := build ca cb hi
        refine ⟨⟨x,?_,?_⟩,Complex.ext ?_ ?_⟩
        · rw [ea]; linarith
        · rw [eb]; linarith
        · change coordinate T x a-coordinate T x b = s; rw [ea,eb]; ring
        · change coordinate T x c-coordinate T x d = t; rw [ec,offi hx,abs_of_nonneg pos]; ring
      · obtain ⟨x,hx,ea,eb,ec⟩ := build da db hj
        refine ⟨⟨x,?_,?_⟩,Complex.ext ?_ ?_⟩
        · rw [ea]; linarith
        · rw [eb]; linarith
        · change coordinate T x a-coordinate T x b = s; rw [ea,eb]; ring
        · change coordinate T x c-coordinate T x d = t; rw [ec,offj hx,abs_of_nonpos neg]; ring
  let e : U ≃ₜ rhombus := embU.toHomeomorph.trans (Homeomorph.setCongr full)
  have im (x : U) : (e x).val.im = coordinate T x.val c-coordinate T x.val d := rfl
  refine ⟨j,ji,ja,jb,opened,⟨e,fun x => ?_,fun x => ?_⟩⟩
  · rw [im]
    have n1 := coordinate_nonneg T x.val c
    have n2 := coordinate_nonneg T x.val d
    refine ⟨fun le => ?_,fun hx => by rw [offi hx]; linarith⟩
    rcases where_ x.property.1 x.property.2 with hx | hx
    · exact hx
    have o := offj hx
    have z : coordinate T x.val d = 0 := by linarith
    refine tile_of_support T fun v hv => ?_
    by_cases vd : v = d
    · exact vd ▸ z
    · rw [hi] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      exact coordinate_off T hx (by rw [hj]; simp [hv,vd])
  · rw [im]
    have n1 := coordinate_nonneg T x.val c
    have n2 := coordinate_nonneg T x.val d
    refine ⟨fun le => ?_,fun hx => by rw [offj hx]; linarith⟩
    rcases where_ x.property.1 x.property.2 with hx | hx
    swap
    · exact hx
    have o := offi hx
    have z : coordinate T x.val c = 0 := by linarith
    refine tile_of_support T fun v hv => ?_
    by_cases vd : v = c
    · exact vd ▸ z
    · rw [hj] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      exact coordinate_off T hx (by rw [hi]; simp [hv,vd])

/-- Figure 4.40. The two triangles along a side fill a square around the open side, one in the upper
half and the other in the lower half. So every interior point of the side has a disc neighborhood. -/
theorem figure_4_40 (h : TriangulatedSurface T) {a b : V} (ab : a ≠ b) {i : I}
    (ha : a ∈ T.labels i) (hb : b ∈ T.labels i) :
    (∃ j, j ≠ i ∧ a ∈ T.labels j ∧ b ∈ T.labels j ∧
      ∃ e : {x | 0 < coordinate T x a ∧ 0 < coordinate T x b} ≃ₜ rhombus,
        (∀ x, 0 ≤ (e x).val.im ↔ x.val ∈ tile T i) ∧ (∀ x, (e x).val.im ≤ 0 ↔ x.val ∈ tile T j)) ∧
      ∀ x, 0 < coordinate T x a → 0 < coordinate T x b → RoundAt 2 x := by
  obtain ⟨j,ji,ja,jb,opened,e,up,down⟩ := edge_square T h ab ha hb
  refine ⟨⟨j,ji,ja,jb,e,up,down⟩,fun x xa xb => ?_⟩
  have back : IsOpenEmbedding (fun z : rhombus => (e.symm z).val) :=
    opened.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have := round_push back (round_plane rhombus_open (e ⟨x,xa,xb⟩))
  simpa using this
abbrev EdgePointNeighborhood := @figure_4_40

end
end Kinsey.TopologyOfSurfaces.Chapter04
