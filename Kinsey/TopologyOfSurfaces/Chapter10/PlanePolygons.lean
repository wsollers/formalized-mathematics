import Kinsey.TopologyOfSurfaces.Chapter10.PlaneCuts
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
Broken lines without self-crossings. Two boundary points of a region which can be
seen from inside it are the ends of such a line running through the region.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology PlaneLogs
noncomputable section

/-- A simple broken line from `a` to `c`, possibly a single point. -/
inductive Poly : Set ℂ → ℂ → ℂ → Prop
  | point (a : ℂ) : Poly {a} a a
  | cons {S : Set ℂ} {a b c : ℂ} : a ≠ b → Poly S b c → segment ℝ a b ∩ S ⊆ {b} →
      Poly (segment ℝ a b ∪ S) a c

lemma Poly.left {S : Set ℂ} {a c : ℂ} (h : Poly S a c) : a ∈ S := by
  cases h with
  | point => rfl
  | cons => exact Or.inl (left_mem_segment ℝ _ _)

lemma segment_closed (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

lemma Poly.closed {S : Set ℂ} {a c : ℂ} (h : Poly S a c) : IsClosed S := by
  induction h with
  | point => exact isClosed_singleton
  | cons _ _ _ ih => exact (segment_closed _ _).union ih

lemma segment_arc {a b : ℂ} (h : a ≠ b) : Arc (segment ℝ a b) a b := by
  refine ⟨⟨fun t => AffineMap.lineMap a b (t:ℝ),by fun_prop⟩,fun s t e => ?_,by simp,by simp,?_⟩
  · exact Subtype.ext (AffineMap.lineMap_injective ℝ h e)
  · rw [segment_eq_image_lineMap,image_eq_range]
    rfl

lemma Poly.arc {S : Set ℂ} {a c : ℂ} (h : Poly S a c) : (a = c ∧ S = {c}) ∨ Arc S a c := by
  induction h with
  | point => exact Or.inl ⟨rfl,rfl⟩
  | @cons S a b c n p m ih =>
    right
    rcases ih with ⟨rfl,rfl⟩ | k
    · rw [union_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ _ _))]
      exact segment_arc n
    · exact (segment_arc n).append k m

/-- The part of a broken line from one of its points on. -/
lemma Poly.shorten {S : Set ℂ} {a c : ℂ} (h : Poly S a c) {d : ℂ} (hd : d ∈ S) :
    ∃ T ⊆ S, Poly T d c := by
  induction h with
  | point a =>
    rw [mem_singleton_iff.mp hd]
    exact ⟨_,Subset.rfl,.point a⟩
  | @cons S a b c n p m ih =>
    rcases hd with hd | hd
    · by_cases e : d = b
      · subst e
        exact ⟨S,subset_union_right,p⟩
      · have sub : segment ℝ d b ⊆ segment ℝ a b :=
          (convex_segment a b).segment_subset hd (right_mem_segment ℝ _ _)
        exact ⟨_,union_subset_union_left _ sub,
          .cons e p fun z hz => m ⟨sub hz.1,hz.2⟩⟩
    · obtain ⟨T,hT,k⟩ := ih hd
      exact ⟨T,hT.trans subset_union_right,k⟩

/-- A new first vertex; loops are cut off. -/
lemma Poly.extend {S : Set ℂ} {b c : ℂ} (h : Poly S b c) (a : ℂ) :
    ∃ T ⊆ segment ℝ a b ∪ S, Poly T a c := by
  let H := Icc (0:ℝ) 1 ∩ (fun t : ℝ => AffineMap.lineMap a b t) ⁻¹' S
  have cH : IsCompact H := isCompact_Icc.inter_right (h.closed.preimage (by fun_prop))
  have nH : H.Nonempty := ⟨1,⟨zero_le_one,le_rfl⟩,by simpa using h.left⟩
  obtain ⟨t,ht,least⟩ := cH.exists_isLeast nH
  obtain ⟨T,hT,k⟩ := h.shorten ht.2
  let d : ℂ := AffineMap.lineMap a b t
  change Poly T d c at k
  have dm : d ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨t,ht.1,rfl⟩
  by_cases e : a = d
  · exact ⟨T,hT.trans subset_union_right,e ▸ k⟩
  · have sub : segment ℝ a d ⊆ segment ℝ a b :=
      (convex_segment a b).segment_subset (left_mem_segment ℝ _ _) dm
    refine ⟨_,union_subset_union sub hT,.cons e k ?_⟩
    rintro z ⟨hz,zT⟩
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s,hs,rfl⟩ := hz
    have t0 : 0 < t := ht.1.1.lt_of_ne fun h => e (by simp [d,← h])
    have eq : AffineMap.lineMap a d s = AffineMap.lineMap a b (s*t) := by
      simp only [d,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
      simp only [real_smul]
      push_cast
      ring
    have le : t ≤ s*t := least ⟨⟨mul_nonneg hs.1 t0.le,
      mul_le_one₀ hs.2 t0.le ht.1.2⟩,by
        change AffineMap.lineMap a b (s*t) ∈ S
        exact eq ▸ hT zT⟩
    have : s = 1 := le_antisymm hs.2 (by
      by_contra n
      have := mul_lt_mul_of_pos_right (not_le.mp n) t0
      linarith)
    simp [this]

/-- Inside a connected open set a broken line can be started anywhere. -/
lemma Poly.restart {V S : Set ℂ} (oV : IsOpen V) (cV : IsPreconnected V) {x y q : ℂ}
    (h : Poly S y q) (hS : S ⊆ V ∪ {q}) (hy : y ∈ V) (hx : x ∈ V) :
    ∃ T ⊆ V ∪ {q}, Poly T x q := by
  let good (x : ℂ) := ∃ T ⊆ V ∪ {q}, Poly T x q
  have move {x : ℂ} (hx : x ∈ V) : ∃ r > 0, ball x r ⊆ V ∧ ∀ w ∈ ball x r, good x ↔ good w := by
    obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp oV x hx
    have go {u v : ℂ} (hu : u ∈ ball x r) (hv : v ∈ ball x r) (g : good u) : good v := by
      obtain ⟨T,hT,k⟩ := g
      obtain ⟨T',hT',k'⟩ := k.extend v
      exact ⟨T',hT'.trans (union_subset (((convex_ball x r).segment_subset hv hu).trans
        (hr.trans subset_union_left)) hT),k'⟩
    exact ⟨r,r0,hr,fun w hw => ⟨go (mem_ball_self r0) hw,go hw (mem_ball_self r0)⟩⟩
  by_contra n
  obtain ⟨z,-,⟨-,g⟩,-,g'⟩ := cV {x | x ∈ V ∧ good x} {x | x ∈ V ∧ ¬ good x}
    (Metric.isOpen_iff.mpr fun x ⟨hx,g⟩ => by
      obtain ⟨r,r0,hr,k⟩ := move hx
      exact ⟨r,r0,fun w hw => ⟨hr hw,(k w hw).mp g⟩⟩)
    (Metric.isOpen_iff.mpr fun x ⟨hx,g⟩ => by
      obtain ⟨r,r0,hr,k⟩ := move hx
      exact ⟨r,r0,fun w hw => ⟨hr hw,fun l => g ((k w hw).mpr l)⟩⟩)
    (fun x hx => (em (good x)).imp (And.intro hx) (And.intro hx))
    ⟨y,hy,hy,S,hS,h⟩ ⟨x,hx,hx,n⟩
  exact g' g

/-- `p` can be seen from a point of `V` within `V`. -/
def Access (V : Set ℂ) (p : ℂ) : Prop := ∃ x ∈ V, segment ℝ x p ⊆ V ∪ {p}

lemma Access.mono {V W : Set ℂ} {p : ℂ} (h : Access V p) (s : V ⊆ W) : Access W p := by
  obtain ⟨x,hx,k⟩ := h
  exact ⟨x,s hx,k.trans (union_subset_union_left _ s)⟩

/-- Two visible boundary points are joined by a broken line through the region. -/
theorem crosscut {V : Set ℂ} (oV : IsOpen V) (cV : IsPreconnected V) {p q : ℂ} (ne : p ≠ q)
    (_ : p ∉ V) (hq : q ∉ V) (ap : Access V p) (aq : Access V q) :
    ∃ S, Poly S p q ∧ Arc S p q ∧ S ⊆ V ∪ {p,q} := by
  obtain ⟨x,hx,sx⟩ := ap
  obtain ⟨y,hy,sy⟩ := aq
  have yq : y ≠ q := fun e => hq (e ▸ hy)
  have start : Poly (segment ℝ y q ∪ {q}) y q := .cons yq (.point q) inter_subset_right
  obtain ⟨T,hT,k⟩ := start.restart oV cV (union_subset sy subset_union_right) hy hx
  obtain ⟨S,hS,l⟩ := k.extend p
  refine ⟨S,l,l.arc.resolve_left fun h => ne h.1,hS.trans (union_subset ?_ ?_)⟩
  · rw [segment_symm]
    exact sx.trans (union_subset_union_right _ (by simp))
  · exact hT.trans (union_subset_union_right _ (by simp))

/-- Near `p`, the complement of `K` is a union of half-open spokes. -/
def Conical (K : Set ℂ) (p : ℂ) : Prop :=
  ∃ r > 0, ∀ y ∈ ball p r, y ∉ K → ∀ t ∈ Ioc (0:ℝ) 1, AffineMap.lineMap p y t ∉ K

lemma line_near {p y : ℂ} {r t : ℝ} (hy : y ∈ ball p r) (ht : t ∈ Ioc (0:ℝ) 1) :
    AffineMap.lineMap p y t ∈ ball p r := by
  rw [mem_ball,dist_lineMap_left,Real.norm_of_nonneg ht.1.le,dist_comm]
  exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg ht.2) hy

lemma conical_off {K : Set ℂ} (cK : IsClosed K) {p : ℂ} (hp : p ∉ K) : Conical K p := by
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp cK.isOpen_compl p hp
  exact ⟨r,r0,fun y hy _ t ht => hr (line_near hy ht)⟩

lemma Conical.union {K L : Set ℂ} {p : ℂ} (h : Conical K p) (k : Conical L p) :
    Conical (K ∪ L) p := by
  obtain ⟨r,r0,hr⟩ := h
  obtain ⟨s,s0,hs⟩ := k
  exact ⟨min r s,lt_min r0 s0,fun y hy n t ht => not_or.mpr
    ⟨hr y (ball_subset_ball (min_le_left _ _) hy) (fun k => n (Or.inl k)) t ht,
      hs y (ball_subset_ball (min_le_right _ _) hy) (fun k => n (Or.inr k)) t ht⟩⟩

lemma conical_empty (p : ℂ) : Conical ∅ p := conical_off isClosed_empty (notMem_empty p)

lemma conical_segment (a b p : ℂ) : Conical (segment ℝ a b) p := by
  by_cases hp : p ∈ segment ℝ a b
  swap
  · exact conical_off (segment_closed a b) hp
  by_cases ab : a = b
  · subst b
    rw [segment_same] at hp ⊢
    refine ⟨1,one_pos,fun y _ n t ht k => n ?_⟩
    rw [mem_singleton_iff.mp hp] at k
    have : (t:ℂ)*(y-a) = 0 := by
      have k := mem_singleton_iff.mp k
      simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,real_smul] at k
      linear_combination k
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (ofReal_eq_zero.mp h) ht.1.ne'
    · exact sub_eq_zero.mp h
  have len : 0 < ‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ab))
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s,⟨s0,s1⟩,rfl⟩ := hp
  let r1 := if s < 1 then (1-s)*‖b-a‖ else 1
  let r2 := if 0 < s then s*‖b-a‖ else 1
  have p1 : 0 < r1 := by
    unfold r1; split_ifs with h
    · exact mul_pos (by linarith) len
    · exact one_pos
  have p2 : 0 < r2 := by
    unfold r2; split_ifs with h
    · exact mul_pos h len
    · exact one_pos
  refine ⟨min r1 r2,lt_min p1 p2,fun y hy n t ht k => n ?_⟩
  rw [segment_eq_image_lineMap] at k ⊢
  obtain ⟨u,⟨u0,u1⟩,hu⟩ := k
  have t0 := ht.1
  have tc : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr t0.ne'
  have yv : y = AffineMap.lineMap a b (s+(u-s)/t) := by
    simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,real_smul] at hu ⊢
    push_cast
    apply mul_left_cancel₀ tc
    field_simp
    linear_combination -hu
  have dy : |(u-s)/t| * ‖b-a‖ < min r1 r2 := by
    have : y - AffineMap.lineMap a b s = (((u-s)/t : ℝ):ℂ)*(b-a) := by
      rw [yv]
      simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,real_smul]
      push_cast
      ring
    rw [mem_ball,dist_eq_norm,this,norm_mul,norm_real,Real.norm_eq_abs] at hy
    exact hy
  refine ⟨s+(u-s)/t,⟨?_,?_⟩,yv.symm⟩
  · by_cases h : 0 < s
    · have := dy.trans_le (min_le_right _ _)
      simp only [r2,if_pos h] at this
      have := lt_of_mul_lt_mul_right this len.le
      linarith [neg_abs_le ((u-s)/t)]
    · have : s = 0 := le_antisymm (not_lt.mp h) s0
      rw [this,zero_add,sub_zero]
      positivity
  · by_cases h : s < 1
    · have := dy.trans_le (min_le_left _ _)
      simp only [r1,if_pos h] at this
      have := lt_of_mul_lt_mul_right this len.le
      linarith [le_abs_self ((u-s)/t)]
    · have : s = 1 := le_antisymm s1 (not_lt.mp h)
      have : (u-s)/t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) t0.le
      linarith

lemma Poly.conical {S : Set ℂ} {a c : ℂ} (h : Poly S a c) (p : ℂ) : Conical S p := by
  induction h with
  | point a => exact segment_same ℝ a ▸ conical_segment a a p
  | cons _ _ _ ih => exact (conical_segment _ _ p).union ih

lemma segment_poly {a b : ℂ} (h : a ≠ b) : Poly (segment ℝ a b) a b := by
  have := Poly.cons h (.point b) inter_subset_right
  rwa [union_eq_left.mpr (singleton_subset_iff.mpr (right_mem_segment ℝ _ _))] at this

/-- A boundary point with nearby spokes free of the loop is visible from inside. -/
lemma access_spokes {C : Set ℂ} (h : Loop C) {p : ℂ} (hp : p ∈ C) {r : ℝ} (r0 : 0 < r)
    (hr : ∀ y ∈ ball p r, y ∈ inside C → ∀ t ∈ Ioc (0:ℝ) 1, AffineMap.lineMap p y t ∉ C) :
    Access (inside C) p := by
  have c : p ∈ closure (inside C) := by rw [inside_closure h]; exact Or.inr hp
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp c r r0
  have yb : y ∈ ball p r := by rwa [mem_ball,dist_comm]
  have sub : (fun t : ℝ => AffineMap.lineMap p y t) '' Ioc (0:ℝ) 1 ⊆ inside C := by
    refine stay_inside h (isPreconnected_Ioc.image _ (by fun_prop : Continuous fun t : ℝ =>
      AffineMap.lineMap p y t).continuousOn) ?_
      ⟨1,⟨one_pos,le_rfl⟩,by simp⟩ hy
    rintro _ ⟨t,ht,rfl⟩
    exact hr y yb hy t ht
  refine ⟨y,hy,?_⟩
  rw [segment_symm,segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with rfl | t0
  · right; simp
  · exact Or.inl (sub ⟨t,⟨t0,ht.2⟩,rfl⟩)

/-- Any closed set hit by a visible segment only at its end misses a last part of it. -/
lemma Access.avoid {V K : Set ℂ} (cK : IsClosed K) {p : ℂ} (h : Access V p) (hp : p ∉ K) :
    Access (V \ K) p := by
  obtain ⟨x,hx,sub⟩ := h
  obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp cK.isOpen_compl p hp
  by_cases xp : x = p
  · subst x
    exact ⟨p,⟨hx,hp⟩,by simp⟩
  obtain ⟨t,t0,t1,ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ AffineMap.lineMap p x t ∈ ball p r := by
    have l : 0 < dist p x := dist_pos.mpr (Ne.symm xp)
    refine ⟨min 1 (r/(2*dist p x)),lt_min one_pos (by positivity),min_le_left _ _,?_⟩
    rw [mem_ball,dist_lineMap_left,Real.norm_of_nonneg (by positivity)]
    calc _ ≤ r/(2*dist p x)*dist p x := mul_le_mul_of_nonneg_right (min_le_right _ _) l.le
      _ = r/2 := by field_simp
      _ < r := by linarith
  let y : ℂ := AffineMap.lineMap p x t
  have yn : y ≠ p := fun e => by
    have : AffineMap.lineMap p x t = (AffineMap.lineMap p x (0:ℝ) : ℂ) := by simpa [y] using e
    exact t0.ne' (AffineMap.lineMap_injective ℝ (Ne.symm xp) this)
  have ys : y ∈ segment ℝ x p := by
    rw [segment_symm,segment_eq_image_lineMap]
    exact ⟨t,⟨t0.le,t1⟩,rfl⟩
  have part : segment ℝ y p ⊆ (V \ K) ∪ {p} := fun z hz => by
    rcases sub ((convex_segment x p).segment_subset ys (right_mem_segment ℝ _ _) hz) with v | e
    · exact Or.inl ⟨v,hr ((convex_ball p r).segment_subset ht (mem_ball_self r0) hz)⟩
    · exact Or.inr e
  exact ⟨y,(part (left_mem_segment ℝ _ _)).resolve_right yn,part⟩

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
