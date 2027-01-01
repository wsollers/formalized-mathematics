import Kinsey.TopologyOfSurfaces.Chapter04.Pasting
import Kinsey.TopologyOfSurfaces.Chapter04.MeshSpace

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- The corner triangle `0, 1, i`. -/
def Tri : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

lemma tri_closed : IsClosed Tri :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))

lemma tri_convex : Convex ℝ Tri := by
  rintro x ⟨x0,x1,x2⟩ y ⟨y0,y1,y2⟩ a b ha hb ab
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul] <;> nlinarith

lemma tri_compact : IsCompact Tri := by
  refine Metric.isCompact_of_isClosed_isBounded tri_closed
    ((isBounded_closedBall (x := (0:ℂ)) (r := 2)).subset fun z hz => ?_)
  obtain ⟨a,b,c⟩ := hz
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg a,abs_of_nonneg b]
  linarith

lemma tri_inner {z : ℂ} : z ∈ interior Tri ↔ 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1 := by
  constructor
  · intro h
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior z h
    have near (w : ℂ) (hw : ‖w‖ < r) : z + w ∈ Tri :=
      interior_subset (hb (by rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]; exact hw))
    have a := near (-(r/2 : ℝ)) (by rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg] <;> linarith)
    have b := near (-((r/2 : ℝ) * Complex.I))
      (by rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg] <;> linarith)
    have c := near (r/2 : ℝ) (by rw [Complex.norm_real,Real.norm_of_nonneg] <;> linarith)
    have a := a.1
    have b := b.2.1
    have c := c.2.2
    simp at a b c
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c⟩
    refine mem_interior.mpr ⟨{z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1},
      fun w hw => ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩,?_,a,b,c⟩
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

/-- Once around the triangle in three unit times. -/
def lap (x : ℝ) : ℂ :=
  ⟨if x ≤ 1 then x else max (2-x) 0,if x ≤ 2 then max (x-1) 0 else 3-x⟩

lemma lap_cont : Continuous lap := by
  have h : Continuous fun x : ℝ => (if x ≤ 1 then x else max (2-x) 0 : ℝ) :=
    continuous_id.if_le (by fun_prop) continuous_id continuous_const fun x hx => by
      change x = _ at hx; subst hx; norm_num
  have k : Continuous fun x : ℝ => (if x ≤ 2 then max (x-1) 0 else 3-x : ℝ) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => by
      change x = _ at hx; subst hx; norm_num
  have e : lap = fun x => ((if x ≤ 1 then x else max (2-x) 0 : ℝ) : ℂ) +
      ((if x ≤ 2 then max (x-1) 0 else 3-x : ℝ) : ℂ) * Complex.I := by
    funext x
    exact (Complex.re_add_im (lap x)).symm
  rw [e]
  fun_prop

lemma lap_one {x : ℝ} (_ : 0 ≤ x) (b : x ≤ 1) : lap x = ⟨x,0⟩ := by
  rw [lap,if_pos b,if_pos (by linarith),max_eq_right (by linarith)]
lemma lap_two {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : lap (1+x) = ⟨1-x,x⟩ := by
  rw [lap,if_pos (show 1+x ≤ 2 by linarith),max_eq_left (by linarith)]
  split_ifs with h
  · obtain rfl : x = 0 := by linarith
    norm_num
  · rw [max_eq_left (by linarith)]
    exact Complex.ext (by ring) (by ring)
lemma lap_three {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : lap (2+x) = ⟨0,1-x⟩ := by
  rw [lap,if_neg (by linarith),max_eq_right (by linarith)]
  split_ifs with h
  · obtain rfl : x = 0 := by linarith
    norm_num
  · exact Complex.ext rfl (by ring)

lemma lap_pieces {x : ℝ} (a : 0 ≤ x) (b : x ≤ 3) :
    (x ≤ 1 ∧ lap x = ⟨x,0⟩) ∨ ((1 ≤ x ∧ x ≤ 2) ∧ lap x = ⟨2-x,x-1⟩) ∨ (2 ≤ x ∧ lap x = ⟨0,3-x⟩) := by
  rcases le_total x 1 with h | h
  · exact .inl ⟨h,lap_one a h⟩
  · rcases le_total x 2 with k | k
    · refine .inr (.inl ⟨⟨h,k⟩,?_⟩)
      have := lap_two (x := x-1) (by linarith) (by linarith)
      rw [add_sub_cancel] at this
      rw [this]
      exact Complex.ext (by ring) rfl
    · refine .inr (.inr ⟨k,?_⟩)
      have := lap_three (x := x-2) (by linarith) (by linarith)
      rw [add_sub_cancel] at this
      rw [this]
      exact Complex.ext rfl (by ring)

theorem triCell : ∃ u : C(D,ℂ), Injective u ∧ range u = Tri ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 3 → u (post 3 x) = lap x := by
  obtain ⟨γ,hγ⟩ := weave (N := 3) (by norm_num) lap lap_cont (by
    rw [lap_one le_rfl zero_le_one]
    have := lap_three zero_le_one le_rfl
    norm_num at this ⊢
    exact this.symm)
  have pos (z : Circle) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 3 ∧ Wrap (x/3) = z := by
    obtain ⟨x,a,b,h⟩ := rim_position (N := 3) (by norm_num) z
    exact ⟨x,a,by simpa using b,by simpa using rim_inj h⟩
  have val {x : ℝ} (a : 0 ≤ x) (b : x ≤ 3) : γ (Wrap (x/3)) = lap x := by
    simpa using hγ x a (by simpa using b)
  have γi : Injective γ := by
    intro z w h
    obtain ⟨x,x0,x3,rfl⟩ := pos z
    obtain ⟨y,y0,y3,rfl⟩ := pos w
    rw [val x0 x3,val y0 y3] at h
    have full : Wrap (0/3) = Wrap (3/3) := by
      rw [zero_div,div_self (by norm_num),p057_l18.1,p057_l18.2.2.2.1]
    have out : x = y ∨ (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) := by
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      rcases lap_pieces x0 x3 with ⟨p,e⟩ | ⟨p,e⟩ | ⟨p,e⟩ <;>
        rcases lap_pieces y0 y3 with ⟨q,f⟩ | ⟨q,f⟩ | ⟨q,f⟩ <;>
        rw [e,f] at hr hi <;> dsimp only at hr hi <;>
        first
        | (left; linarith [p.1,p.2,q.1,q.2])
        | (left; linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; constructor <;> linarith)
    rcases out with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact full
    · exact full.symm
  have γf : range γ = frontier Tri := by
    rw [tri_closed.frontier_eq]
    ext z
    constructor
    · rintro ⟨c,rfl⟩
      obtain ⟨x,x0,x3,rfl⟩ := pos c
      rw [val x0 x3]
      have out {z : ℂ} (h : z ∈ Tri) (k : ¬(0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1)) :
          z ∈ Tri \ interior Tri := ⟨h,fun c => k (tri_inner.mp c)⟩
      rcases lap_pieces x0 x3 with ⟨p,e⟩ | ⟨p,e⟩ | ⟨p,e⟩ <;> rw [e] <;>
        refine out ⟨?_,?_,?_⟩ (fun ⟨h1,h2,h3⟩ => ?_) <;> dsimp only at * <;> linarith
    · rintro ⟨⟨a,b,c⟩,h⟩
      have hit {x : ℝ} (x0 : 0 ≤ x) (x3 : x ≤ 3) (e : lap x = z) : z ∈ range γ :=
        ⟨_,(val x0 x3).trans e⟩
      by_cases h1 : 0 < z.re
      · by_cases h2 : 0 < z.im
        · have h3 : z.re + z.im = 1 := le_antisymm c (not_lt.mp fun h3 => h (tri_inner.mpr ⟨h1,h2,h3⟩))
          refine hit (x := 1+z.im) (by linarith) (by linarith) ((lap_two b (by linarith)).trans ?_)
          exact Complex.ext (by dsimp only; linarith) rfl
        · refine hit (x := z.re) a (by linarith) ((lap_one a (by linarith)).trans ?_)
          exact Complex.ext rfl (by dsimp only; linarith)
      · refine hit (x := 2+(1-z.im)) (by linarith) (by linarith)
          ((lap_three (by linarith) (by linarith)).trans ?_)
        exact Complex.ext (by dsimp only; linarith) (by dsimp only; ring)
  obtain ⟨u,ui,ur,us⟩ := cell tri_convex tri_compact (c := ⟨1/4,1/4⟩)
    (tri_inner.mpr (by norm_num)) γ γi γf
  refine ⟨u,ui,ur,fun x a b => ?_⟩
  have := (us (Wrap (x/3))).trans (val a b)
  simpa [post] using this

abbrev Corners (n : ℕ) := Fin n × Fin n × Fin n

variable {n : ℕ}

def corners (p : Corners n) : Finset (Fin n) := {p.1,p.2.1,p.2.2}

/-- An edge of a mesh is named by its two vertices in increasing order. -/
def name (a b : Fin n) : ℕ := a*n+b

def reading (p : Corners n) : Word :=
  [Mark.mk (name p.1 p.2.1) true,Mark.mk (name p.2.1 p.2.2) true,Mark.mk (name p.1 p.2.2) false]

def spread (c : ℕ) (t : I) (v : Fin n) : ℝ :=
  (1-(t:ℝ)) * (if v.val = c/n then 1 else 0) + t * (if v.val = c%n then 1 else 0)

lemma spread_name (a b : Fin n) (t : I) (v : Fin n) :
    spread (name a b) t v = (1-(t:ℝ)) * (if v = a then 1 else 0) + t * (if v = b then 1 else 0) := by
  have hn : 0 < n := a.pos
  have h1 : name a b / n = a := by
    rw [name,mul_comm,Nat.mul_add_div hn,Nat.div_eq_of_lt b.isLt,add_zero]
  have h2 : name a b % n = b := by
    rw [name,mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]
  rw [spread,h1,h2]
  simp only [Fin.ext_iff]

def fill : C(D,ℂ) := triCell.choose
lemma fill_inj : Injective fill := triCell.choose_spec.1
lemma fill_range : range fill = Tri := triCell.choose_spec.2.1
lemma fill_rim {x : ℝ} (a : 0 ≤ x) (b : x ≤ 3) : fill (post 3 x) = lap x :=
  triCell.choose_spec.2.2 x a b
lemma fill_mem (z : D) : fill z ∈ Tri := fill_range ▸ mem_range_self z

def sheet (p : Corners n) : C(D,Fin n → ℝ) :=
  ⟨fun z v => (1-(fill z).re-(fill z).im) * (if v = p.1 then 1 else 0) +
      (fill z).re * (if v = p.2.1 then 1 else 0) + (fill z).im * (if v = p.2.2 then 1 else 0),by
    have h := fill.continuous
    have h1 := Complex.continuous_re.comp h
    have h2 := Complex.continuous_im.comp h
    exact continuous_pi fun v => (((continuous_const.sub h1).sub h2).mul continuous_const).add
      (h1.mul continuous_const) |>.add (h2.mul continuous_const)⟩

lemma sheet_val (p : Corners n) (z : D) (v : Fin n) :
    sheet p z v = (1-(fill z).re-(fill z).im) * (if v = p.1 then 1 else 0) +
      (fill z).re * (if v = p.2.1 then 1 else 0) + (fill z).im * (if v = p.2.2 then 1 else 0) := rfl

def Rising (p : Corners n) : Prop := p.1 < p.2.1 ∧ p.2.1 < p.2.2
instance (p : Corners n) : Decidable (Rising p) := inferInstanceAs (Decidable (_ ∧ _))

lemma sheet_inj {p : Corners n} (h : Rising p) : Injective (sheet p) := by
  intro x y e
  have e1 := congrFun e p.2.1
  have e2 := congrFun e p.2.2
  rw [sheet_val,sheet_val,if_neg h.1.ne',if_pos rfl,if_neg h.2.ne] at e1
  rw [sheet_val,sheet_val,if_neg (h.1.trans h.2).ne',if_neg h.2.ne',if_pos rfl] at e2
  exact fill_inj (Complex.ext (by linarith) (by linarith))

/-- Barycentric coordinates carried by a given set of vertices. -/
def Carried (s : Finset (Fin n)) (w : Fin n → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∀ v, v ∉ s → w v = 0) ∧ ∑ v, w v = 1

lemma Carried.mono {s t : Finset (Fin n)} {w : Fin n → ℝ} (h : Carried s w) (k : ∀ v, w v ≠ 0 → v ∈ t) :
    Carried t w := ⟨h.1,fun v hv => by_contra fun c => hv (k v c),h.2.2⟩

lemma sheet_carried (p : Corners n) (z : D) : Carried (corners p) (sheet p z) := by
  obtain ⟨a,b,c⟩ := fill_mem z
  refine ⟨fun v => ?_,fun v hv => ?_,?_⟩
  · rw [sheet_val]
    have : 0 ≤ 1-(fill z).re-(fill z).im := by linarith
    positivity
  · simp only [corners,Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    rw [sheet_val,if_neg hv.1,if_neg hv.2.1,if_neg hv.2.2]
    ring
  · simp only [sheet_val,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    ring

lemma sheet_onto {p : Corners n} (h : Rising p) {w : Fin n → ℝ} (hw : Carried (corners p) w) :
    ∃ z, sheet p z = w := by
  have tot : w p.1 + (w p.2.1 + w p.2.2) = 1 := by
    rw [← hw.2.2,← Finset.sum_subset (Finset.subset_univ (corners p)) fun v _ hv => hw.2.1 v hv,
      corners,Finset.sum_insert,Finset.sum_pair h.2.ne]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨h.1.ne,(h.1.trans h.2).ne⟩
  obtain ⟨z,hz⟩ : (⟨w p.2.1,w p.2.2⟩ : ℂ) ∈ range fill := by
    rw [fill_range]
    exact ⟨hw.1 _,hw.1 _,by dsimp only; linarith [hw.1 p.1]⟩
  refine ⟨z,funext fun v => ?_⟩
  rw [sheet_val,hz]
  dsimp only
  by_cases h1 : v = p.1
  · subst h1
    rw [if_pos rfl,if_neg h.1.ne,if_neg (h.1.trans h.2).ne]
    linarith
  by_cases h2 : v = p.2.1
  · subst h2
    rw [if_pos rfl,if_neg h1,if_neg h.2.ne]
    ring
  by_cases h3 : v = p.2.2
  · subst h3
    rw [if_pos rfl,if_neg h1,if_neg h2]
    ring
  · rw [if_neg h1,if_neg h2,if_neg h3,hw.2.1 v (by simp [corners,h1,h2,h3])]
    ring

lemma side_three (i : ℕ) (t : I) : side 3 i t = post 3 (i+t) := rfl

lemma sheet_reads (p : Corners n) : Reads (reading p) (sheet p) spread := reads_of (by
  intro i c b hi t
  have t0 := t.2.1
  have t1 := t.2.2
  change sheet p (side 3 i t) = _
  rw [side_three]
  funext v
  rw [sheet_val]
  rcases i with _ | _ | _ | i
  · obtain ⟨rfl,rfl⟩ := Mark.mk.inj (Option.some.inj hi)
    rw [fill_rim (by push_cast; linarith) (by push_cast; linarith),Nat.cast_zero,zero_add,
      lap_one t0 t1,toward_true,spread_name]
    ring
  · obtain ⟨rfl,rfl⟩ := Mark.mk.inj (Option.some.inj hi)
    rw [fill_rim (by push_cast; linarith) (by push_cast; linarith),
      show ((0+1:ℕ):ℝ) = 1 by norm_num,lap_two t0 t1,toward_true,spread_name]
    ring
  · obtain ⟨rfl,rfl⟩ := Mark.mk.inj (Option.some.inj hi)
    rw [fill_rim (by push_cast; linarith) (by push_cast; linarith),
      show ((0+1+1:ℕ):ℝ) = 2 by norm_num,lap_three t0 t1,toward_false,spread_name,
      unitInterval.coe_symm_eq]
    ring
  · simp [reading] at hi)

lemma on_edge {p : Corners n} (h : Rising p) {a b : Fin n} (ab : a < b) (ha : a ∈ corners p)
    (hb : b ∈ corners p) {x : D} {t : I} (hx : sheet p x = spread (name a b) t) :
    Marks (reading p) x (name a b) t := by
  have key (i : ℕ) (d : Bool) (hi : (reading p)[i]? = some (Mark.mk (name a b) d)) :
      Marks (reading p) x (name a b) t := by
    refine ⟨i,d,hi,sheet_inj h (hx.trans ?_)⟩
    exact (sheet_reads p _ _ _ ⟨i,d,hi,rfl⟩).symm
  obtain ⟨h1,h2⟩ := h
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact key 0 true rfl
    | exact key 1 true rfl
    | exact key 2 false rfl
    | (exfalso; omega)

lemma carried_pair {a b : Fin n} (ab : a < b) {w : Fin n → ℝ} (h : Carried {a,b} w) :
    ∃ t, w = spread (name a b) t := by
  have tot : w a + w b = 1 := by
    rw [← h.2.2,← Finset.sum_subset (Finset.subset_univ {a,b}) fun v _ hv => h.2.1 v hv,
      Finset.sum_pair ab.ne]
  refine ⟨⟨w b,h.1 b,by linarith [h.1 a]⟩,funext fun v => ?_⟩
  rw [spread_name]
  dsimp only
  by_cases h1 : v = a
  · subst h1
    rw [if_pos rfl,if_neg ab.ne]
    linarith
  by_cases h2 : v = b
  · subst h2
    rw [if_pos rfl,if_neg h1]
    ring
  · rw [if_neg h1,if_neg h2,h.2.1 v (by simp [h1,h2])]
    ring

/-- Consecutive triangles of the list have an edge in common. -/
def linked {m : ℕ} (L : Mesh m n) : List (Fin m) → Bool
  | [] | [_] => true
  | a :: b :: l => decide ((L a ∩ L b).card = 2) && linked L (b :: l)

/-- The labelled triangles of a mesh, pasted along their edges. At each vertex the
triangles are required to form one chain, so no extra vertex identification is needed. -/
theorem mesh_word (W : List Word) (T : Fin W.length → Corners n) (L : Mesh W.length n)
    (fan : Fin n → List (Fin W.length))
    (up : ∀ i, Rising (T i)) (hW : ∀ i, W.get i = reading (T i)) (hL : ∀ i, L i = corners (T i))
    (thin : ∀ i j, i ≠ j → (L i ∩ L j).card ≤ 2)
    (fans : ∀ v, (∀ i, i ∈ fan v ↔ v ∈ L i) ∧ linked L (fan v) = true) :
    Nonempty (MeshSpace L ≃ₜ Pasted W) := by
  have rd (j) : Reads (W.get j) (sheet (T j)) spread := by rw [hW]; exact sheet_reads _
  let F : C(Pasted W,Fin n → ℝ) := paste W (fun j => sheet (T j)) spread rd
  have Ft (j z) : F (tile W j z) = sheet (T j) z := rfl
  have two {i j x y} (c : (L i ∩ L j).card = 2) (e : sheet (T i) x = sheet (T j) y) :
      tile W i x = tile W j y := by
    obtain ⟨a,b,ab,h⟩ : ∃ a b, a < b ∧ L i ∩ L j = {a,b} := by
      obtain ⟨a,b,ne,h⟩ := Finset.card_eq_two.mp c
      rcases lt_or_gt_of_ne ne with l | l
      · exact ⟨a,b,l,h⟩
      · exact ⟨b,a,l,h.trans (Finset.pair_comm _ _)⟩
    have ma : a ∈ L i ∩ L j := by rw [h]; simp
    have mb : b ∈ L i ∩ L j := by rw [h]; simp
    rw [Finset.mem_inter,hL,hL] at ma mb
    have ca := sheet_carried (T i) x
    have cb := sheet_carried (T j) y
    obtain ⟨t,ht⟩ := carried_pair ab (ca.mono (t := {a,b}) fun v hv => by
      rw [← h,Finset.mem_inter,hL,hL]
      refine ⟨by_contra fun k => hv (ca.2.1 v k),by_contra fun k => hv ?_⟩
      rw [e]
      exact cb.2.1 v k)
    refine Quot.sound ⟨name a b,t,?_,?_⟩
    · change Marks (W.get i) x _ _
      rw [hW]
      exact on_edge (up i) ab ma.1 mb.1 ht
    · change Marks (W.get j) y _ _
      rw [hW]
      exact on_edge (up j) ab ma.2 mb.2 (e.symm.trans ht)
  have same {i x y} (e : sheet (T i) x = sheet (T i) y) : tile W i x = tile W i y :=
    congrArg (tile W i) (sheet_inj (up i) e)
  have along (w : Fin n → ℝ) (l : List (Fin W.length)) (hl : linked L l = true)
      (hw : ∀ i ∈ l, Carried (L i) w) : ∀ i ∈ l, ∀ j ∈ l, ∀ x y,
      sheet (T i) x = w → sheet (T j) y = w → tile W i x = tile W j y := by
    induction l with
    | nil => intro i hi; cases hi
    | cons a l ih =>
      cases l with
      | nil =>
        intro i hi j hj x y hx hy
        obtain rfl := List.mem_singleton.mp hi
        obtain rfl := List.mem_singleton.mp hj
        exact same (hx.trans hy.symm)
      | cons b l =>
        rw [linked,Bool.and_eq_true,decide_eq_true_eq] at hl
        have ih := ih hl.2 fun i hi => hw i (List.mem_cons_of_mem _ hi)
        have step : ∀ j ∈ a :: b :: l, ∀ x y, sheet (T a) x = w → sheet (T j) y = w →
            tile W a x = tile W j y := by
          intro j hj x y hx hy
          rcases List.mem_cons.mp hj with rfl | hj
          · exact same (hx.trans hy.symm)
          · obtain ⟨z,hz⟩ := sheet_onto (up b) (hL b ▸ hw b (by simp))
            exact (two hl.1 (hx.trans hz.symm)).trans (ih b (by simp) j hj z y hz hy)
        intro i hi j hj x y hx hy
        rcases List.mem_cons.mp hi with rfl | ki
        · exact step j hj x y hx hy
        rcases List.mem_cons.mp hj with rfl | kj
        · exact (step i hi y x hy hx).symm
        · exact ih i ki j kj x y hx hy
  have inj : Injective F := by
    intro p q e
    obtain ⟨i,x,rfl⟩ := tile_cover W p
    obtain ⟨j,y,rfl⟩ := tile_cover W q
    rw [Ft,Ft] at e
    have ca := sheet_carried (T i) x
    have cb := sheet_carried (T j) y
    have both (v) (hv : sheet (T i) x v ≠ 0) : v ∈ L i ∩ L j := by
      rw [Finset.mem_inter,hL,hL]
      refine ⟨by_contra fun k => hv (ca.2.1 v k),by_contra fun k => hv ?_⟩
      rw [e]
      exact cb.2.1 v k
    obtain ⟨v,hv⟩ : ∃ v, sheet (T i) x v ≠ 0 := by
      by_contra! h
      have := ca.2.2
      rw [Finset.sum_eq_zero fun v _ => h v] at this
      exact zero_ne_one this
    by_cases ij : i = j
    · subst ij
      exact same e
    by_cases c : (L i ∩ L j).card = 2
    · exact two c e
    have c1 : (L i ∩ L j).card ≤ 1 := by
      have := thin i j ij
      omega
    have only (u) (hu : sheet (T i) x u ≠ 0) : u = v :=
      Finset.card_le_one.mp c1 _ (both u hu) _ (both v hv)
    have mv := Finset.mem_inter.mp (both v hv)
    refine along _ (fan v) (fans v).2 (fun k hk => ca.mono fun u hu => ?_) i
      (((fans v).1 i).mpr mv.1) j (((fans v).1 j).mpr mv.2) x y rfl e.symm
    rw [only u hu]
    exact ((fans v).1 k).mp hk
  have into (p) : (∀ v, 0 ≤ F p v) ∧ OnMesh L (F p) ∧ ∑ v, F p v = 1 := by
    obtain ⟨i,x,rfl⟩ := tile_cover W p
    have := sheet_carried (T i) x
    exact ⟨this.1,⟨i,hL i ▸ this.2.1⟩,this.2.2⟩
  let G : C(Pasted W,MeshSpace L) := ⟨fun p => ⟨F p,into p⟩,F.continuous.subtype_mk _⟩
  have bij : Bijective G := by
    refine ⟨fun p q e => inj (congrArg Subtype.val e),fun w => ?_⟩
    obtain ⟨i,hi⟩ := w.property.2.1
    obtain ⟨z,hz⟩ := sheet_onto (up i) (w := w.val) (hL i ▸ ⟨w.property.1,hi,w.property.2.2⟩)
    exact ⟨tile W i z,Subtype.ext hz⟩
  exact ⟨(G.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G bij)).symm⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
