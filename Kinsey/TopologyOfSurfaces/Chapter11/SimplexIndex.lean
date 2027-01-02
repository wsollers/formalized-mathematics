import Kinsey.TopologyOfSurfaces.Chapter11.SimplexSigns
import Kinsey.TopologyOfSurfaces.Chapter11.FlowFields
import Kinsey.TopologyOfSurfaces.Chapter04.VertexDiscs
import Kinsey.TopologyOfSurfaces.Chapter05.SimplexCells

/-! The field of the barycentric motion on a triangulated smooth surface has
index one at vertices, minus one at edge centers and one at triangle centers. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Flowing
open Chapter04 Chapter05 Chapter10 Octahedra Counting Metric Set
open scoped Topology
noncomputable section

variable {N : ℕ} {M : Set (Chapter02.Point N)} [CompactSpace M] {I V : Type*} [Fintype V] [DecidableEq V]
    (T : Triangulation I V M) (h : SmoothSubmanifold 2 M) {s : ℝ} (hs : 0 < s)
    (fin : {p | toward (flow T hs.le) p = 0}.Finite)

include fin in
/-- The index at a fixed point, read from coordinates on a disc around it. -/
lemma drawn_index {f : Space 0 → V → ℝ} {g : Space 0 → Space 0} (cf : ∀ v, Continuous fun y => f y v)
    (real : ∀ y, ‖y‖ ≤ 1 → ∃ x, coordinate T x = f y)
    (inj : ∀ y z, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → f y = f z → y = z) (cg : Continuous g) (g0 : g 0 = 0)
    (comm : ∀ y, ‖y‖ ≤ 1 → ‖g y‖ ≤ 1 → shift s (f y) = f (g y)) {c : ℝ} (hc : 0 < c) {k : ℤ}
    (ne : ∀ y, 0 < ‖y‖ → ‖y‖ < c → g y ≠ y)
    (hk : ∀ r : ℝ, 0 < r → r < c → spin (fun x : Rim 0 => g (r•x.val) - r•x.val) = k)
    {p : M} (hp : coordinate T p = f 0) : site h (toward (flow T hs.le)) p = k := by
  choose K hK using fun y : Space 0 => real (clip y).val (Chapter10.bound _)
  have at' (y : Space 0) (hy : ‖y‖ ≤ 1) : coordinate T (K y) = f y := by rw [hK,clip_small hy]
  have cK : Continuous K := map_cont T fun v => by
    simp_rw [hK]
    exact (cf v).comp (continuous_subtype_val.comp clip_cont)
  have z0 : ‖(0 : Space 0)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have e : K 0 = p := coordinate_inj T ((at' 0 z0).trans hp.symm)
  rw [← e]
  refine toward_index h (flow_cont T hs.le) fin cK.continuousOn (fun y hy z hz k => ?_) cg g0
    (fun y hy gy => ?_) hc ne hk
  · have hy := mem_closedBall_zero_iff.mp hy
    have hz := mem_closedBall_zero_iff.mp hz
    exact inj y z hy hz (by rw [← at' y hy,← at' z hz,k])
  · have hy := mem_closedBall_zero_iff.mp hy
    have gy := mem_closedBall_zero_iff.mp gy
    refine coordinate_inj T ?_
    rw [flow_at,at' y hy,at' _ gy,comm y hy gy]

/-! ### Triangles -/

section Triangle
variable {a b c : V}

private def facePoint (a b c : V) (y : Space 0) (v : V) : ℝ :=
  if v = a then 1/3+y 0/8 else if v = b then 1/3+y 1/8 else if v = c then 1/3-(y 0+y 1)/8 else 0

omit [Fintype V] in
private lemma facePoint_at (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (y : Space 0) :
    facePoint a b c y a = 1/3+y 0/8 ∧ facePoint a b c y b = 1/3+y 1/8 ∧
      facePoint a b c y c = 1/3-(y 0+y 1)/8 ∧ ∀ v, v ∉ ({a,b,c} : Finset V) → facePoint a b c y v = 0 := by
  refine ⟨if_pos rfl,?_,?_,fun v hv => ?_⟩
  · rw [facePoint,if_neg ab.symm,if_pos rfl]
  · rw [facePoint,if_neg ac.symm,if_neg bc.symm,if_pos rfl]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    rw [facePoint,if_neg hv.1,if_neg hv.2.1,if_neg hv.2.2]

include fin in
lemma face_index (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {i : I} (hi : T.labels i = {a,b,c})
    {p : M} (hp : coordinate T p = even {a,b,c}) : site h (toward (flow T hs.le)) p = 1 := by
  have val := facePoint_at ab ac bc
  have sum3 (F : V → ℝ) : ∑ v ∈ ({a,b,c} : Finset V), F v = F a+F b+F c := by
    rw [Finset.sum_insert (by simp [ab,ac]),Finset.sum_pair bc,add_assoc]
  have sq (y) : square (facePoint a b c y) = faceSq y := by
    rw [square_on _ (val y).2.2.2,sum3,(val y).1,(val y).2.1,(val y).2.2.1]; rfl
  refine drawn_index T h hs fin (f := facePoint a b c) (g := faceMove s) (fun v => ?_) (fun y hy => ?_)
    (fun y z _ _ e => ?_) (faceMove_cont hs) ?_ (fun y _ _ => ?_) one_pos
    (fun y => face_moves hs) (fun r => face_spin hs) ?_
  · unfold facePoint
    split_ifs <;> fun_prop
  · obtain ⟨p0,p1⟩ := abs_le.mp (coord_le hy 0)
    obtain ⟨q0,q1⟩ := abs_le.mp (coord_le hy 1)
    obtain ⟨x,-,e⟩ := coordinate_onto T i (facePoint a b c y) (fun v => by
      unfold facePoint
      split_ifs <;> linarith) (by rw [hi]; exact (val y).2.2.2) (by
        rw [hi,sum3,(val y).1,(val y).2.1,(val y).2.2.1]; ring)
    exact ⟨x,e⟩
  · have i := congrFun e a
    have j := congrFun e b
    rw [(val y).1,(val z).1] at i
    rw [(val y).2.1,(val z).2.1] at j
    ext k
    fin_cases k
    · change y 0 = z 0; linarith
    · change y 1 = z 1; linarith
  · ext k
    have : faceSq 0 = 1/3 := by simp [faceSq]; norm_num
    have d : (1:ℝ)+s*(1/3) ≠ 0 := by positivity
    fin_cases k
    · change 8*((1/3+0/8)*(1+s*(1/3+0/8))/(1+s*faceSq 0)-1/3) = (0:ℝ)
      rw [this]; field_simp; ring
    · change 8*((1/3+0/8)*(1+s*(1/3+0/8))/(1+s*faceSq 0)-1/3) = (0:ℝ)
      rw [this]; field_simp; ring
  · have D := (face_bottom hs y).ne'
    have m0 : faceMove s y 0 = 8*((1/3+y 0/8)*(1+s*(1/3+y 0/8))/(1+s*faceSq y)-1/3) := rfl
    have m1 : faceMove s y 1 = 8*((1/3+y 1/8)*(1+s*(1/3+y 1/8))/(1+s*faceSq y)-1/3) := rfl
    funext v
    rw [shift,sq]
    by_cases v1 : v = a
    · subst v1; rw [(val y).1,(val _).1,m0]; ring
    by_cases v2 : v = b
    · subst v2; rw [(val y).2.1,(val _).2.1,m1]; ring
    by_cases v3 : v = c
    · subst v3
      rw [(val y).2.2.1,(val _).2.2.1,m0,m1]
      have e : 1+s*faceSq y = 1+s*((1/3+y 0/8)^2+(1/3+y 1/8)^2+(1/3-(y 0+y 1)/8)^2) := rfl
      generalize 1+s*faceSq y = d at D e
      field_simp
      rw [e]
      ring
    · have hv : v ∉ ({a,b,c} : Finset V) := by simp [v1,v2,v3]
      rw [(val y).2.2.2 v hv,(val _).2.2.2 v hv,zero_mul,zero_div]
  · rw [hp]
    have three : ({a,b,c} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
    funext v
    rw [even,three]
    split_ifs with k
    · simp only [Finset.mem_insert,Finset.mem_singleton] at k
      rcases k with rfl | rfl | rfl
      · rw [(val 0).1]; simp
      · rw [(val 0).2.1]; simp
      · rw [(val 0).2.2.1]; simp
    · rw [(val 0).2.2.2 v k]

end Triangle

/-! ### Edges -/

section Edge
variable {a b c d : V}

private def edgePoint (a b c d : V) (y : Space 0) (v : V) : ℝ :=
  if v = a then (1-|y 0|/4)/2+y 1/4 else if v = b then (1-|y 0|/4)/2-y 1/4 else
    if v = c then max (y 0) 0/4 else if v = d then max (-y 0) 0/4 else 0

omit [Fintype V] in
private lemma edgePoint_at (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (y : Space 0) : edgePoint a b c d y a = (1-|y 0|/4)/2+y 1/4 ∧
      edgePoint a b c d y b = (1-|y 0|/4)/2-y 1/4 ∧ edgePoint a b c d y c = max (y 0) 0/4 ∧
      edgePoint a b c d y d = max (-y 0) 0/4 ∧
      ∀ v, v ∉ ({a,b,c,d} : Finset V) → edgePoint a b c d y v = 0 := by
  refine ⟨if_pos rfl,?_,?_,?_,fun v hv => ?_⟩
  · rw [edgePoint,if_neg ab.symm,if_pos rfl]
  · rw [edgePoint,if_neg ac.symm,if_neg bc.symm,if_pos rfl]
  · rw [edgePoint,if_neg ad.symm,if_neg bd.symm,if_neg cd.symm,if_pos rfl]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    rw [edgePoint,if_neg hv.1,if_neg hv.2.1,if_neg hv.2.2.1,if_neg hv.2.2.2]

private lemma edge_side {s q h w D : ℝ} (D0 : 0 < D) (hD : D = 1+s*((1-h)^2/2+q^2/8+w)) (hw : w = h^2) :
    ((1-h)/2+q/4)*(1+s*((1-h)/2+q/4))/D = (1-h*(1+s*h)/D)/2+q*(1+s*(1-h))/D/4 := by
  have := D0.ne'
  field_simp
  rw [hD,hw]
  ring

include fin in
lemma edge_index (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    {i j : I} (hi : T.labels i = {a,b,c}) (hj : T.labels j = {a,b,d})
    {p : M} (hp : coordinate T p = even {a,b}) : site h (toward (flow T hs.le)) p = -1 := by
  have val := edgePoint_at ab ac bc ad bd cd
  have sum3 (F : V → ℝ) {e : V} (ae : a ≠ e) (be : b ≠ e) :
      ∑ v ∈ ({a,b,e} : Finset V), F v = F a+F b+F e := by
    rw [Finset.sum_insert (by simp [ab,ae]),Finset.sum_pair be,add_assoc]
  have sq (y) : square (edgePoint a b c d y) = edgeSq y := by
    rw [square_on _ (val y).2.2.2.2,Finset.sum_insert (by simp [ab,ac,ad]),
      Finset.sum_insert (by simp [bc,bd]),Finset.sum_pair cd,(val y).1,(val y).2.1,(val y).2.2.1,
      (val y).2.2.2.1,edgeSq]
    rcases le_total 0 (y 0) with k | k
    · rw [max_eq_left k,max_eq_right (neg_nonpos.mpr k)]; ring
    · rw [max_eq_right k,max_eq_left (neg_nonneg.mpr k)]; ring
  refine drawn_index T h hs fin (f := edgePoint a b c d) (g := edgeMove s) (fun v => ?_) (fun y hy => ?_)
    (fun y z _ _ e => ?_) (edgeMove_cont hs) ?_ (fun y _ _ => ?_) one_pos
    (fun y => edge_moves hs) (fun r => edge_spin hs) ?_
  · unfold edgePoint
    split_ifs <;> fun_prop
  · have p1 := coord_le hy 0
    obtain ⟨q0,q1⟩ := abs_le.mp (coord_le hy 1)
    have pos (v) : 0 ≤ edgePoint a b c d y v := by
      unfold edgePoint
      have := le_max_right (y 0) 0
      have := le_max_right (-y 0) 0
      split_ifs <;> linarith
    rcases le_total 0 (y 0) with k | k
    · obtain ⟨x,-,e⟩ := coordinate_onto T i (edgePoint a b c d y) pos (fun v hv => by
        rw [hi] at hv
        by_cases vd : v = d
        · rw [vd,(val y).2.2.2.1,max_eq_right (neg_nonpos.mpr k),zero_div]
        · refine (val y).2.2.2.2 v ?_
          simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv ⊢
          exact ⟨hv.1,hv.2.1,hv.2.2,vd⟩) (by
        rw [hi,sum3 _ ac bc,(val y).1,(val y).2.1,(val y).2.2.1,max_eq_left k,abs_of_nonneg k]; ring)
      exact ⟨x,e⟩
    · obtain ⟨x,-,e⟩ := coordinate_onto T j (edgePoint a b c d y) pos (fun v hv => by
        rw [hj] at hv
        by_cases vc : v = c
        · rw [vc,(val y).2.2.1,max_eq_right k,zero_div]
        · refine (val y).2.2.2.2 v ?_
          simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv ⊢
          exact ⟨hv.1,hv.2.1,vc,hv.2.2⟩) (by
        rw [hj,sum3 _ ad bd,(val y).1,(val y).2.1,(val y).2.2.2.1,max_eq_left (neg_nonneg.mpr k),
          abs_of_nonpos k]; ring)
      exact ⟨x,e⟩
  · have i := congrFun e a
    have j := congrFun e b
    have k := congrFun e c
    have l := congrFun e d
    rw [(val y).1,(val z).1] at i
    rw [(val y).2.1,(val z).2.1] at j
    rw [(val y).2.2.1,(val z).2.2.1] at k
    rw [(val y).2.2.2.1,(val z).2.2.2.1] at l
    have r (t : ℝ) : max t 0 - max (-t) 0 = t := by
      rcases le_total 0 t with h | h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    ext k
    fin_cases k
    · change y 0 = z 0; linarith [r (y 0),r (z 0)]
    · change y 1 = z 1; linarith
  · ext k
    fin_cases k
    · change 0*(1+s*(|0|/4))/(1+s*edgeSq 0) = (0:ℝ); ring
    · change 0*(1+s*(1-|0|/4))/(1+s*edgeSq 0) = (0:ℝ); ring
  · have D := edge_bottom hs y
    have m0 : edgeMove s y 0 = y 0*(1+s*(|y 0|/4))/(1+s*edgeSq y) := rfl
    have m1 : edgeMove s y 1 = y 1*(1+s*(1-|y 0|/4))/(1+s*edgeSq y) := rfl
    have u : 0 < (1+s*(|y 0|/4))/(1+s*edgeSq y) := by positivity
    have size : |edgeMove s y 0|/4 = |y 0|/4*(1+s*(|y 0|/4))/(1+s*edgeSq y) := by
      rw [m0,mul_div_assoc,abs_mul,abs_of_pos u]; ring
    have hD : 1+s*edgeSq y = 1+s*((1-|y 0|/4)^2/2+(y 1)^2/8+(y 0)^2/16) := rfl
    have hw : (y 0)^2/16 = (|y 0|/4)^2 := by rw [div_pow,sq_abs]; norm_num
    have grow (t : ℝ) : max t 0*((1+s*(|y 0|/4))/(1+s*edgeSq y)) =
        max (t*((1+s*(|y 0|/4))/(1+s*edgeSq y))) 0 := by
      rw [max_mul_of_nonneg _ _ u.le,zero_mul]
    funext v
    rw [shift,sq]
    by_cases v1 : v = a
    · subst v1
      rw [(val y).1,(val _).1,size,m1]
      exact edge_side D hD hw
    by_cases v2 : v = b
    · subst v2
      rw [(val y).2.1,(val _).2.1,size,m1]
      have := edge_side (q := -y 1) D (by rw [neg_sq]; exact hD) hw
      calc _ = ((1-|y 0|/4)/2+-y 1/4)*(1+s*((1-|y 0|/4)/2+-y 1/4))/(1+s*edgeSq y) := by ring
        _ = _ := by rw [this]; ring
    by_cases v3 : v = c
    · subst v3
      rw [(val y).2.2.1,(val _).2.2.1,m0,mul_div_assoc (y 0),← grow]
      rcases le_total 0 (y 0) with k | k
      · rw [max_eq_left k,abs_of_nonneg k]; ring
      · rw [max_eq_right k]; ring
    by_cases v4 : v = d
    · subst v4
      rw [(val y).2.2.2.1,(val _).2.2.2.1,m0,mul_div_assoc (y 0),← neg_mul,← grow]
      rcases le_total 0 (y 0) with k | k
      · rw [max_eq_right (neg_nonpos.mpr k)]; ring
      · rw [max_eq_left (neg_nonneg.mpr k),abs_of_nonpos k]; ring
    · have hv : v ∉ ({a,b,c,d} : Finset V) := by simp [v1,v2,v3,v4]
      rw [(val y).2.2.2.2 v hv,(val _).2.2.2.2 v hv,zero_mul,zero_div]
  · rw [hp]
    funext v
    rw [even,Finset.card_pair ab]
    split_ifs with k
    · simp only [Finset.mem_insert,Finset.mem_singleton] at k
      rcases k with rfl | rfl
      · rw [(val 0).1]; simp
      · rw [(val 0).2.1]; simp
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at k
      by_cases v3 : v = c
      · rw [v3,(val 0).2.2.1]; simp
      by_cases v4 : v = d
      · rw [v4,(val 0).2.2.2.1]; simp
      · rw [(val 0).2.2.2.2 v (by simp [k.1,k.2,v3,v4])]

end Edge

/-! ### Vertices -/

section Vertex

omit [CompactSpace M] in
lemma coordinate_rest (x : M) {v w : V} (ne : w ≠ v) : coordinate T x w ≤ 1 - coordinate T x v := by
  have a := coordinate_sum T x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at a
  have b := Finset.single_le_sum (f := coordinate T x) (fun w _ => coordinate_nonneg T x w)
    (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ w⟩)
  linarith

omit [CompactSpace M] in
lemma square_bound (x : M) (v : V) :
    square (coordinate T x) ≤ coordinate T x v^2+(1-coordinate T x v)^2 := by
  have a := coordinate_sum T x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at a
  rw [square,← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have b : ∑ w ∈ Finset.univ.erase v, coordinate T x w ^ 2 ≤
      ∑ w ∈ Finset.univ.erase v, (1-coordinate T x v)*coordinate T x w :=
    Finset.sum_le_sum fun w hw => by
      have := coordinate_rest T x (Finset.ne_of_mem_erase hw)
      have := coordinate_nonneg T x w
      nlinarith
  rw [← Finset.mul_sum] at b
  have c : ∑ w ∈ Finset.univ.erase v, coordinate T x w = 1-coordinate T x v := by linarith
  rw [c] at b
  linarith

omit [CompactSpace M] in
lemma flow_center (x : M) {v : V} (h : 1/2 ≤ coordinate T x v) :
    coordinate T x v ≤ coordinate T (flow T hs.le x) v ∧
      (1/2 < coordinate T x v → coordinate T x v < 1 → coordinate T x v < coordinate T (flow T hs.le x) v) := by
  have D := bottom hs.le (coordinate T x)
  have e := shift_change hs.le (coordinate T x) v
  rw [← flow_at T hs.le] at e
  have b := square_bound T x v
  have c := coordinate_le T x v
  constructor
  · have : 0 ≤ coordinate T x v - square (coordinate T x) := by nlinarith
    have := div_nonneg (mul_nonneg hs.le (mul_nonneg (coordinate_nonneg T x v) this)) D.le
    linarith
  · intro l u
    have : 0 < coordinate T x v - square (coordinate T x) := by
      nlinarith [mul_pos (sub_pos.mpr u) (show 0 < 2*coordinate T x v-1 by linarith)]
    have := div_pos (mul_pos hs (mul_pos (show 0 < coordinate T x v by linarith) this)) D
    linarith

private def flat : Space 0 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private def intoDisc (y : Space 0) : Chapter01.Disc := ⟨flat (clip y).val,by
  rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]; exact Chapter10.bound _⟩

private lemma intoDisc_cont : Continuous intoDisc :=
  (flat.continuous.comp (continuous_subtype_val.comp clip_cont)).subtype_mk _

private lemma intoDisc_at {y : Space 0} (h : ‖y‖ ≤ 1) : (intoDisc y).val = flat y := by
  change flat (clip y).val = _
  rw [clip_small h]

include fin in
lemma vertex_index (tri : TriangulatedSurface T) {v : V} (used : (incident T.labels v).Nonempty)
    {p : M} (hp : coordinate T p = even {v}) : site h (toward (flow T hs.le)) p = 1 := by
  obtain ⟨k,u,fan⟩ := fan_of_star tri used
  obtain ⟨F,emb,mid,full⟩ := fan_disc T fan
  have stay (z) : flow T hs.le (F z) ∈ range F := by
    have a : F z ∈ range F := mem_range_self z
    rw [full] at a ⊢
    obtain ⟨i,hi,a⟩ := mem_iUnion₂.mp a
    refine mem_iUnion₂.mpr ⟨i,hi,tile_of_support T fun w hw => ?_⟩
    rw [flow_at,shift,coordinate_off T a hw,zero_mul,zero_div]
  choose G hG using stay
  have cG : Continuous G := by
    refine emb.isInducing.continuous_iff.mpr ?_
    have : F ∘ G = fun z => flow T hs.le (F z) := funext hG
    rw [this]
    exact (flow_cont T hs.le).comp F.continuous
  let g (y : Space 0) : Space 0 := flat.symm (G (intoDisc y)).val
  have gn (y) : ‖g y‖ = ‖(G (intoDisc y)).val‖ := LinearIsometryEquiv.norm_map _ _
  have gb (y) : ‖g y‖ ≤ 1 := by rw [gn]; exact mem_closedBall_zero_iff.mp (G (intoDisc y)).2
  have dn {y : Space 0} (hy : ‖y‖ ≤ 1) : ‖(intoDisc y).val‖ = ‖y‖ := by
    rw [intoDisc_at hy,LinearIsometryEquiv.norm_map]
  have cv {y : Space 0} (hy : ‖y‖ ≤ 1) : coordinate T (F (intoDisc y)) v = 1-‖y‖ := by rw [mid,dn hy]
  have cg' (y) : coordinate T (flow T hs.le (F (intoDisc y))) v = 1-‖g y‖ := by
    rw [← hG,mid,gn]
  have cg : Continuous g := flat.symm.continuous.comp (continuous_subtype_val.comp (cG.comp intoDisc_cont))
  have z0 : ‖(0 : Space 0)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have less {y : Space 0} (y0 : 0 < ‖y‖) (y1 : ‖y‖ < 1/2) : ‖g y‖ < ‖y‖ := by
    have hy : ‖y‖ ≤ 1 := by linarith
    have a := (flow_center T hs (F (intoDisc y)) (v := v) (by rw [cv hy]; linarith)).2
      (by rw [cv hy]; linarith) (by rw [cv hy]; linarith)
    rw [cv hy,cg'] at a
    linarith
  refine drawn_index T h hs fin (f := fun y => coordinate T (F (intoDisc y))) (g := g)
    (fun w => (coordinate_cont T w).comp (F.continuous.comp intoDisc_cont)) (fun y _ => ⟨_,rfl⟩)
    (fun y z hy hz e => ?_) cg ?_ (fun y hy gy => ?_) (show (0:ℝ) < 1/2 by norm_num)
    (fun y y0 y1 e => ?_) (fun r r0 r1 => inward_spin cg r0 fun y hy => ?_) ?_
  · have := congrArg Subtype.val (emb.injective (coordinate_inj T e))
    rw [intoDisc_at hy,intoDisc_at hz] at this
    exact flat.injective this
  · have a := (flow_center T hs (F (intoDisc 0)) (v := v) (by rw [cv z0,norm_zero]; norm_num)).1
    rw [cv z0,cg',norm_zero] at a
    exact norm_le_zero_iff.mp (by linarith)
  · rw [← flow_at T hs.le,← hG]
    congr 2
    refine Subtype.ext ?_
    rw [intoDisc_at gy]
    exact (flat.apply_symm_apply _).symm
  · have := less y0 y1
    rw [e] at this
    exact lt_irrefl _ this
  · have := less (y := y) (by rw [hy]; exact r0) (by rw [hy]; exact r1)
    rwa [hy] at this
  · rw [hp]
    funext w
    change _ = coordinate T (F (intoDisc 0)) w
    rw [even]
    have one := cv z0
    rw [norm_zero,sub_zero] at one
    split_ifs with k
    · rw [Finset.mem_singleton.mp k,one]; simp
    · have a := coordinate_rest T (F (intoDisc 0)) (v := v) (w := w) (by simpa using k)
      rw [one,sub_self] at a
      exact le_antisymm (coordinate_nonneg T _ w) a

end Vertex

include fin in
/-- The index at the center of a simplex is the sign of its dimension. -/
theorem simplex_index (tri : TriangulatedSurface T) {t : Finset V} (ht : Simplex T.labels t) :
    site h (toward (flow T hs.le)) (center T ht) = (-1)^(t.card-1) := by
  have at' := center_at T ht
  obtain ⟨ne,i,hi⟩ := ht
  have le := Finset.card_le_card hi
  rw [T.three] at le
  have pos := ne.card_pos
  have third {a b : V} (ab : a ≠ b) {j : I} (hj : ({a,b} : Finset V) ⊆ T.labels j) :
      ∃ c, a ≠ c ∧ b ≠ c ∧ T.labels j = {a,b,c} := by
    have n : (T.labels j \ {a,b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hj,T.three,Finset.card_pair ab]
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp n
    have m : c ∈ T.labels j \ {a,b} := by rw [hc]; exact Finset.mem_singleton_self c
    have o := (Finset.mem_sdiff.mp m).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at o
    refine ⟨c,Ne.symm o.1,Ne.symm o.2,?_⟩
    rw [← Finset.sdiff_union_of_subset hj,hc]
    ext v
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rcases (show t.card = 1 ∨ t.card = 2 ∨ t.card = 3 by omega) with n | n | n
  · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp n
    rw [n]
    exact vertex_index T h hs fin tri ⟨i,Finset.singleton_subset_iff.mp hi⟩ at'
  · obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp n
    rw [n]
    obtain ⟨k,l,kl,star⟩ := tri.2.2.1 _ n ⟨i,hi⟩
    have hk : ({a,b} : Finset V) ⊆ T.labels k := (show k ∈ edgeStar T.labels {a,b} from star ▸ Or.inl rfl)
    have hl : ({a,b} : Finset V) ⊆ T.labels l := (show l ∈ edgeStar T.labels {a,b} from star ▸ Or.inr rfl)
    obtain ⟨c,ac,bc,ek⟩ := third ab hk
    obtain ⟨d,ad,bd,el⟩ := third ab hl
    have cd : c ≠ d := fun e => kl (tri.2.1 (by rw [ek,el,e]))
    exact (edge_index T h hs fin ab ac bc ad bd cd ek el at').trans (by norm_num)
  · have e : t = T.labels i := Finset.eq_of_subset_of_card_le hi (by rw [T.three,n])
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp n
    rw [n]
    exact (face_index T h hs fin ab ac bc e.symm at').trans (by norm_num)

end
end Kinsey.TopologyOfSurfaces.Chapter11.Flowing
