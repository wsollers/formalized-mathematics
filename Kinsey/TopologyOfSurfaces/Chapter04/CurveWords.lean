import Kinsey.TopologyOfSurfaces.Chapter04.CurveEdges

/-! Words read along closed curves in a graph, and cells parametrized as polygons. -/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Nets
open Set Function Topology Metric Chapter10.Tiling Words Chapter03
noncomputable section

variable {X : Type*} [TopologicalSpace X] {V Γ A B S T U : Set X}
variable {n : ℕ} {e : ℕ → C(unitInterval,X)}

/-- The arc `A` from `p` to `q` passes along the edges named by the word. -/
def Trail (n : ℕ) (e : ℕ → C(unitInterval,X)) (w : Word) (A : Set X) (p q : X) : Prop :=
  ∃ G : ℝ → X, Continuous G ∧ InjOn G (Icc 0 w.length) ∧ G '' Icc 0 w.length = A ∧
    G 0 = p ∧ G w.length = q ∧
    ∀ (i : ℕ) c b, w[i]? = some ⟨c,b⟩ → c < n ∧ ∀ t : unitInterval, G (i+t) = e c (toward b t)

lemma toward_cont (b : Bool) : Continuous (toward b) := by
  cases b
  · exact unitInterval.continuous_symm
  · exact continuous_id

lemma toward_inj (b : Bool) : Injective (toward b) := fun s t h => by
  rw [← toward_twice b s,h,toward_twice]

lemma single_trail {c : ℕ} (hc : c < n) (i : Injective (e c)) (b : Bool) :
    Trail n e [⟨c,b⟩] (range (e c)) (e c (toward b 0)) (e c (toward b 1)) := by
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have pv (t : unitInterval) : P t = t := projIcc_val _ t
  have len : ((([⟨c,b⟩] : Word).length : ℕ) : ℝ) = 1 := by simp
  have at1 (t : unitInterval) : e c (toward b (P t)) = e c (toward b t) := by rw [pv]
  refine ⟨fun x => e c (toward b (P x)),
    (e c).continuous.comp ((toward_cont b).comp (continuous_projIcc (h := zero_le_one))),
    ?_,?_,at1 0,?_,?_⟩
  · rw [len]
    intro x hx y hy h
    have := toward_inj b (i h)
    have hx' := pv ⟨x,hx⟩; have hy' := pv ⟨y,hy⟩
    exact congrArg Subtype.val (hx'.symm.trans (this.trans hy'))
  · rw [len]
    ext x
    constructor
    · rintro ⟨t,-,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨(toward b t : unitInterval),(toward b t).2,by
        change e c (toward b (P _)) = _
        rw [pv,toward_twice]⟩
  · change e c (toward b (P ((1:ℕ):ℝ))) = _
    rw [Nat.cast_one]; exact at1 1
  · intro i d a h
    obtain ⟨rfl,h'⟩ := get_single.mp h
    obtain ⟨rfl,rfl⟩ := Mark.mk.inj h'
    refine ⟨hc,fun t => ?_⟩
    change e d (toward a (P (((0:ℕ):ℝ)+t))) = _
    rw [Nat.cast_zero,zero_add]; exact at1 t

/-- Two trails that share an end, one after the other. -/
lemma join_trails {u v : Word} {p q r : X} (h : Trail n e u A p q) (k : Trail n e v B q r) :
    ∃ G : ℝ → X, Continuous G ∧ G '' Icc 0 (u++v).length = A ∪ B ∧ G 0 = p ∧
      G (u++v).length = r ∧ G u.length = q ∧
      (∀ (i : ℕ) c b, (u++v)[i]? = some ⟨c,b⟩ → c < n ∧
        ∀ t : unitInterval, G (i+t) = e c (toward b t)) ∧
      ∀ x ∈ Icc (0:ℝ) (u++v).length, ∀ y ∈ Icc (0:ℝ) (u++v).length, G x = G y → x ≤ y → x = y ∨
        (x < u.length ∧ u.length < y ∧ G x ∈ A ∩ B) := by
  obtain ⟨G,cG,iG,imG,G0,G1,rG⟩ := h
  obtain ⟨H,cH,iH,imH,H0,H1,rH⟩ := k
  let m : ℝ := u.length
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have len : ((u++v).length : ℝ) = m + v.length := by simp [m]
  have v0 : (0:ℝ) ≤ v.length := Nat.cast_nonneg _
  let F : ℝ → X := fun x => if x ≤ m then G x else H (x-m)
  have lo {x} (h : x ≤ m) : F x = G x := if_pos h
  have hi {x} (h : m ≤ x) : F x = H (x-m) := by
    rcases h.eq_or_lt with rfl | h
    · rw [lo le_rfl,sub_self,H0]; exact G1
    · exact if_neg (not_le.mpr h)
  have inA {x} (h0 : 0 ≤ x) (h1 : x ≤ m) : F x ∈ A := by
    rw [lo h1,← imG]; exact ⟨x,⟨h0,h1⟩,rfl⟩
  have inB {x} (h0 : m ≤ x) (h1 : x ≤ m + v.length) : F x ∈ B := by
    rw [hi h0,← imH]; exact ⟨x-m,⟨by linarith,by linarith⟩,rfl⟩
  refine ⟨F,?_,?_,?_,?_,(lo le_rfl).trans G1,?_,?_⟩
  · refine cG.if_le (cH.comp (continuous_id.sub continuous_const)) continuous_id continuous_const ?_
    rintro x rfl
    rw [sub_self,H0]; exact G1
  · rw [len]
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      rcases le_total t m with h | h
      · exact Or.inl (inA ht.1 h)
      · exact Or.inr (inB h ht.2)
    · rintro (h | h)
      · obtain ⟨t,ht,rfl⟩ := imG.superset h
        exact ⟨t,⟨ht.1,ht.2.trans (by linarith)⟩,lo ht.2⟩
      · obtain ⟨t,ht,rfl⟩ := imH.superset h
        refine ⟨m+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
        rw [hi (by linarith [ht.1]),add_sub_cancel_left]
  · rw [lo m0,G0]
  · rw [len,hi (by linarith),add_sub_cancel_left,H1]
  · intro i c b h
    rcases get_append.mp h with k | ⟨j,rfl,k⟩
    · have := (side_bounds (get_lt k) · |>.2)
      exact ⟨(rG i c b k).1,fun t => (lo (this t)).trans ((rG i c b k).2 t)⟩
    · refine ⟨(rH j c b k).1,fun t => ?_⟩
      have e : ((u.length+j:ℕ):ℝ)+t = m+(j+t) := by push_cast; ring
      have p : (0:ℝ) ≤ j+t := add_nonneg (Nat.cast_nonneg _) t.2.1
      rw [e,hi (by linarith),add_sub_cancel_left]
      exact (rH j c b k).2 t
  · rw [len]
    intro x hx y hy h le
    rcases le_or_gt y m with a | a
    · left
      rw [lo a,lo (le.trans a)] at h
      exact iG ⟨hx.1,le.trans a⟩ ⟨hy.1,a⟩ h
    rcases le_or_gt m x with b | b
    · left
      rw [hi b,hi a.le] at h
      have := iH ⟨by linarith,by linarith [hx.2]⟩ ⟨by linarith,by linarith [hy.2]⟩ h
      linarith
    · exact Or.inr ⟨b,a,inA hx.1 b.le,h ▸ inB a.le hy.2⟩

lemma Trail.append {u v : Word} {p q r : X} (h : Trail n e u A p q) (k : Trail n e v B q r)
    (meet : A ∩ B ⊆ {q}) : Trail n e (u++v) (A ∪ B) p r := by
  obtain ⟨G,c,im,g0,g1,at_q,rd,inj⟩ := join_trails h k
  refine ⟨G,c,?_,im,g0,g1,rd⟩
  have key : ∀ x ∈ Icc (0:ℝ) (u++v).length, ∀ y ∈ Icc (0:ℝ) (u++v).length, G x = G y → x ≤ y →
      x = y := fun x hx y hy e le => by
    rcases inj x hx y hy e le with h | ⟨a,b,m⟩
    · exact h
    exfalso
    have m : G x = G u.length := (meet m).trans at_q.symm
    rcases inj x hx u.length ⟨Nat.cast_nonneg _,by simp⟩ m a.le with h | h
    · exact (a.ne h).elim
    · exact (lt_irrefl _ h.2.1).elim
  intro x hx y hy e
  rcases le_total x y with h | h
  · exact key x hx y hy e h
  · exact (key y hy x hx e.symm h).symm

/-- Two trails with both ends in common form a closed curve. -/
lemma close_trails {u v : Word} {p q : X} (h : Trail n e u A p q) (k : Trail n e v B q p)
    (meet : A ∩ B ⊆ {p,q}) (ne : p ≠ q) : ∃ γ : C(Circle,X), Injective γ ∧ range γ = A ∪ B ∧
      u++v ≠ [] ∧ ∀ (i : ℕ) c b, (u++v)[i]? = some ⟨c,b⟩ → c < n ∧
        ∀ t : unitInterval, γ (Wrap ((i+t)/(u++v).length)) = e c (toward b t) := by
  obtain ⟨G,c,im,g0,g1,at_q,rd,inj⟩ := join_trails h k
  have pos : 0 < (u++v).length := by
    refine Nat.pos_of_ne_zero fun z => ne ?_
    have : u.length = 0 := by rw [List.length_append] at z; omega
    rw [← g0,← at_q,this,Nat.cast_zero]
  obtain ⟨γ,hγ⟩ := weave pos G c (g0.trans g1.symm)
  have cov (z : Circle) : ∃ x ∈ Icc (0:ℝ) (u++v).length, Wrap (x/(u++v).length) = z := by
    obtain ⟨x,h0,h1,e⟩ := rim_position pos z
    exact ⟨x,⟨h0,h1⟩,rim_inj e⟩
  have mem : (u.length:ℝ) ∈ Icc (0:ℝ) (u++v).length := ⟨Nat.cast_nonneg _,by simp⟩
  have key : ∀ x ∈ Icc (0:ℝ) (u++v).length, ∀ y ∈ Icc (0:ℝ) (u++v).length, G x = G y → x ≤ y →
      Wrap (x/(u++v).length) = Wrap (y/(u++v).length) := by
    intro x hx y hy e le
    rcases inj x hx y hy e le with rfl | ⟨a,b,m⟩
    · rfl
    rcases meet m with m | m
    · have x0 : 0 = x := by
        rcases inj 0 ⟨le_rfl,hx.1.trans hx.2⟩ x hx (g0.trans m.symm) hx.1 with h | h
        · exact h
        · exact (lt_asymm h.2.1 a).elim
      have y1 : y = (u++v).length := by
        rcases inj y hy _ ⟨hx.1.trans hx.2,le_rfl⟩ ((e.symm.trans m).trans g1.symm) hy.2 with h | h
        · exact h
        · exact (lt_asymm h.1 b).elim
      rw [← x0,y1]
      exact (rim_inj (post_period pos)).symm
    · rcases inj x hx _ mem (m.trans at_q.symm) a.le with h | h
      · exact (a.ne h).elim
      · exact (lt_irrefl _ h.2.1).elim
  refine ⟨γ,?_,?_,List.length_pos_iff.mp pos,?_⟩
  · intro z w h
    obtain ⟨x,hx,rfl⟩ := cov z
    obtain ⟨y,hy,rfl⟩ := cov w
    rw [hγ x hx.1 hx.2,hγ y hy.1 hy.2] at h
    rcases le_total x y with l | l
    · exact key x hx y hy h l
    · exact (key y hy x hx h.symm l).symm
  · rw [← im]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,hx,rfl⟩ := cov z
      exact ⟨x,hx,(hγ x hx.1 hx.2).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hγ x hx.1 hx.2⟩
  · intro i c b h
    refine ⟨(rd i c b h).1,fun t => ?_⟩
    have := side_bounds (get_lt h) t
    rw [hγ _ this.1 this.2]
    exact (rd i c b h).2 t

lemma Web.trail [T2Space X] (W : Web V Γ n e) {p q : X} (a : Arc A p q) (sub : A ⊆ Γ)
    (hp : p ∈ V) (hq : q ∈ V) (fin : (A ∩ V).Finite) : ∃ w, Trail n e w A p q := by
  induction k : (A ∩ V).ncard using Nat.strong_induction_on generalizing A p q with
  | _ k ih =>
    by_cases m : A ∩ V ⊆ {p,q}
    · obtain ⟨c,hc,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := W.edge a sub m hp hq
      · exact ⟨_,single_trail hc (W.inj c hc) true⟩
      · have := single_trail hc (W.inj c hc) false
        rw [toward_false,toward_false,unitInterval.symm_zero,unitInterval.symm_one] at this
        exact ⟨_,this⟩
    obtain ⟨r,⟨rA,rV⟩,nr⟩ := not_subset.mp m
    obtain ⟨B,C,b,c,meet,rfl⟩ := a.cut rA (fun e => nr (Or.inl e)) fun e => nr (Or.inr e)
    subst k
    have sB : B ∩ V ⊆ (B ∪ C) ∩ V := inter_subset_inter_left _ subset_union_left
    have sC : C ∩ V ⊆ (B ∪ C) ∩ V := inter_subset_inter_left _ subset_union_right
    obtain ⟨u,hu⟩ := ih _ (ncard_lt_ncard (sB.ssubset_of_ne fun e => by
      have : q ∈ B ∩ V := e ▸ ⟨Or.inr c.right,hq⟩
      exact c.ne (meet ⟨this.1,c.right⟩).symm) fin) b (subset_union_left.trans sub) hp rV
      (fin.subset sB) rfl
    obtain ⟨v,hv⟩ := ih _ (ncard_lt_ncard (sC.ssubset_of_ne fun e => by
      have : p ∈ C ∩ V := e ▸ ⟨Or.inl b.left,hp⟩
      exact b.ne (meet ⟨b.left,this.1⟩)) fin) c (subset_union_right.trans sub) rV hq
      (fin.subset sC) rfl
    exact ⟨_,hu.append hv meet⟩

/-- Every cell of the graph is a polygon whose sides run along the edges. -/
theorem Web.polygon [T2Space X] (W : Web V Γ n e) (fV : V.Finite) (h : Cell Γ U) :
    ∃ w : Word, w ≠ [] ∧ ∃ g : C(Plate,X), Injective g ∧ g '' core = U ∧ g '' rims ⊆ Γ ∧
      (∀ (i : ℕ) c b, w[i]? = some ⟨c,b⟩ → c < n) ∧ Reads w g (fun c => e c) := by
  obtain ⟨E,i,rfl,r,-,-⟩ := h
  have l : Loop (E '' rims) := by
    rw [rims_range,← range_comp]
    exact loop_of_map (E.continuous.comp rim_cont) (i.comp rim_inj)
  obtain ⟨p,hp,q,hq,ne⟩ := W.two l r
  obtain ⟨A,B,a,b,meet,cov⟩ := l.split hp.1 hq.1 ne
  obtain ⟨u,hu⟩ := W.trail a ((cov ▸ subset_union_left).trans r) hp.2 hq.2
    (fV.subset inter_subset_right)
  obtain ⟨v,hv⟩ := W.trail b.symm ((cov ▸ subset_union_right).trans r) hq.2 hp.2
    (fV.subset inter_subset_right)
  obtain ⟨γ,iγ,rγ,w0,rd⟩ := close_trails hu hv meet ne
  rw [cov] at rγ
  let f := (E.continuous.isClosedEmbedding i).isEmbedding.toHomeomorph
  have into (z) : γ z ∈ range E := by
    obtain ⟨y,-,h⟩ := rγ.subset ⟨z,rfl⟩
    exact ⟨y,h⟩
  have back (z) : E (f.symm ⟨γ z,into z⟩) = γ z := congrArg Subtype.val (f.apply_symm_apply _)
  let φ : Circle → ℂ := fun z => (f.symm ⟨γ z,into z⟩ : Plate)
  have cφ : Continuous φ :=
    continuous_subtype_val.comp (f.symm.continuous.comp (γ.continuous.subtype_mk _))
  have iφ : Injective φ := fun z w h => iγ (by
    rw [← back z,← back w]; exact congrArg E (Subtype.ext h))
  have rφ : range φ = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨y,hy,h⟩ := rγ.subset ⟨w,rfl⟩
      have : y = f.symm ⟨γ w,into w⟩ := i (h.trans (back w).symm)
      subst this
      exact mem_sphere_zero_iff_norm.mpr hy
    · intro hz
      have hz := mem_sphere_zero_iff_norm.mp hz
      let y : Plate := ⟨z,mem_closedBall_zero_iff.mpr hz.le⟩
      obtain ⟨w,hw⟩ := rγ.superset ⟨y,hz,rfl⟩
      exact ⟨w,congrArg Subtype.val (i ((back w).trans hw))⟩
  obtain ⟨G,iG,cG,eG⟩ := fill_plate cφ iφ
  rw [rφ,circle_inside] at cG
  have all (z : Plate) : G z ∈ closedBall (0:ℂ) 1 := by
    have : z ∈ core ∪ rims := by rw [core_rims]; trivial
    rcases this with k | k
    · exact ball_subset_closedBall (cG ▸ ⟨z,k,rfl⟩)
    · rw [rims_range] at k
      obtain ⟨u,rfl⟩ := k
      rw [eG]
      exact (f.symm ⟨γ u,into u⟩).2
  let g : C(Plate,X) := ⟨fun z => E ⟨G z,all z⟩,by fun_prop⟩
  have gr (z : Circle) : g (Chapter01.rim z) = γ z := by
    rw [← back z]
    exact congrArg E (Subtype.ext (eG z))
  refine ⟨u++v,w0,g,fun z w h => iG (congrArg Subtype.val (i h)),?_,?_,
    fun i c b h => (rd i c b h).1,?_⟩
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,mem_ball_zero_iff.mp (cG ▸ ⟨z,hz,rfl⟩),rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,h⟩ := cG.superset (mem_ball_zero_iff.mpr hy)
      exact ⟨z,hz,congrArg E (Subtype.ext h)⟩
  · rw [rims_range]
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    rw [gr]
    exact r (rγ ▸ ⟨z,rfl⟩)
  · refine reads_of fun i c b h t => ?_
    exact (gr _).trans ((rd i c b h).2 t)

end
end Kinsey.TopologyOfSurfaces.Chapter04.Nets
