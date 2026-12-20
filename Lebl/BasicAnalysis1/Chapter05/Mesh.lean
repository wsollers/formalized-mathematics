import Lebl.BasicAnalysis1.Chapter05.Integral

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Set Filter
open scoped Topology
variable {a b c ε δ v m M : ℝ} {f : ℝ → ℝ}

def Grid (p : Part a b) (n : ℕ) (d : ℝ) :=
  p.all (fun x y => y-x = d) ∧
  ∀ w, p.sum w = ∑ i ∈ Finset.range n, w (a+i*d) (a+(i+1:ℝ)*d) * d

theorem grid_aux (a d : ℝ) (hd : 0 < d) (n : ℕ) :
    ∃ p : Part a (a+n*d), Grid p n d := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨.point a,trivial,fun w => by simp [Part.sum]⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    obtain ⟨p,h,g⟩ := ih
    have t : a + (n+1:ℝ)*d - (a+n*d) = d := by ring
    refine ⟨p.join (.cell (sub_pos.mp (hd.trans_eq t.symm))),
      ?_,fun w => ?_⟩
    · rw [Part.all,Part.all]
      exact ⟨h,t⟩
    rw [Part.sum,Part.sum,g,Finset.sum_range_succ,t]

theorem grid (e : a < b) (n : ℕ) (hn : 0 < n) :
    ∃ p : Part a b, Grid p n ((b-a)/n) := by
  have k : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨p,h⟩ := grid_aux a ((b-a)/n) (div_pos (sub_pos.mpr e) k) n
  generalize hz : a + n*((b-a)/n) = z at p h
  have t : z = b := by rw [← hz,mul_div_cancel₀ _ k.ne']; ring
  clear hz
  subst z
  exact ⟨p,h⟩

theorem Part.imp (p : Part a b) {r s : ℝ → ℝ → Prop}
    (h : p.all r) (w : ∀ x y, a ≤ x → x < y → y ≤ b → r x y → s x y) : p.all s := by
  induction p with
  | point => trivial
  | cell e => exact w _ _ le_rfl e le_rfl h
  | join p q l t =>
    exact ⟨l h.1 fun x y i j k => w x y i j (k.trans q.le),
      t h.2 fun x y i j k => w x y (p.le.trans i) j k⟩

theorem smallGrid (e : a ≤ b) (h : 0 < δ) : ∃ p : Part a b, p.fine δ := by
  rcases e.eq_or_lt with rfl|e
  · exact ⟨.point _,trivial⟩
  obtain ⟨n,hn,t⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (b-a)).eventually (gt_mem_nhds h))).exists
  obtain ⟨p,g,_⟩ := grid e n hn
  exact ⟨p,p.imp g fun _ _ _ _ _ v => v.trans_lt t⟩

theorem smallProduct (K : ℝ) (h : 0 < ε) : ∃ d : ℝ, 0 < d ∧ K*d < ε := by
  have i := (continuous_const.mul continuous_id : Continuous (fun x : ℝ => K*x))
  have w : ∀ᶠ x in 𝓝[>] (0:ℝ), K*x < ε :=
    i.continuousWithinAt (gt_mem_nhds (by simpa using h))
  exact (Filter.Eventually.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin) w).exists

theorem Bd.mesh (h : Bd f a b) (e : a ≤ b) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
      lower f a b - ε < p.L f ∧ p.U f < upper f a b + ε := by
  obtain ⟨m,M,h⟩ := h
  obtain ⟨p,i⟩ := lowerNear (f := f) e (half_pos u)
  obtain ⟨q,j⟩ := upperNear (f := f) e (half_pos u)
  obtain ⟨K,hK,l⟩ := p.compare h
  obtain ⟨J,hJ,r⟩ := q.compare h
  obtain ⟨d,hd,t⟩ := smallProduct (K+J) (half_pos u)
  exact ⟨d,hd,fun s hs => by
    have y := (l s d hd.le fun z _ => s.fine_short hs z).1
    have z := (r s d hd.le fun z _ => s.fine_short hs z).2
    constructor <;> nlinarith⟩

def MeshLimit (f : ℝ → ℝ) (a b v : ℝ) := Bd f a b ∧
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
    |p.L f - v| < ε ∧ |p.U f - v| < ε

theorem exercise_5_1_12 (e : a ≤ b) (v : ℝ) : Has f a b v ↔ MeshLimit f a b v := by
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨h.2.1,fun ε u => ?_⟩
    obtain ⟨d,hd,t⟩ := h.2.1.mesh e u
    refine ⟨d,hd,fun p hp => ?_⟩
    obtain ⟨l,r⟩ := t p hp
    obtain ⟨i,j⟩ := h.bounds p
    rw [abs_lt,abs_lt]
    constructor <;> constructor <;> linarith [h.2.2,area_of_le (f := f) e]
  · rintro ⟨h,w⟩
    refine squeezeArea e h fun ε u => ?_
    obtain ⟨d,hd,t⟩ := w ε u
    obtain ⟨p,hp⟩ := smallGrid e hd
    obtain ⟨l,r⟩ := t p hp
    exact ⟨p,by linarith [(abs_lt.mp l).1],by linarith [(abs_lt.mp r).2]⟩
abbrev MeshDarbouxCriterion := @exercise_5_1_12

-- A choice of one tag per leaf. No consistency is imposed at a shared endpoint.
def Part.tag : {a b : ℝ} → Part a b → (ℝ → ℝ) → ℝ → Prop
  | _, _, .point _, _, v => v = 0
  | x, y, .cell _, f, v => ∃ t ∈ Icc x y, v = f t * (y-x)
  | _, _, .join p q, f, v => ∃ r s, p.tag f r ∧ q.tag f s ∧ v = r+s

theorem Part.sample (p : Part a b) (f : ℝ → ℝ) : p.tag f (p.sum fun _ y => f y) := by
  induction p with
  | point => rfl
  | cell e => exact ⟨_,right_mem_Icc.mpr e.le,rfl⟩
  | join _ _ l r => exact ⟨_,_,l,r,rfl⟩

theorem Part.sandwich (p : Part a b) (h : Bd f a b) (w : p.tag f v) :
    p.L f ≤ v ∧ v ≤ p.U f := by
  induction p generalizing v with
  | point => exact ⟨le_of_eq (Eq.symm w),le_of_eq w⟩
  | cell e =>
    obtain ⟨t,ht,rfl⟩ := w
    have i := h.localBounds t ht
    exact ⟨mul_le_mul_of_nonneg_right i.1 (sub_nonneg.mpr e.le),
      mul_le_mul_of_nonneg_right i.2 (sub_nonneg.mpr e.le)⟩
  | join p q l r =>
    obtain ⟨x,y,i,j,rfl⟩ := w
    obtain ⟨s,t⟩ := l (h.sub le_rfl q.le) i
    obtain ⟨u,z⟩ := r (h.sub p.le le_rfl) j
    exact ⟨add_le_add s u,add_le_add t z⟩

theorem Part.extremeTags (p : Part a b) (h : Bd f a b) (e : 0 < ε) :
    ∃ r s, p.tag f r ∧ p.tag f s ∧ r < p.L f + ε ∧ p.U f - ε < s := by
  induction p generalizing ε with
  | point => exact ⟨0,0,rfl,rfl,by simpa [L,sum] using e,by simpa [U,sum] using e⟩
  | @cell x y u =>
    have j := sub_pos.mpr u
    have k := div_pos e j
    have t := (nonempty_Icc.mpr u.le).image f
    obtain ⟨_,⟨z,i,rfl⟩,l⟩ := exists_lt_of_csInf_lt t (lt_add_of_pos_right _ k)
    obtain ⟨_,⟨w,n,rfl⟩,r⟩ := exists_lt_of_lt_csSup t (sub_lt_self _ k)
    refine ⟨_,_,⟨z,i,rfl⟩,⟨w,n,rfl⟩,?_,?_⟩
    · simp only [L,sum,lo]; linarith [(lt_div_iff₀ j).mp (sub_lt_iff_lt_add'.mpr l)]
    · simp only [U,sum,hi]; linarith [(lt_div_iff₀ j).mp (sub_lt_comm.mp r)]
  | join p q l r =>
    obtain ⟨x,y,i,j,k,t⟩ := l (h.sub le_rfl q.le) (half_pos e)
    obtain ⟨z,w,u,v,s,d⟩ := r (h.sub p.le le_rfl) (half_pos e)
    exact ⟨x+z,y+w,⟨_,_,i,u,rfl⟩,⟨_,_,j,v,rfl⟩,by rw [joinL]; linarith,by rw [joinU]; linarith⟩

theorem Bd.join (l : Bd f a b) (r : Bd f b c) : Bd f a c := by
  obtain ⟨m,M,l⟩ := l
  obtain ⟨n,N,r⟩ := r
  refine ⟨min m n,max M N,fun x hx => ?_⟩
  rcases le_total x b with e|e
  · obtain ⟨i,j⟩ := l x ⟨hx.1,e⟩
    exact ⟨min_le_of_left_le i,le_max_of_le_left j⟩
  · obtain ⟨i,j⟩ := r x ⟨e,hx.2⟩
    exact ⟨min_le_of_right_le i,le_max_of_le_right j⟩

theorem Part.bounded_of_tags (p : Part a b) (h : ∀ v, p.tag f v → m ≤ v ∧ v ≤ M) :
    Bd f a b := by
  induction p generalizing m M with
  | point x => exact (Lebl.BasicAnalysis1.Chapter05.point f x).1.2.1
  | @cell x y u =>
    exact ⟨m/(y-x),M/(y-x),fun t ht =>
      ⟨(div_le_iff₀ (sub_pos.mpr u)).mpr (h _ ⟨t,ht,rfl⟩).1,
       (le_div_iff₀ (sub_pos.mpr u)).mpr (h _ ⟨t,ht,rfl⟩).2⟩⟩
  | @join a b c p q l r =>
    let w := fun (_ y : ℝ) => f y
    apply Bd.join (b := b)
    · apply l (m := m-q.sum w) (M := M-q.sum w)
      intro v hv
      obtain ⟨i,j⟩ := h (v+q.sum w) ⟨_,_,hv,q.sample f,rfl⟩
      constructor <;> linarith
    · apply r (m := m-p.sum w) (M := M-p.sum w)
      intro v hv
      obtain ⟨i,j⟩ := h (p.sum w+v) ⟨_,_,p.sample f,hv,rfl⟩
      constructor <;> linarith

def TaggedLimit (f : ℝ → ℝ) (a b v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ p : Part a b, p.fine d →
    ∀ r, p.tag f r → |r-v| < ε

theorem exercise_5_1_13 (e : a ≤ b) (v : ℝ) : Has f a b v ↔ TaggedLimit f a b v := by
  constructor
  · intro h ε u
    obtain ⟨d,hd,w⟩ := ((exercise_5_1_12 e v).mp h).2 ε u
    refine ⟨d,hd,fun p hp r hr => ?_⟩
    obtain ⟨l,t⟩ := p.sandwich h.1.2.1 hr
    obtain ⟨i,j⟩ := w p hp
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp i).1,(abs_lt.mp j).2]
  · intro h
    obtain ⟨δ,u,w⟩ := h 1 one_pos
    obtain ⟨q,t⟩ := smallGrid e u
    have i := q.bounded_of_tags (f := f) (m := v-1) (M := v+1) fun r hr => by
      obtain ⟨l,k⟩ := abs_lt.mp (w q t r hr)
      constructor <;> linarith
    refine squeezeArea e i fun ε j => ?_
    obtain ⟨d,hd,z⟩ := h _ (half_pos j)
    obtain ⟨p,hp⟩ := smallGrid e hd
    obtain ⟨r,s,l,k,n,m⟩ := p.extremeTags i (half_pos j)
    exact ⟨p,by linarith [(abs_lt.mp (z p hp r l)).1],by linarith [(abs_lt.mp (z p hp s k)).2]⟩
abbrev TaggedRiemannEquivalence := @exercise_5_1_13

theorem remark_5_1_15 (h : RI f a b) : TaggedLimit f a b (area f a b) :=
  (exercise_5_1_13 h.1 _).mp ⟨h,rfl⟩
abbrev AggregateLocalSamples := @remark_5_1_15

theorem exercise_5_1_7 (h : RI f a b) (u : 0 < ε) :
    ∃ p : Part a b, ∀ r, p.tag f r → |area f a b - r| < ε := by
  obtain ⟨d,hd,w⟩ := (exercise_5_1_13 h.1 _).mp ⟨h,rfl⟩ ε u
  obtain ⟨p,t⟩ := smallGrid h.1 hd
  exact ⟨p,fun r i => by rw [abs_sub_comm]; exact w p t r i⟩
abbrev SimultaneousTagApproximation := @exercise_5_1_7

def rightRule (f : ℝ → ℝ) (n : ℕ) :=
  (1/(n:ℝ)) * ∑ i ∈ Finset.range n, f ((i+1:ℝ)/n)

theorem exercise_5_1_11_a (h : RI f 0 1) :
    Tendsto (rightRule f) atTop (𝓝 (area f 0 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε u
  obtain ⟨d,hd,w⟩ := (exercise_5_1_13 h.1 _).mp ⟨h,rfl⟩ ε u
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually (gt_mem_nhds hd)] with n hn t
  obtain ⟨p,g,k⟩ := grid zero_lt_one n hn
  have i := w p (p.imp g fun _ _ _ _ _ v => by simpa [v] using t) _ (p.sample f)
  rw [k] at i
  simpa [Real.dist_eq,rightRule,Finset.mul_sum,div_eq_mul_inv,mul_comm] using i
abbrev UniformRightRule := @exercise_5_1_11_a

theorem exercise_5_1_11_b : ¬ RI dirichlet 0 1 ∧ Tendsto (rightRule dirichlet) atTop (𝓝 1) := by
  refine ⟨example_5_1_4.2.2.2,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have e (i : ℕ) : dirichlet ((i+1:ℝ)/n) = 1 :=
    if_neg fun h => h ⟨((i:ℚ)+1)/n,by push_cast; rfl⟩
  simp [rightRule,e,hn.ne']
abbrev RationalSamplingBlindSpot := exercise_5_1_11_b

end Lebl.BasicAnalysis1.Chapter05
