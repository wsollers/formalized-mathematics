import Kinsey.TopologyOfSurfaces.Chapter11.CutLayout

/-! The pieces cut out of a cylinder: a double cone around each marked point
with a rod to the top, and a thickened form of the same picture. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Cuts
open Chapter02 Chapter10 Counting Metric Set
open scoped Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H]

def diamond (q : H) (h r : ℝ) : Set (H × ℝ) := {p | ‖p.1-q‖+|p.2-h| ≤ r}
def rod (q : H) (h r : ℝ) : Set (H × ℝ) := {p | p.1 = q ∧ h+r ≤ p.2 ∧ p.2 ≤ 1}
def bud (q : H) (h r : ℝ) : Set (H × ℝ) := {p | ‖p.1-q‖ ≤ r*(p.2-(h-r)) ∧ p.2 ≤ h+r}
def pipe (q : H) (h r : ℝ) : Set (H × ℝ) :=
  {p | ‖p.1-q‖ ≤ r*(p.2-(h-r)) ∧ h+r ≤ p.2 ∧ p.2 ≤ 1}
variable (H) in
def Tall : Set (H × ℝ) := {p | ‖p.1‖ < 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1}

/-- Room around finitely many vertical lines. -/
structure Room {ι : Type*} (q : ι → H) (h : ι → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  apart : ∀ i j, i ≠ j → 4*r ≤ dist (q i) (q j)
  side : ∀ i, ‖q i‖+2*r < 1
  bot : ∀ i, -1 < h i-r
  top : ∀ i, h i+r < 1

theorem room_exists {ι : Type*} [Finite ι] {q : ι → H} {h : ι → ℝ} (inj : Function.Injective q)
    (cyl : ∀ i, (q i,h i) ∈ Cyl H) : ∃ r, Room q h r := by
  have small (a b : ℝ) (c : ℝ) (ab : a < b) : ∀ᶠ r in 𝓝[>] (0 : ℝ), a+c*r < b := by
    have : Continuous fun r : ℝ => a+c*r := by fun_prop
    exact nhdsWithin_le_nhds (this.continuousAt.eventually_lt continuousAt_const (by simpa))
  have a : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 4*r ≤ dist (q i) (q j) := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases ij : i = j
    · exact .of_forall fun _ n => (n ij).elim
    · filter_upwards [small 0 _ 4 (dist_pos.mpr (inj.ne ij))] with r hr _
      linarith
  have b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ‖q i‖+2*r < 1 :=
    Filter.eventually_all.mpr fun i => small _ _ 2 (cyl i).1
  have c : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, -h i+1*r < 1 :=
    Filter.eventually_all.mpr fun i => small _ _ 1 (by linarith [(cyl i).2.1])
  have d : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, h i+1*r < 1 :=
    Filter.eventually_all.mpr fun i => small _ _ 1 (cyl i).2.2
  obtain ⟨r,ha,hb,hc,hd,hr⟩ := (a.and (b.and (c.and (d.and self_mem_nhdsWithin)))).exists
  exact ⟨r,hr,ha,hb,fun i => by linarith [hc i],fun i => by linarith [hd i]⟩

namespace Room
variable {ι : Type*} {q : ι → H} {h : ι → ℝ} {r : ℝ} (R : Room q h r)
include R

lemma diamond_near (i : ι) {p : H × ℝ} (hp : p ∈ diamond (q i) (h i) r) :
    ‖p.1-q i‖ < 2*r ∧ h i-r ≤ p.2 ∧ p.2 ≤ h i+r := by
  have a : ‖p.1-q i‖+|p.2-h i| ≤ r := hp
  have b := abs_le.mp (show |p.2-h i| ≤ r by linarith [norm_nonneg (p.1-q i)])
  exact ⟨by linarith [abs_nonneg (p.2-h i),R.pos],by linarith,by linarith⟩

lemma rod_near (i : ι) {p : H × ℝ} (hp : p ∈ rod (q i) (h i) r) :
    ‖p.1-q i‖ < 2*r ∧ h i-r ≤ p.2 ∧ p.2 ≤ 1 := by
  refine ⟨?_,by linarith [hp.2.1,R.pos],hp.2.2⟩
  rw [hp.1,sub_self,norm_zero]
  linarith [R.pos]

lemma wedge_near (i : ι) {p : H × ℝ} (a : ‖p.1-q i‖ ≤ r*(p.2-(h i-r))) (b : p.2 ≤ 1) :
    ‖p.1-q i‖ < 2*r ∧ h i-r ≤ p.2 := by
  have := R.pos
  have := R.bot i
  have := norm_nonneg (p.1-q i)
  constructor <;> nlinarith

lemma bud_near (i : ι) {p : H × ℝ} (hp : p ∈ bud (q i) (h i) r) :
    ‖p.1-q i‖ < 2*r ∧ h i-r ≤ p.2 ∧ p.2 ≤ h i+r :=
  have a := R.wedge_near i hp.1 (hp.2.trans (R.top i).le)
  ⟨a.1,a.2,hp.2⟩

lemma pipe_near (i : ι) {p : H × ℝ} (hp : p ∈ pipe (q i) (h i) r) :
    ‖p.1-q i‖ < 2*r ∧ h i-r ≤ p.2 ∧ p.2 ≤ 1 :=
  have a := R.wedge_near i hp.1 hp.2.2
  ⟨a.1,a.2,hp.2.2⟩

lemma side_of (i : ι) {p : H × ℝ} (a : ‖p.1-q i‖ < 2*r) : ‖p.1‖ < 1 := by
  have := norm_add_le (p.1-q i) (q i)
  rw [sub_add_cancel] at this
  linarith [R.side i]

lemma tall_of (i : ι) {p : H × ℝ} (a : ‖p.1-q i‖ < 2*r ∧ h i-r ≤ p.2 ∧ p.2 ≤ 1) : p ∈ Tall H :=
  ⟨R.side_of i a.1,by linarith [R.bot i],a.2.2⟩
lemma cyl_of (i : ι) {p : H × ℝ} (a : ‖p.1-q i‖ < 2*r ∧ h i-r ≤ p.2 ∧ p.2 ≤ h i+r) :
    p ∈ Cyl H :=
  ⟨R.side_of i a.1,by linarith [R.bot i],by linarith [R.top i]⟩

lemma split {i j : ι} (ij : i ≠ j) {p : H × ℝ} (a : ‖p.1-q i‖ < 2*r)
    (b : ‖p.1-q j‖ < 2*r) : False := by
  have := dist_triangle_left (q i) (q j) p.1
  rw [dist_eq_norm p.1,dist_eq_norm p.1] at this
  linarith [R.apart i j ij]

omit R in
def thin (h : ι → ℝ) (r : ℝ) (i : ι) (t : ℝ) : ℝ := max (r-|t-h i|) 0
omit R in
def wide (h : ι → ℝ) (r : ℝ) (i : ι) (t : ℝ) : ℝ := r*max (t-(h i-r)) 0

lemma thin_widths : Widths (fun i => h i-r) (2*r) (thin h r) where
  cont i := by unfold thin; fun_prop
  nonneg i t := le_max_right _ _
  small i t _ := max_lt (by linarith [abs_nonneg (t-h i),R.pos]) (by linarith [R.pos])
  start i t ht := max_eq_right (by linarith [neg_le_abs (t-h i)])

lemma wide_widths : Widths (fun i => h i-r) (2*r) (wide h r) where
  cont i := by unfold wide; fun_prop
  nonneg i t := mul_nonneg R.pos.le (le_max_right _ _)
  small i t ht := by
    rw [wide,mul_comm 2]
    exact mul_lt_mul_of_pos_left (max_lt (by linarith [R.bot i]) (by norm_num)) R.pos
  start i t ht := by rw [wide,max_eq_right (by linarith),mul_zero]

lemma out_thin : Cyl H ∩ Out q (fun i => h i-r) (thin h r) =
    Cyl H \ ⋃ i, (diamond (q i) (h i) r ∪ rod (q i) (h i) r) := by
  ext p
  refine and_congr_right fun hp => ?_
  rw [mem_iUnion,not_exists]
  refine forall_congr' fun i => ?_
  have pos := R.pos
  constructor
  · rintro (a | a) (b | b)
    · exact a.not_ge (R.diamond_near i b).2.1
    · exact a.not_ge (R.rod_near i b).2.1
    · have b' : ‖p.1-q i‖+|p.2-h i| ≤ r := b
      have a' := (le_max_left _ _).trans_lt a
      linarith
    · have a' := (le_max_right _ _).trans_lt a
      rw [b.1,sub_self,norm_zero] at a'
      exact a'.false
  · intro a
    by_contra no
    rw [not_or,not_lt,not_lt] at no
    obtain ⟨u,v⟩ := no
    change h i-r ≤ p.2 at u
    rcases le_max_iff.mp v with w | w
    · exact a (.inl (show ‖p.1-q i‖+|p.2-h i| ≤ r by linarith))
    · have e : p.1 = q i := sub_eq_zero.mp (norm_le_zero_iff.mp w)
      rcases le_total (h i+r) p.2 with z | z
      · exact a (.inr ⟨e,z,hp.2.2.le⟩)
      · refine a (.inl (show ‖p.1-q i‖+|p.2-h i| ≤ r from ?_))
        rw [e,sub_self,norm_zero,zero_add]
        exact abs_le.mpr ⟨by linarith,by linarith⟩

omit R in
lemma bud_pipe (i : ι) {p : H × ℝ} (hp : p.2 ≤ 1) :
    p ∈ bud (q i) (h i) r ∪ pipe (q i) (h i) r ↔ ‖p.1-q i‖ ≤ r*(p.2-(h i-r)) := by
  constructor
  · rintro (a | a) <;> exact a.1
  · exact fun a => (le_total p.2 (h i+r)).imp (fun b => ⟨a,b⟩) fun b => ⟨a,b,hp⟩

lemma out_wide : Cyl H ∩ Out q (fun i => h i-r) (wide h r) =
    Cyl H \ ⋃ i, (bud (q i) (h i) r ∪ pipe (q i) (h i) r) := by
  ext p
  refine and_congr_right fun hp => ?_
  rw [mem_iUnion,not_exists]
  refine forall_congr' fun i => ?_
  rw [bud_pipe i hp.2.2.le,not_le]
  have pos := R.pos
  change p.2 < h i-r ∨ r*max (p.2-(h i-r)) 0 < _ ↔ _
  constructor
  · rintro (a | a)
    · nlinarith [norm_nonneg (p.1-q i)]
    · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) pos.le).trans_lt a
  · intro a
    rcases lt_or_ge p.2 (h i-r) with b | b
    · exact .inl b
    · right; rwa [max_eq_left (by linarith)]

omit R in
/-- The ceiling left by the wedges. -/
def roof [Fintype ι] (q : ι → H) (h : ι → ℝ) (r : ℝ) (y : H) : ℝ :=
  (Finset.univ : Finset (Option ι)).inf' ⟨none,Finset.mem_univ _⟩
    fun o => o.elim 1 fun i => h i-r+‖y-q i‖/r

omit R in
lemma roof_cont [Fintype ι] : Continuous (roof q h r) := by
  refine Continuous.finset_inf'_apply _ fun o _ => ?_
  cases o
  · exact continuous_const
  · change Continuous fun y : H => _-r+‖y-_‖/r
    fun_prop

omit R in
lemma lt_roof [Fintype ι] {y : H} {t : ℝ} :
    t < roof q h r y ↔ t < 1 ∧ ∀ i, t < h i-r+‖y-q i‖/r := by
  rw [roof,Finset.lt_inf'_iff]
  exact ⟨fun a => ⟨a none (Finset.mem_univ _),fun i => a (some i) (Finset.mem_univ _)⟩,
    fun a o _ => by cases o; exacts [a.1,a.2 _]⟩

omit R in
lemma roof_le [Fintype ι] (y : H) : roof q h r y ≤ 1 :=
  Finset.inf'_le (fun o : Option ι => o.elim 1 fun i => h i-r+‖y-q i‖/r) (Finset.mem_univ none)

lemma roof_low [Fintype ι] (y : H) : -1 < roof q h r y :=
  lt_roof.mpr ⟨by norm_num,fun i => by
    have := R.bot i
    have := div_nonneg (norm_nonneg (y-q i)) R.pos.le
    linarith⟩

/-- The open ball with the wedges removed is the open ball below the roof. -/
lemma below [Fintype ι] : Inner H ∩ {p | relax p ∈ Out q (fun i => h i-r) (wide h r)} =
    ceiling roof_cont R.roof_low '' Inner H := by
  rw [ceiling_inner]
  ext p
  have pos := R.pos
  constructor
  · rintro ⟨a,b⟩
    have hp := relax_cyl a
    have a' := inner_iff.mp a
    have c := cap_pos a'.1
    have o := R.out_wide.le ⟨hp,b⟩
    refine ⟨a'.1,a'.2.1,?_⟩
    have : p.2/cap p.1 < roof q h r p.1 := by
      refine lt_roof.mpr ⟨hp.2.2,fun i => ?_⟩
      have n : relax p ∉ bud (q i) (h i) r ∪ pipe (q i) (h i) r :=
        fun z => o.2 (mem_iUnion.mpr ⟨i,z⟩)
      rw [bud_pipe i hp.2.2.le,not_le] at n
      change r*(p.2/cap p.1-(h i-r)) < ‖p.1-q i‖ at n
      rw [← lt_div_iff₀' pos] at n
      linarith
    rwa [div_lt_iff₀' c] at this
  · rintro ⟨a,b,d⟩
    have c := cap_pos a
    have inn : p ∈ Inner H := inner_iff.mpr ⟨a,b,d.trans_le
      (mul_le_of_le_one_right c.le (roof_le _))⟩
    refine ⟨inn,?_⟩
    have hp := relax_cyl inn
    have e := (div_lt_iff₀' c).mpr d
    have o : relax p ∈ Cyl H ∩ Out q (fun i => h i-r) (wide h r) := by
      rw [R.out_wide]
      refine ⟨hp,fun z => ?_⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp z
      rw [bud_pipe i hp.2.2.le] at hi
      change ‖p.1-q i‖ ≤ r*(p.2/cap p.1-(h i-r)) at hi
      rw [← div_le_iff₀' pos] at hi
      linarith [(lt_roof.mp e).2 i]
    exact o.2

omit R in
lemma roof_round [Fintype ι] (low : ∀ y, -1 < roof q h r y) :
    ceiling roof_cont low '' Round H ⊆ Round H := by
  rw [ceiling_round]
  rintro p ⟨a,b,d⟩
  exact round_iff.mpr ⟨a,b,d.trans (mul_le_of_le_one_right (cap_nonneg _) (roof_le _))⟩

/-- Diamonds and rods leave as much as wedges do. -/
theorem opened [NormedSpace ℝ H] [Finite ι] : Nonempty
    (↥(Inner H ∩ {p | relax p ∈ Out q (fun i => h i-r) (thin h r)}) ≃ₜ Inner H) := by
  haveI := Fintype.ofFinite ι
  have a := widen (fun i j ij => by linarith [R.apart i j ij]) R.thin_widths R.wide_widths R.side
  exact ⟨(unroll _).symm.trans (a.trans ((unroll _).trans
    ((Homeomorph.setCongr R.below).trans ((ceiling roof_cont R.roof_low).image _).symm)))⟩

end Room

section Convex
variable [NormedSpace ℝ H] {q : H} {h r : ℝ}

lemma dist_convex (q : H) : ConvexOn ℝ univ fun p : H × ℝ => ‖p.1-q‖ := by
  have := (convexOn_univ_dist (E := H) q).comp_linearMap (LinearMap.fst ℝ H ℝ)
  simpa only [preimage_univ,Function.comp_def,LinearMap.fst_apply,dist_eq_norm] using this

lemma diamond_convex : Convex ℝ (diamond q h r) := by
  have a : ConvexOn ℝ univ fun p : H × ℝ => |p.2-h| := by
    have := (convexOn_univ_dist (E := ℝ) h).comp_linearMap (LinearMap.snd ℝ H ℝ)
    simpa only [preimage_univ,Function.comp_def,LinearMap.snd_apply,Real.dist_eq] using this
  simpa [diamond] using ((dist_convex q).add a).convex_le r

lemma wedge_convex : Convex ℝ {p : H × ℝ | ‖p.1-q‖ ≤ r*(p.2-(h-r))} := by
  intro a ha b hb s t hs ht st
  have c := (dist_convex q).2 (mem_univ a) (mem_univ b) hs ht st
  have ha' : ‖a.1-q‖ ≤ r*(a.2-(h-r)) := ha
  have hb' : ‖b.1-q‖ ≤ r*(b.2-(h-r)) := hb
  refine c.trans ?_
  change s*‖a.1-q‖+t*‖b.1-q‖ ≤ r*(s*a.2+t*b.2-(h-r))
  have e : r*(s*a.2+t*b.2-(h-r)) = s*(r*(a.2-(h-r)))+t*(r*(b.2-(h-r))) := by
    linear_combination r*(h-r)*(st)
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' ht)

lemma level_convex (a b : ℝ) : Convex ℝ {p : H × ℝ | a ≤ p.2 ∧ p.2 ≤ b} :=
  (convex_Icc a b).linear_preimage (LinearMap.snd ℝ H ℝ)

lemma bud_convex : Convex ℝ (bud q h r) := by
  have := (wedge_convex (q := q) (h := h) (r := r)).inter
    ((convex_Iic (h+r)).linear_preimage (LinearMap.snd ℝ H ℝ))
  exact this
lemma pipe_convex : Convex ℝ (pipe q h r) := wedge_convex.inter (level_convex _ _)

end Convex
end
end Kinsey.TopologyOfSurfaces.Chapter11.Cuts
