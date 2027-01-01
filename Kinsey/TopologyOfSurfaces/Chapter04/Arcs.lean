import Kinsey.TopologyOfSurfaces.Chapter04.Projective
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc

/-- Position `x` on the rim of a polygon with `N` equal sides, measured in sides. -/
def post (N : ℕ) (x : ℝ) : D := Chapter01.rim (Wrap (x / N))

/-- Side number `i` of the polygon with `N` sides, traversed counterclockwise. -/
def side (N i : ℕ) (t : unitInterval) : D := post N (i + t.val)

lemma wrap_cont : Continuous Wrap := figure_3_7.2.continuous

lemma rim_cont : Continuous Chapter01.rim := by
  unfold Chapter01.rim
  exact (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).subtype_mk _

lemma rim_inj : Injective Chapter01.rim := fun _ _ h =>
  Subtype.ext (congrArg (fun z : D => z.val) h)

lemma post_cont (N : ℕ) : Continuous (post N) :=
  rim_cont.comp (wrap_cont.comp (continuous_id.div_const _))

lemma side_cont (N i : ℕ) : Continuous (side N i) :=
  (post_cont N).comp (continuous_const.add continuous_subtype_val)

lemma post_period {N : ℕ} (hN : 0 < N) : post N N = post N 0 := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [post,post,div_self this,zero_div,p057_l18.1,p057_l18.2.2.2.1]

lemma rim_position {N : ℕ} (hN : 0 < N) (z : Circle) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ N ∧ post N x = Chapter01.rim z := by
  obtain ⟨s,rfl⟩ := loop_surj z
  have h : (0 : ℝ) < N := by positivity
  refine ⟨N * s.val,mul_nonneg h.le s.property.1,
    mul_le_of_le_one_right h.le s.property.2,?_⟩
  rw [post,mul_div_cancel_left₀ _ h.ne']
  rfl

/-- A closed path measured in sides descends to the circle. -/
lemma weave {Z : Type*} [TopologicalSpace Z] {N : ℕ} (hN : 0 < N) (G : ℝ → Z)
    (hG : Continuous G) (closed : G 0 = G N) :
    ∃ γ : C(Circle,Z), ∀ x : ℝ, 0 ≤ x → x ≤ N → γ (Wrap (x / N)) = G x := by
  have h : (0 : ℝ) < N := by positivity
  let g : C(unitInterval,Z) := ⟨fun s => G (N * s.val),by fun_prop⟩
  let q : C(unitInterval,Circle) := ⟨loopMap,loop_cont⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous loop_surj loop_cont
  have comp : ∀ a b, q a = q b → g a = g b := by
    intro a b hab
    rcases (loop_ker a b).mp hab with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · simpa [g] using closed
    · simpa [g] using closed.symm
  refine ⟨hq.lift g comp,fun x lo hi => ?_⟩
  let s : unitInterval := ⟨x / N,div_nonneg lo h.le,(div_le_one h).mpr hi⟩
  refine (DFunLike.congr_fun (hq.lift_comp g comp) s).trans ?_
  change G (N * (x / N)) = G x
  rw [mul_div_cancel₀ _ h.ne']

/-- A planar convex cell is a cone over its boundary curve. -/
lemma cell {K : Set ℂ} (hc : Convex ℝ K) (hk : IsCompact K) {c : ℂ} (hi : c ∈ interior K)
    (γ : C(Circle,ℂ)) (inj : Injective γ) (onto : range γ = frontier K) :
    ∃ E : C(D,ℂ), Injective E ∧ range E = K ∧ ∀ z, E (Chapter01.rim z) = γ z := by
  let S : Set ℂ := (fun x => c + x) ⁻¹' K
  have hS : Convex ℝ S := hc.translate_preimage_right c
  have h0 : S ∈ 𝓝 (0 : ℂ) := by
    refine (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds ?_
    simpa using mem_interior_iff_mem_nhds.mp hi
  have hab : Absorbent ℝ S := absorbent_nhds_zero h0
  have hbd : Bornology.IsVonNBounded ℝ S := by
    rw [NormedSpace.isVonNBounded_iff]
    have : S = (fun x => -c + x) '' K := by
      ext x
      constructor
      · intro hx
        exact ⟨c + x,hx,by ring⟩
      · rintro ⟨y,hy,rfl⟩
        simpa [S] using hy
    rw [this]
    exact (hk.image (by fun_prop)).isBounded
  have hf (x : ℂ) : x ∈ frontier S ↔ c + x ∈ frontier K := by
    change x ∈ frontier ((Homeomorph.addLeft c) ⁻¹' K) ↔ _
    rw [← (Homeomorph.addLeft c).preimage_frontier]
    rfl
  have g1 (z : Circle) : gauge S (γ z - c) = 1 := by
    rw [gauge_eq_one_iff_mem_frontier hS h0,hf,add_sub_cancel,← onto]
    exact mem_range_self z
  let P : C(Cylinder,D) := ⟨polar,polar_cont⟩
  have hP : IsQuotientMap P := IsQuotientMap.of_surjective_continuous polar_surj polar_cont
  let F : C(Cylinder,ℂ) := ⟨fun p => c + p.2.val • (γ p.1 - c),by fun_prop⟩
  have gF (p : Cylinder) : gauge S (F p - c) = p.2.val := by
    change gauge S (c + p.2.val • (γ p.1 - c) - c) = _
    rw [add_sub_cancel_left,gauge_smul_of_nonneg p.2.property.1,g1,smul_eq_mul,mul_one]
  have comp : ∀ p q, P p = P q → F p = F q := by
    rintro ⟨z,r⟩ ⟨w,s⟩ h
    have hr : r = s := by
      apply Subtype.ext
      rw [← polar_norm (z,r),← polar_norm (w,s)]
      exact congrArg (fun x : D => ‖x.val‖) h
    subst s
    by_cases h' : r.val = 0
    · change c + r.val • _ = c + r.val • _
      rw [h',zero_smul,zero_smul]
    · have e : (r.val : ℂ) * z = r.val * w := by
        simpa [P,polar] using congrArg (fun x : D => x.val) h
      have : z = w := Subtype.ext (mul_left_cancel₀ (by exact_mod_cast h') e)
      rw [this]
  let E := hP.lift F comp
  have hE (p : Cylinder) : E (polar p) = F p := DFunLike.congr_fun (hP.lift_comp F comp) p
  refine ⟨E,?_,?_,?_⟩
  · intro x y h
    obtain ⟨⟨z,r⟩,rfl⟩ := polar_surj x
    obtain ⟨⟨w,s⟩,rfl⟩ := polar_surj y
    rw [hE,hE] at h
    have hr : r = s := Subtype.ext (by rw [← gF (z,r),← gF (w,s),h])
    subst s
    by_cases h' : r.val = 0
    · apply Subtype.ext
      simp [polar,h']
    · have e := add_left_cancel (show c + r.val • (γ z - c) = c + r.val • (γ w - c) from h)
      have := inj (sub_left_injective (smul_right_injective ℂ h' e))
      rw [this]
  · apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨⟨z,r⟩,rfl⟩ := polar_surj x
      rw [hE]
      have a : γ z ∈ K := hk.isClosed.frontier_subset (onto ▸ mem_range_self z)
      have b := hc.add_smul_sub_mem (interior_subset hi) a r.property
      exact b
    · intro x hx
      have g1' : gauge S (x - c) ≤ 1 := gauge_le_one_of_mem (by simpa [S] using hx)
      let r : unitInterval := ⟨gauge S (x - c),gauge_nonneg _,g1'⟩
      by_cases h : r.val = 0
      · have : x - c = 0 := (gauge_eq_zero hab hbd).mp h
        refine ⟨polar (1,r),(hE _).trans ?_⟩
        change c + r.val • _ = x
        rw [h,zero_smul,add_zero]
        exact (sub_eq_zero.mp this).symm
      · have m : c + r.val⁻¹ • (x - c) ∈ frontier K := by
          rw [← hf,← gauge_eq_one_iff_mem_frontier hS h0,
            gauge_smul_of_nonneg (inv_nonneg.mpr r.property.1),smul_eq_mul]
          exact inv_mul_cancel₀ h
        rw [← onto] at m
        obtain ⟨z,hz⟩ := m
        refine ⟨polar (z,r),(hE _).trans ?_⟩
        change c + r.val • (γ z - c) = x
        rw [hz,add_sub_cancel_left,smul_inv_smul₀ h,add_sub_cancel]
  · intro z
    have : Chapter01.rim z = polar (z,1) := Subtype.ext (by simp [Chapter01.rim,polar])
    rw [this,hE]
    change c + (1 : ℝ) • (γ z - c) = _
    rw [one_smul,add_sub_cancel]

/-- The closed upper half disc. -/
def Dome : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

lemma dome_convex : Convex ℝ Dome :=
  (convex_closedBall _ _).inter
    (convex_halfSpace_ge (Complex.imLm.isLinear) 0)

lemma dome_compact : IsCompact Dome :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

lemma dome_interior : interior Dome = ball 0 1 ∩ {z | 0 < z.im} := by
  rw [Dome,interior_inter,interior_closedBall _ one_ne_zero,Complex.interior_setOf_le_im]

lemma dome_frontier (z : ℂ) :
    z ∈ frontier Dome ↔ (‖z‖ = 1 ∧ 0 ≤ z.im) ∨ (‖z‖ ≤ 1 ∧ z.im = 0) := by
  rw [dome_compact.isClosed.frontier_eq,dome_interior]
  simp only [Dome,mem_sdiff,mem_inter_iff,mem_closedBall_zero_iff,mem_ball_zero_iff,mem_setOf_eq,
    not_and_or,not_lt]
  constructor
  · rintro ⟨⟨a,b⟩,h | h⟩
    · exact Or.inl ⟨le_antisymm a h,b⟩
    · exact Or.inr ⟨a,le_antisymm h b⟩
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact ⟨⟨a.le,b⟩,Or.inl a.ge⟩
    · exact ⟨⟨a,b.ge⟩,Or.inr b.le⟩

def arch (x : ℝ) : ℂ := Wrap (x / 2)

lemma arch_cont : Continuous arch :=
  (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp
    (wrap_cont.comp (continuous_id.div_const _))

lemma arch_norm (x : ℝ) : ‖arch x‖ = 1 := Circle.norm_coe _

lemma arch_zero : arch 0 = 1 := by simp [arch,p057_l18.1]

lemma arch_one : arch 1 = -1 := by rw [arch,p057_l18.2.2.1]; rfl

lemma arch_im (x : ℝ) : (arch x).im = Real.sin (Real.pi * x) := by
  rw [arch,(p057_l17 _).1,show 2 * Real.pi * (x/2) = Real.pi * x by ring]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

lemma arch_up {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : 0 ≤ (arch x).im := by
  rw [arch_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h.1)
    (mul_le_of_le_one_right Real.pi_pos.le h.2)

lemma arch_flat {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) (e : (arch x).im = 0) : x = 0 ∨ x = 1 := by
  rw [arch_im] at e
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp e
  have hx : x = n := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have a : (-1 : ℤ) < n := by
    have : (-1 : ℝ) < n := by linarith [h.1]
    exact_mod_cast this
  have b : n < 2 := by
    have : (n : ℝ) < 2 := by linarith [h.2]
    exact_mod_cast this
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · left; simpa using hx
  · right; simpa using hx

lemma arch_inj {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (e : arch x = arch y) : x = y := by
  obtain ⟨n,hn⟩ := (p059_l08 _ _).mp (Circle.ext e)
  have a : (-1 : ℤ) < n := by
    have : (-1 : ℝ) < n := by linarith [hx.2,hy.1]
    exact_mod_cast this
  have b : n < 1 := by
    have : (n : ℝ) < 1 := by linarith [hx.1,hy.2]
    exact_mod_cast this
  have : n = 0 := by omega
  subst n
  simp at hn
  linarith

lemma arch_surj {z : ℂ} (h : ‖z‖ = 1) (hi : 0 ≤ z.im) : ∃ x ∈ Icc (0:ℝ) 1, arch x = z := by
  have hp := Real.pi_pos
  refine ⟨z.arg / Real.pi,⟨div_nonneg (Complex.arg_nonneg_iff.mpr hi) hp.le,
    (div_le_one hp).mpr (Complex.arg_le_pi z)⟩,?_⟩
  have e : 2 * Real.pi * (z.arg / Real.pi / 2) = z.arg := by field_simp
  rw [arch,Wrap,p057_l14,e,Circle.coe_exp]
  simpa [h] using Complex.norm_mul_exp_arg_mul_I z

/-- A half disc as a polygon: the first `m` sides divide the arc and the last `l`
sides divide the diameter. -/
lemma domeCell {m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    ∃ u : C(D,ℂ), Injective u ∧ range u = Dome ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ m → u (post (m+l) x) = arch (x / m)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ l → u (post (m+l) (m+x)) = ((2*x/l-1 : ℝ) : ℂ)) := by
  have pm : (0:ℝ) < m := by positivity
  have pl : (0:ℝ) < l := by positivity
  have hN : 0 < m + l := by omega
  let G (x : ℝ) : ℂ := if x ≤ m then arch (x / m) else ((2*(x-m)/l-1 : ℝ) : ℂ)
  have hG : Continuous G := by
    refine Continuous.if_le (arch_cont.comp (by fun_prop)) (by fun_prop) continuous_id
      continuous_const ?_
    intro x hx
    change x = m at hx
    subst hx
    rw [div_self pm.ne',arch_one]
    simp
  have g1 (x : ℝ) (h : x ≤ m) : G x = arch (x / m) := if_pos h
  have g2 (x : ℝ) (h : 0 ≤ x) : G (m+x) = ((2*x/l-1 : ℝ) : ℂ) := by
    rcases h.eq_or_lt with rfl | h
    · rw [add_zero,g1 _ le_rfl,div_self pm.ne',arch_one]
      simp
    · change (if _ then _ else _) = _
      rw [if_neg (by linarith),add_sub_cancel_left]
  have closed : G 0 = G ((m+l : ℕ) : ℝ) := by
    rw [g1 0 pm.le,zero_div,arch_zero,Nat.cast_add,g2 _ pl.le,mul_div_cancel_right₀ _ pl.ne']
    norm_num
  obtain ⟨γ,hγ⟩ := weave hN G hG closed
  have split (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ ((m+l : ℕ) : ℝ)) :
      (x ≤ m ∧ G x = arch (x/m) ∧ x/m ∈ Icc (0:ℝ) 1) ∨
      ∃ y : ℝ, 0 ≤ y ∧ y ≤ l ∧ x = m+y ∧ G x = ((2*y/l-1 : ℝ) : ℂ) := by
    rcases le_total x m with h | h
    · exact Or.inl ⟨h,g1 x h,div_nonneg lo pm.le,(div_le_one pm).mpr h⟩
    · refine Or.inr ⟨x-m,by linarith,?_,by ring,?_⟩
      · push_cast at hi
        linarith
      · rw [← g2 _ (by linarith)]
        congr 1
        ring
  have cross (x y : ℝ) (hx : x / m ∈ Icc (0:ℝ) 1) (lo : 0 ≤ y) (hi : y ≤ l)
      (e : arch (x/m) = ((2*y/l-1 : ℝ) : ℂ)) :
      Wrap (x / (m+l : ℕ)) = Wrap ((m+y) / (m+l : ℕ)) := by
    have n0 : ((m+l : ℕ) : ℝ) ≠ 0 := by positivity
    have im0 : (arch (x/m)).im = 0 := by rw [e]; exact Complex.ofReal_im _
    rcases arch_flat hx im0 with h | h
    · rw [h,arch_zero] at e
      have e' : (1:ℝ) = 2*y/l-1 := by exact_mod_cast e
      have : y = l := by field_simp at e'; linarith
      have hx0 : x = 0 := by simpa [pm.ne'] using h
      rw [this,hx0,zero_div,show ((m:ℝ)+l)/(m+l : ℕ) = 1 by push_cast at n0 ⊢; exact div_self n0]
      exact p057_l18.1.trans p057_l18.2.2.2.1.symm
    · rw [h,arch_one] at e
      have e' : (-1:ℝ) = 2*y/l-1 := by exact_mod_cast e
      have : y = 0 := by field_simp at e'; linarith
      have hx0 : x = m := by field_simp at h; linarith
      rw [this,hx0,add_zero]
  have inj : Injective γ := by
    intro z w h
    obtain ⟨x,x0,x1,hx⟩ := rim_position hN z
    obtain ⟨y,y0,y1,hy⟩ := rim_position hN w
    obtain rfl := rim_inj hx
    obtain rfl := rim_inj hy
    rw [hγ x x0 x1,hγ y y0 y1] at h
    rcases split x x0 x1 with ⟨a,ex,ix⟩ | ⟨p,p0,p1,rfl,ex⟩ <;>
      rcases split y y0 y1 with ⟨b,ey,iy⟩ | ⟨q,q0,q1,rfl,ey⟩ <;> rw [ex,ey] at h
    · rw [(div_left_inj' pm.ne').mp (arch_inj ix iy h)]
    · exact cross x q ix q0 q1 h
    · exact (cross y p iy p0 p1 h.symm).symm
    · have e' : 2*p/l-1 = 2*q/l-1 := by exact_mod_cast h
      have : p = q := by field_simp at e'; linarith
      rw [this]
  have onto : range γ = frontier Dome := by
    ext z
    rw [dome_frontier]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨x,x0,x1,hx⟩ := rim_position hN w
      obtain rfl := rim_inj hx
      rw [hγ x x0 x1]
      rcases split x x0 x1 with ⟨a,ex,ix⟩ | ⟨p,p0,p1,rfl,ex⟩ <;> rw [ex]
      · exact Or.inl ⟨arch_norm _,arch_up ix⟩
      · refine Or.inr ⟨?_,Complex.ofReal_im _⟩
        rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
        have a : 0 ≤ 2*p/l := by positivity
        have b : 2*p/l ≤ 2 := by rw [div_le_iff₀ pl]; linarith
        constructor <;> linarith
    · rintro (⟨a,b⟩ | ⟨a,b⟩)
      · obtain ⟨x,hx,rfl⟩ := arch_surj a b
        have h1 : 0 ≤ m*x := mul_nonneg pm.le hx.1
        have h2 : m*x ≤ m := mul_le_of_le_one_right pm.le hx.2
        refine ⟨_,(hγ (m*x) h1 (by push_cast; linarith)).trans ?_⟩
        rw [g1 _ h2,mul_div_cancel_left₀ _ pm.ne']
      · obtain ⟨r,rfl⟩ : ∃ r : ℝ, (r : ℂ) = z := ⟨z.re,Complex.ext rfl (by simp [b])⟩
        rw [Complex.norm_real,Real.norm_eq_abs,abs_le] at a
        have h1 : 0 ≤ (r+1)*l/2 := by
          have : 0 ≤ r+1 := by linarith
          positivity
        have h2 : (r+1)*l/2 ≤ l := by nlinarith
        refine ⟨_,(hγ (m+(r+1)*l/2) (by linarith) (by push_cast; linarith)).trans ?_⟩
        rw [g2 _ h1]
        congr 1
        field_simp
        ring
  have ic : (Complex.I / 2) ∈ interior Dome := by
    rw [dome_interior]
    constructor
    · rw [mem_ball_zero_iff]
      norm_num
    · change 0 < (Complex.I / 2).im
      norm_num
  obtain ⟨u,ui,ur,ue⟩ := cell dome_convex dome_compact ic γ inj onto
  refine ⟨u,ui,ur,fun x lo hi => ?_,fun x lo hi => ?_⟩
  · rw [post,ue,hγ x lo (by push_cast; linarith),g1 x hi]
  · rw [post,ue,hγ _ (by linarith) (by push_cast; linarith),g2 x lo]

lemma arch_opposite {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (e : arch p = -arch q) : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  have h : (arch p).im = -(arch q).im := by rw [e]; rfl
  have a := arch_up hp
  have b := arch_up hq
  have n : (1 : ℂ) ≠ -1 := by norm_num
  rcases arch_flat hp (by linarith) with rfl | rfl <;>
    rcases arch_flat hq (by linarith) with rfl | rfl
  · rw [arch_zero] at e; exact (n e).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · rw [arch_one,neg_neg] at e; exact (n e.symm).elim

/-- The round disc with `m` sides on its upper arc and `n` sides on its lower arc. -/
lemma roundCell {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ u : C(D,ℂ), Injective u ∧ range u = closedBall 0 1 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ m → u (post (m+n) x) = arch (x / m)) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ n → u (post (m+n) (m+x)) = -arch (x / n)) := by
  have pm : (0:ℝ) < m := by positivity
  have pn : (0:ℝ) < n := by positivity
  have hN : 0 < m + n := by omega
  let G (x : ℝ) : ℂ := if x ≤ m then arch (x / m) else -arch ((x-m)/n)
  have hG : Continuous G := by
    refine Continuous.if_le (arch_cont.comp (by fun_prop)) (arch_cont.comp (by fun_prop)).neg
      continuous_id continuous_const ?_
    intro x hx
    change x = m at hx
    subst hx
    rw [div_self pm.ne',arch_one,sub_self,zero_div,arch_zero]
  have g1 (x : ℝ) (h : x ≤ m) : G x = arch (x / m) := if_pos h
  have g2 (x : ℝ) (h : 0 ≤ x) : G (m+x) = -arch (x/n) := by
    rcases h.eq_or_lt with rfl | h
    · rw [add_zero,g1 _ le_rfl,div_self pm.ne',arch_one,zero_div,arch_zero]
    · change (if _ then _ else _) = _
      rw [if_neg (by linarith),add_sub_cancel_left]
  have closed : G 0 = G ((m+n : ℕ) : ℝ) := by
    rw [g1 0 pm.le,zero_div,arch_zero,Nat.cast_add,g2 _ pn.le,div_self pn.ne',arch_one,neg_neg]
  obtain ⟨γ,hγ⟩ := weave hN G hG closed
  have split (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ ((m+n : ℕ) : ℝ)) :
      (x ≤ m ∧ G x = arch (x/m) ∧ x/m ∈ Icc (0:ℝ) 1) ∨
      ∃ y : ℝ, 0 ≤ y ∧ y ≤ n ∧ x = m+y ∧ G x = -arch (y/n) ∧ y/n ∈ Icc (0:ℝ) 1 := by
    rcases le_total x m with h | h
    · exact Or.inl ⟨h,g1 x h,div_nonneg lo pm.le,(div_le_one pm).mpr h⟩
    · push_cast at hi
      refine Or.inr ⟨x-m,by linarith,by linarith,by ring,?_,
        div_nonneg (by linarith) pn.le,(div_le_one pn).mpr (by linarith)⟩
      rw [← g2 _ (by linarith)]
      congr 1
      ring
  have cross (x y : ℝ) (hx : x / m ∈ Icc (0:ℝ) 1) (hy : y / n ∈ Icc (0:ℝ) 1)
      (e : arch (x/m) = -arch (y/n)) :
      Wrap (x / (m+n : ℕ)) = Wrap ((m+y) / (m+n : ℕ)) := by
    have n0 : ((m+n : ℕ) : ℝ) ≠ 0 := by positivity
    rcases arch_opposite hx hy e with ⟨a,b⟩ | ⟨a,b⟩
    · have hx0 : x = 0 := by simpa [pm.ne'] using a
      have hy0 : y = n := by field_simp at b; linarith
      rw [hx0,hy0,zero_div,show ((m:ℝ)+n)/(m+n : ℕ) = 1 by push_cast at n0 ⊢; exact div_self n0]
      exact p057_l18.1.trans p057_l18.2.2.2.1.symm
    · have hx0 : x = m := by field_simp at a; linarith
      have hy0 : y = 0 := by simpa [pn.ne'] using b
      rw [hx0,hy0,add_zero]
  have inj : Injective γ := by
    intro z w h
    obtain ⟨x,x0,x1,hx⟩ := rim_position hN z
    obtain ⟨y,y0,y1,hy⟩ := rim_position hN w
    obtain rfl := rim_inj hx
    obtain rfl := rim_inj hy
    rw [hγ x x0 x1,hγ y y0 y1] at h
    rcases split x x0 x1 with ⟨a,ex,ix⟩ | ⟨p,p0,p1,rfl,ex,ix⟩ <;>
      rcases split y y0 y1 with ⟨b,ey,iy⟩ | ⟨q,q0,q1,rfl,ey,iy⟩ <;> rw [ex,ey] at h
    · rw [(div_left_inj' pm.ne').mp (arch_inj ix iy h)]
    · exact cross x q ix iy h
    · exact (cross y p iy ix h.symm).symm
    · rw [(div_left_inj' pn.ne').mp (arch_inj ix iy (neg_injective h))]
  have onto : range γ = frontier (closedBall (0:ℂ) 1) := by
    rw [frontier_closedBall _ one_ne_zero]
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨x,x0,x1,hx⟩ := rim_position hN w
      obtain rfl := rim_inj hx
      rw [hγ x x0 x1]
      rcases split x x0 x1 with ⟨a,ex,ix⟩ | ⟨p,p0,p1,rfl,ex,ix⟩ <;> rw [ex]
      · exact arch_norm _
      · rw [norm_neg]; exact arch_norm _
    · intro a
      rcases le_total 0 z.im with b | b
      · obtain ⟨x,hx,rfl⟩ := arch_surj a b
        have h1 : 0 ≤ m*x := mul_nonneg pm.le hx.1
        have h2 : m*x ≤ m := mul_le_of_le_one_right pm.le hx.2
        refine ⟨_,(hγ (m*x) h1 (by push_cast; linarith)).trans ?_⟩
        rw [g1 _ h2,mul_div_cancel_left₀ _ pm.ne']
      · obtain ⟨x,hx,e⟩ := arch_surj (z := -z) (by rwa [norm_neg])
          (by rw [Complex.neg_im]; linarith)
        have h1 : 0 ≤ n*x := mul_nonneg pn.le hx.1
        have h2 : n*x ≤ n := mul_le_of_le_one_right pn.le hx.2
        refine ⟨_,(hγ (m+n*x) (by linarith) (by push_cast; linarith)).trans ?_⟩
        rw [g2 _ h1,mul_div_cancel_left₀ _ pn.ne',e,neg_neg]
  obtain ⟨u,ui,ur,ue⟩ := cell (convex_closedBall (0:ℂ) 1) (isCompact_closedBall _ _)
    (c := 0) (by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos) γ inj onto
  refine ⟨u,ui,ur,fun x lo hi => ?_,fun x lo hi => ?_⟩
  · rw [post,ue,hγ x lo (by push_cast; linarith),g1 x hi]
  · rw [post,ue,hγ _ (by linarith) (by push_cast; linarith),g2 x lo]

lemma side_bounds {m i : ℕ} (hi : i < m) (t : unitInterval) :
    0 ≤ (i:ℝ) + t.val ∧ (i:ℝ) + t.val ≤ m := by
  have : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi
  exact ⟨by linarith [t.property.1,(Nat.cast_nonneg i : (0:ℝ) ≤ i)],by linarith [t.property.2]⟩

/-- Cutting a polygon along a diagonal: the two pieces are polygons, each with one new
last side on the cut, and they meet only there. -/
theorem halves {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ u v : C(D,D), Injective u ∧ Injective v ∧ (∀ z, z ∈ range u ∨ z ∈ range v) ∧
      (∀ x y, u x = v y → ∃ t, x = side (m+1) m t ∧ y = side (n+1) n (unitInterval.symm t)) ∧
      (∀ t, u (side (m+1) m t) = v (side (n+1) n (unitInterval.symm t))) ∧
      (∀ i < m, ∀ t, u (side (m+1) i t) = side (m+n) i t) ∧
      (∀ i < n, ∀ t, v (side (n+1) i t) = side (m+n) (m+i) t) := by
  obtain ⟨E,Ei,Er,E1,E2⟩ := roundCell hm hn
  obtain ⟨a,ai,ar,a1,a2⟩ := domeCell hm one_pos
  obtain ⟨b,bi,br,b1,b2⟩ := domeCell hn one_pos
  have hE : IsClosedEmbedding E := E.continuous.isClosedEmbedding Ei
  let e := hE.isEmbedding.toHomeomorph
  have sub {z : ℂ} (h : z ∈ Dome) : z ∈ range E := Er.superset h.1
  have sub' {z : ℂ} (h : z ∈ Dome) : -z ∈ range E := by
    rw [Er,mem_closedBall_zero_iff,norm_neg]
    exact mem_closedBall_zero_iff.mp h.1
  have ma (x) : a x ∈ Dome := ar ▸ mem_range_self x
  have mb (x) : b x ∈ Dome := br ▸ mem_range_self x
  let u : C(D,D) := ⟨fun x => e.symm ⟨a x,sub (ma x)⟩,by fun_prop⟩
  let v : C(D,D) := ⟨fun x => e.symm ⟨-b x,sub' (mb x)⟩,by fun_prop⟩
  have Eu (x) : E (u x) = a x := congrArg Subtype.val (e.apply_symm_apply ⟨a x,sub (ma x)⟩)
  have Ev (x) : E (v x) = -b x := congrArg Subtype.val (e.apply_symm_apply ⟨-b x,sub' (mb x)⟩)
  have a2' (t : unitInterval) : a (side (m+1) m t) = ((2*t.val-1 : ℝ) : ℂ) := by
    rw [side,a2 t.val t.property.1 (by simpa using t.property.2)]
    norm_num
  have b2' (t : unitInterval) : b (side (n+1) n t) = ((2*t.val-1 : ℝ) : ℂ) := by
    rw [side,b2 t.val t.property.1 (by simpa using t.property.2)]
    norm_num
  have meet (t : unitInterval) :
      a (side (m+1) m t) = -b (side (n+1) n (unitInterval.symm t)) := by
    rw [a2',b2',unitInterval.coe_symm_eq]
    push_cast
    ring
  refine ⟨u,v,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y h
    exact ai (by rw [← Eu,← Eu,h])
  · intro x y h
    exact bi (neg_injective (by rw [← Ev,← Ev,h]))
  · intro z
    have hz : E z ∈ closedBall (0:ℂ) 1 := Er.subset (mem_range_self z)
    rcases le_total 0 (E z).im with h | h
    · obtain ⟨x,hx⟩ : E z ∈ range a := by rw [ar]; exact ⟨hz,h⟩
      exact Or.inl ⟨x,Ei ((Eu x).trans hx)⟩
    · obtain ⟨x,hx⟩ : -E z ∈ range b := by
        rw [br]
        refine ⟨?_,?_⟩
        · rw [mem_closedBall_zero_iff,norm_neg]
          exact mem_closedBall_zero_iff.mp hz
        · change 0 ≤ (-E z).im
          rw [Complex.neg_im]
          linarith
      exact Or.inr ⟨x,Ei ((Ev x).trans (by rw [hx,neg_neg]))⟩
  · intro x y h
    have h' : a x = -b y := by rw [← Eu,← Ev,h]
    have p : 0 ≤ (a x).im := (ma x).2
    have q : 0 ≤ (b y).im := (mb y).2
    have z : (a x).im = 0 := by
      have := congrArg Complex.im h'
      rw [Complex.neg_im] at this
      linarith
    have nr := mem_closedBall_zero_iff.mp (ma x).1
    have real : a x = (((a x).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using z)
    rw [real,Complex.norm_real,Real.norm_eq_abs,abs_le] at nr
    let t : unitInterval := ⟨((a x).re+1)/2,by constructor <;> linarith⟩
    have hx : x = side (m+1) m t := ai (by
      rw [a2',real]
      congr 1
      change _ = 2*(((a x).re+1)/2)-1
      ring)
    refine ⟨t,hx,bi (neg_injective ?_)⟩
    rw [← h',← meet,← hx]
  · intro t
    exact Ei ((Eu _).trans ((meet t).trans (Ev _).symm))
  · intro i hi t
    obtain ⟨lo,up⟩ := side_bounds hi t
    exact Ei ((Eu _).trans ((a1 _ lo up).trans (E1 _ lo up).symm))
  · intro i hi t
    obtain ⟨lo,up⟩ := side_bounds hi t
    apply Ei
    rw [Ev,side,b1 _ lo up,side,Nat.cast_add,add_assoc,E2 _ lo up]

/-- Folding two consecutive sides together along a slit. -/
theorem folding {n : ℕ} (hn : 0 < n) :
    ∃ q : C(D,D), Surjective q ∧
      (∀ x y, q x = q y → x = y ∨ ∃ t,
        (x = side (n+2) n t ∧ y = side (n+2) (n+1) (unitInterval.symm t)) ∨
        (y = side (n+2) n t ∧ x = side (n+2) (n+1) (unitInterval.symm t))) ∧
      (∀ t, q (side (n+2) n t) = q (side (n+2) (n+1) (unitInterval.symm t))) ∧
      (∀ i < n, ∀ t, q (side (n+2) i t) = side n i t) := by
  obtain ⟨a,ai,ar,a1,a2⟩ := domeCell hn two_pos
  have ma (x) : a x ∈ Dome := ar ▸ mem_range_self x
  have pn : (0:ℝ) < n := by positivity
  let q : C(D,D) := ⟨fun x => ⟨a x * a x,by
    have := mem_closedBall_zero_iff.mp (ma x).1
    rw [mem_closedBall_zero_iff,norm_mul]
    nlinarith [norm_nonneg (a x)]⟩,by fun_prop⟩
  have s1 (t : unitInterval) : a (side (n+2) n t) = ((t.val-1 : ℝ) : ℂ) := by
    rw [side,a2 t.val t.property.1 (by norm_num; linarith [t.property.2])]
    norm_num
  have s2 (t : unitInterval) : a (side (n+2) (n+1) t) = (t.val : ℂ) := by
    rw [side,Nat.cast_add,Nat.cast_one,add_assoc,a2 (1+t.val) (by linarith [t.property.1])
      (by norm_num; linarith [t.property.2])]
    congr 1
    push_cast
    ring
  have s3 (t : unitInterval) :
      a (side (n+2) n t) = -a (side (n+2) (n+1) (unitInterval.symm t)) := by
    rw [s1,s2,unitInterval.coe_symm_eq]
    push_cast
    ring
  have flat (x y) (h : a x = -a y) (hr : (a x).re ≤ 0) :
      ∃ t, x = side (n+2) n t ∧ y = side (n+2) (n+1) (unitInterval.symm t) := by
    have p : 0 ≤ (a x).im := (ma x).2
    have q : 0 ≤ (a y).im := (ma y).2
    have z : (a x).im = 0 := by
      have := congrArg Complex.im h
      rw [Complex.neg_im] at this
      linarith
    have nr := mem_closedBall_zero_iff.mp (ma x).1
    have real : a x = (((a x).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using z)
    rw [real,Complex.norm_real,Real.norm_eq_abs,abs_le] at nr
    let t : unitInterval := ⟨(a x).re+1,by constructor <;> linarith⟩
    have hx : x = side (n+2) n t := ai (by
      rw [s1,real]
      congr 1
      change _ = ((a x).re+1)-1
      ring)
    refine ⟨t,hx,ai (neg_injective ?_)⟩
    rw [← h,← s3,← hx]
  refine ⟨q,?_,?_,?_,?_⟩
  · intro w
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_eq_mul_self w.val
    have nz : ‖z‖ ≤ 1 := by
      have := mem_closedBall_zero_iff.mp w.property
      rw [hz,norm_mul] at this
      nlinarith [norm_nonneg z]
    obtain ⟨y,hy,e⟩ : ∃ y ∈ Dome, w.val = y * y := by
      rcases le_total 0 z.im with h | h
      · exact ⟨z,⟨mem_closedBall_zero_iff.mpr nz,h⟩,hz⟩
      · refine ⟨-z,⟨mem_closedBall_zero_iff.mpr (by rwa [norm_neg]),?_⟩,by rw [hz]; ring⟩
        change 0 ≤ (-z).im
        rw [Complex.neg_im]
        linarith
    obtain ⟨x,rfl⟩ := ar.symm ▸ hy
    exact ⟨x,Subtype.ext e.symm⟩
  · intro x y h
    have h' : a x * a x = a y * a y := congrArg (fun z : D => z.val) h
    rcases mul_self_eq_mul_self_iff.mp h' with e | e
    · exact Or.inl (ai e)
    · right
      rcases le_total (a x).re 0 with r | r
      · obtain ⟨t,ht⟩ := flat x y e r
        exact ⟨t,Or.inl ht⟩
      · have e' : a y = -a x := by rw [e,neg_neg]
        obtain ⟨t,ht⟩ := flat y x e' (by rw [e',Complex.neg_re]; linarith)
        exact ⟨t,Or.inr ht⟩
  · intro t
    apply Subtype.ext
    change a _ * a _ = a _ * a _
    rw [s3,neg_mul_neg]
  · intro i hi t
    obtain ⟨lo,up⟩ := side_bounds hi t
    apply Subtype.ext
    change a _ * a _ = _
    rw [side,a1 _ lo up,side,post,arch,Chapter01.rim,← Circle.coe_mul]
    congr 1
    rw [Wrap,p057_l14,← Circle.exp_add]
    congr 1
    ring

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
