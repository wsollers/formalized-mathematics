import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.GaugeRescale

/-! Opening a ball along vertical cuts. A slit grows into a wedge by moving
points sideways; what is left under a graph is stretched back to the ball. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Cuts
open Metric Set
open scoped Topology
noncomputable section

/-- Two sets are homeomorphic when maps of the surrounding spaces restrict to
inverse maps between them. -/
def between {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : X → Y) (g : Y → X) (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    (ab : MapsTo f A B) (ba : MapsTo g B A) (l : ∀ x ∈ A, g (f x) = x)
    (r : ∀ y ∈ B, f (g y) = y) : A ≃ₜ B where
  toFun := ab.restrict
  invFun := ba.restrict
  left_inv x := Subtype.ext (l x x.2)
  right_inv y := Subtype.ext (r y y.2)
  continuous_toFun := hf.mapsToRestrict ab
  continuous_invFun := hg.mapsToRestrict ba

variable {H : Type*} [NormedAddCommGroup H] {ι : Type*}

def cap (y : H) : ℝ := √(1-‖y‖^2)
lemma cap_cont : Continuous (cap (H := H)) := by unfold cap; fun_prop
lemma cap_nonneg (y : H) : 0 ≤ cap y := Real.sqrt_nonneg _
lemma cap_sq {y : H} (h : ‖y‖ ≤ 1) : cap y^2 = 1-‖y‖^2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg y])
lemma cap_pos {y : H} (h : ‖y‖ < 1) : 0 < cap y :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])

variable (H) in
def Round : Set (H × ℝ) := {p | ‖p.1‖^2+p.2^2 ≤ 1}
variable (H) in
def Inner : Set (H × ℝ) := {p | ‖p.1‖^2+p.2^2 < 1}
variable (H) in
def Cyl : Set (H × ℝ) := {p | ‖p.1‖ < 1 ∧ -1 < p.2 ∧ p.2 < 1}

lemma round_iff {p : H × ℝ} : p ∈ Round H ↔ ‖p.1‖ ≤ 1 ∧ -cap p.1 ≤ p.2 ∧ p.2 ≤ cap p.1 := by
  change ‖p.1‖^2+p.2^2 ≤ 1 ↔ _
  constructor
  · intro h
    have a : ‖p.1‖ ≤ 1 := by nlinarith [sq_nonneg p.2,norm_nonneg p.1]
    have s := cap_sq a
    exact ⟨a,abs_le.mp (abs_le_of_sq_le_sq (by linarith) (cap_nonneg _))⟩
  · rintro ⟨a,b,c⟩
    nlinarith [cap_sq a]

lemma inner_iff {p : H × ℝ} : p ∈ Inner H ↔ ‖p.1‖ < 1 ∧ -cap p.1 < p.2 ∧ p.2 < cap p.1 := by
  change ‖p.1‖^2+p.2^2 < 1 ↔ _
  constructor
  · intro h
    have a : ‖p.1‖ < 1 := by nlinarith [sq_nonneg p.2,norm_nonneg p.1]
    have s := cap_sq a.le
    exact ⟨a,abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith) (cap_nonneg _))⟩
  · rintro ⟨a,b,c⟩
    nlinarith [cap_sq a.le]

/-- Vertical coordinates in which the ball is a cylinder. -/
def stretch (p : H × ℝ) : H × ℝ := (p.1,cap p.1 * p.2)
lemma stretch_cont : Continuous (stretch (H := H)) :=
  continuous_fst.prodMk ((cap_cont.comp continuous_fst).mul continuous_snd)

lemma stretch_inj {p q : H × ℝ} (hp : ‖p.1‖ < 1) (h : stretch p = stretch q) : p = q := by
  have a : p.1 = q.1 := (Prod.ext_iff.mp h).1
  have b : cap p.1 * p.2 = cap q.1 * q.2 := (Prod.ext_iff.mp h).2
  rw [← a] at b
  exact Prod.ext a (mul_left_cancel₀ (cap_pos hp).ne' b)

lemma stretch_inner {p : H × ℝ} (hp : ‖p.1‖ < 1) :
    stretch p ∈ Inner H ↔ -1 < p.2 ∧ p.2 < 1 := by
  rw [inner_iff]
  have c := cap_pos hp
  change _ ∧ -cap p.1 < cap p.1*p.2 ∧ cap p.1*p.2 < cap p.1 ↔ _
  constructor
  · rintro ⟨-,a,b⟩
    constructor <;> nlinarith
  · rintro ⟨a,b⟩
    exact ⟨hp,by nlinarith,by nlinarith⟩

def relax (p : H × ℝ) : H × ℝ := (p.1,p.2/cap p.1)
lemma relax_stretch {p : H × ℝ} (hp : ‖p.1‖ < 1) : relax (stretch p) = p :=
  Prod.ext rfl (mul_div_cancel_left₀ _ (cap_pos hp).ne')
lemma stretch_relax {p : H × ℝ} (hp : ‖p.1‖ < 1) : stretch (relax p) = p :=
  Prod.ext rfl (mul_div_cancel₀ _ (cap_pos hp).ne')
lemma relax_cont : ContinuousOn (relax (H := H)) {p | ‖p.1‖ < 1} :=
  continuousOn_fst.prodMk (continuousOn_snd.div (cap_cont.comp continuous_fst).continuousOn
    fun _ hp => (cap_pos hp).ne')

lemma relax_cyl {p : H × ℝ} (hp : p ∈ Inner H) : relax p ∈ Cyl H := by
  have a := (inner_iff.mp hp).1
  exact ⟨a,(stretch_inner (p := relax p) a).mp (by rwa [stretch_relax a])⟩

/-- What lies over a set of cylinder coordinates inside the open ball. -/
def unroll (A : Set (H × ℝ)) : ↥(Cyl H ∩ A) ≃ₜ ↥(Inner H ∩ {p | relax p ∈ A}) :=
  between stretch relax stretch_cont.continuousOn
    (relax_cont.mono fun p hp => (inner_iff.mp hp.1).1)
    (fun p hp => ⟨(stretch_inner hp.1.1).mpr hp.1.2,by
      change relax (stretch p) ∈ A
      rw [relax_stretch hp.1.1]; exact hp.2⟩)
    (fun p hp => ⟨relax_cyl hp.1,hp.2⟩)
    (fun p hp => relax_stretch hp.1.1) fun p hp => stretch_relax (inner_iff.mp hp.1).1

/-- Lower the ceiling of the ball by a positive factor. -/
def squash (k : H → ℝ) (hk : Continuous k) (pos : ∀ y, 0 < k y) : H × ℝ ≃ₜ H × ℝ where
  toFun p := (p.1,(p.2+cap p.1)*k p.1-cap p.1)
  invFun p := (p.1,(p.2+cap p.1)/k p.1-cap p.1)
  left_inv p := Prod.ext rfl (by
    change ((p.2+cap p.1)*k p.1-cap p.1+cap p.1)/k p.1-cap p.1 = p.2
    rw [sub_add_cancel,mul_div_cancel_right₀ _ (pos p.1).ne',add_sub_cancel_right])
  right_inv p := Prod.ext rfl (by
    change ((p.2+cap p.1)/k p.1-cap p.1+cap p.1)*k p.1-cap p.1 = p.2
    rw [sub_add_cancel,div_mul_cancel₀ _ (pos p.1).ne',add_sub_cancel_right])
  continuous_toFun := by
    have c := (cap_cont (H := H)).comp (continuous_fst (Y := ℝ))
    exact continuous_fst.prodMk (((continuous_snd.add c).mul (hk.comp continuous_fst)).sub c)
  continuous_invFun := by
    have c := (cap_cont (H := H)).comp (continuous_fst (Y := ℝ))
    exact continuous_fst.prodMk (((continuous_snd.add c).div (hk.comp continuous_fst)
      fun p => (pos p.1).ne').sub c)

variable {γ : H → ℝ} (hγ : Continuous γ) (low : ∀ y, -1 < γ y)

def ceiling : H × ℝ ≃ₜ H × ℝ :=
  squash (fun y => (γ y+1)/2) (by fun_prop) fun y => by linarith [low y]

theorem ceiling_inner : ceiling hγ low '' Inner H =
    {p | ‖p.1‖ < 1 ∧ -cap p.1 < p.2 ∧ p.2 < cap p.1 * γ p.1} := by
  ext p
  rw [Homeomorph.image_eq_preimage_symm,mem_preimage,inner_iff]
  have k : 0 < (γ p.1+1)/2 := by linarith [low p.1]
  change ‖p.1‖ < 1 ∧ -cap p.1 < (p.2+cap p.1)/((γ p.1+1)/2)-cap p.1 ∧
    (p.2+cap p.1)/((γ p.1+1)/2)-cap p.1 < cap p.1 ↔ _
  refine and_congr_right fun h => and_congr ?_ ?_
  · rw [neg_lt_sub_iff_lt_add,lt_add_iff_pos_right,div_pos_iff_of_pos_right k]
    constructor <;> intro <;> linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ k]
    constructor <;> intro <;> nlinarith

theorem ceiling_round : ceiling hγ low '' Round H =
    {p | ‖p.1‖ ≤ 1 ∧ -cap p.1 ≤ p.2 ∧ p.2 ≤ cap p.1 * γ p.1} := by
  ext p
  rw [Homeomorph.image_eq_preimage_symm,mem_preimage,round_iff]
  have k : 0 < (γ p.1+1)/2 := by linarith [low p.1]
  change ‖p.1‖ ≤ 1 ∧ -cap p.1 ≤ (p.2+cap p.1)/((γ p.1+1)/2)-cap p.1 ∧
    (p.2+cap p.1)/((γ p.1+1)/2)-cap p.1 ≤ cap p.1 ↔ _
  refine and_congr_right fun h => and_congr ?_ ?_
  · rw [le_sub_iff_add_le,neg_add_cancel,le_div_iff₀ k,zero_mul]
    constructor <;> intro <;> linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ k]
    constructor <;> intro <;> nlinarith

section Push
variable [NormedSpace ℝ H]

/-- Widths of the removed parts, level by level. -/
structure Widths (b : ι → ℝ) (W : ℝ) (ω : ι → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (ω i)
  nonneg : ∀ i t, 0 ≤ ω i t
  small : ∀ i t, t < 1 → ω i t < W
  start : ∀ i t, t ≤ b i → ω i t = 0

/-- Everything off the removed parts, which begin at the levels `b`. -/
def Out (q : ι → H) (b : ι → ℝ) (ω : ι → ℝ → ℝ) : Set (H × ℝ) :=
  {p | ∀ i, p.2 < b i ∨ ω i p.2 < ‖p.1-q i‖}

variable (q : ι → H) (b : ι → ℝ) (W : ℝ) (ω ω' : ι → ℝ → ℝ)

def nudge (i : ι) (p : H × ℝ) : H :=
  ((ω' i p.2-ω i p.2)*max (W-‖p.1-q i‖) 0/(W-ω i p.2)*‖p.1-q i‖⁻¹) • (p.1-q i)
variable [Fintype ι]
def push (p : H × ℝ) : H × ℝ := (p.1+∑ i, nudge q W ω ω' i p,p.2)

variable {q b W ω ω'}
variable (wide : Widths b W ω) (wide' : Widths b W ω')
  (apart : ∀ i j, i ≠ j → 2*W ≤ dist (q i) (q j))

omit [Fintype ι] in
lemma nudge_far {i : ι} {p : H × ℝ} (h : W ≤ ‖p.1-q i‖) : nudge q W ω ω' i p = 0 := by
  rw [nudge,max_eq_right (by linarith),mul_zero,zero_div,zero_mul,zero_smul]

omit [Fintype ι] in
include wide wide' in
lemma nudge_low {i : ι} {p : H × ℝ} (h : p.2 ≤ b i) : nudge q W ω ω' i p = 0 := by
  rw [nudge,wide.start i _ h,wide'.start i _ h,sub_self,zero_mul,zero_div,zero_mul,zero_smul]

omit [Fintype ι] [NormedSpace ℝ H] in
include apart in
lemma others {i j : ι} (ij : i ≠ j) {y : H} (h : ‖y-q i‖ < W) : W ≤ ‖y-q j‖ := by
  have := dist_triangle_left (q i) (q j) y
  rw [dist_eq_norm y,dist_eq_norm y] at this
  linarith [apart i j ij]

/-- New distance from the axis. -/
def moved (W a c s : ℝ) : ℝ := s+(c-a)*(W-s)/(W-a)
lemma moved_gt {W a c s : ℝ} (ha : a < W) (hc : c < W) (hs : a < s) : c < moved W a c s := by
  have e : moved W a c s-c = (s-a)*(W-c)/(W-a) := by
    unfold moved; field_simp [sub_ne_zero.mpr ha.ne']; ring
  have : 0 < moved W a c s-c := by
    rw [e]; exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith
lemma moved_gap {W a c s : ℝ} (ha : a < W) : W-moved W a c s = (W-s)*(W-c)/(W-a) := by
  unfold moved; field_simp [sub_ne_zero.mpr ha.ne']; ring
lemma moved_lt {W a c s : ℝ} (ha : a < W) (hc : c < W) (hs : s < W) : moved W a c s < W := by
  have : 0 < W-moved W a c s := by
    rw [moved_gap ha]; exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith
lemma moved_back {W a c s : ℝ} (ha : a < W) (hc : c < W) :
    moved W c a (moved W a c s) = s := by
  have h := moved_gap (c := c) (s := s) ha
  rw [moved,h]
  unfold moved
  have := sub_ne_zero.mpr ha.ne'
  have := sub_ne_zero.mpr hc.ne'
  field_simp
  ring

include wide apart in
/-- Either nothing happens, or the distance from one axis changes. -/
lemma push_cases {p : H × ℝ} (top : p.2 < 1) (hp : p ∈ Out q b ω) :
    (∀ i, p.2 < b i ∨ W ≤ ‖p.1-q i‖) ∨
    ∃ i, b i ≤ p.2 ∧ ω i p.2 < ‖p.1-q i‖ ∧ ‖p.1-q i‖ < W ∧
      (push q W ω ω' p).1-q i =
        (moved W (ω i p.2) (ω' i p.2) ‖p.1-q i‖*‖p.1-q i‖⁻¹) • (p.1-q i) := by
  by_cases h : ∀ i, p.2 < b i ∨ W ≤ ‖p.1-q i‖
  · exact .inl h
  push Not at h
  obtain ⟨i,hb,hW⟩ := h
  have hω := (hp i).resolve_left hb.not_gt
  refine .inr ⟨i,hb,hω,hW,?_⟩
  have s0 : ‖p.1-q i‖ ≠ 0 := ((wide.nonneg i p.2).trans_lt hω).ne'
  have a0 := sub_ne_zero.mpr (wide.small i p.2 top).ne'
  rw [push,Finset.sum_eq_single i (fun j _ ji => nudge_far (others apart ji.symm hW))
    fun h => (h (Finset.mem_univ i)).elim]
  change p.1+nudge q W ω ω' i p-q i = _
  rw [add_sub_right_comm,nudge,max_eq_left (by linarith),moved]
  nth_rw 1 [← one_smul ℝ (p.1-q i)]
  rw [← add_smul]
  congr 1
  field_simp

lemma push_still (wide : Widths b W ω) (wide' : Widths b W ω') {p : H × ℝ}
    (h : ∀ i, p.2 < b i ∨ W ≤ ‖p.1-q i‖) : push q W ω ω' p = p := by
  refine Prod.ext ?_ rfl
  change p.1+_ = p.1
  rw [Finset.sum_eq_zero,add_zero]
  exact fun i _ => (h i).elim (fun a => nudge_low wide wide' a.le) nudge_far

include wide wide' apart in
lemma push_out {p : H × ℝ} (top : p.2 < 1) (hp : p ∈ Out q b ω) :
    push q W ω ω' p ∈ Out q b ω' ∧ push q W ω' ω (push q W ω ω' p) = p ∧
      ((∀ i, ‖q i‖+W < 1) → ‖p.1‖ < 1 → ‖(push q W ω ω' p).1‖ < 1) := by
  rcases push_cases wide apart top hp with h | ⟨i,hb,hω,hW,e⟩
  · rw [push_still wide wide' h,push_still wide' wide h]
    exact ⟨fun i => (h i).imp_right (wide'.small i p.2 top).trans_le,rfl,fun _ a => a⟩
  · have ha := wide.small i p.2 top
    have hc := wide'.small i p.2 top
    have s0 : 0 < ‖p.1-q i‖ := (wide.nonneg i p.2).trans_lt hω
    have big := moved_gt ha hc hω
    have less := moved_lt ha hc hW
    have pos := (wide'.nonneg i p.2).trans_lt big
    set φ := moved W (ω i p.2) (ω' i p.2) ‖p.1-q i‖ with hφ
    have n : ‖(push q W ω ω' p).1-q i‖ = φ := by
      rw [e,norm_smul,norm_mul,norm_inv,norm_norm,Real.norm_of_nonneg pos.le,
        inv_mul_cancel_right₀ s0.ne']
    have new : push q W ω ω' p ∈ Out q b ω' := by
      intro j
      by_cases ij : i = j
      · subst j; right; rw [n]; exact big
      · right
        exact (wide'.small j p.2 top).trans_le (others apart ij (by rw [n]; exact less))
    refine ⟨new,?_,fun inside _ => ?_⟩
    · refine Prod.ext ?_ rfl
      rcases push_cases wide' apart (p := push q W ω ω' p) top new with h | ⟨j,-,-,hj,f⟩
      · exfalso
        rcases h i with a | a
        · exact hb.not_gt a
        · rw [n] at a; exact a.not_gt less
      · obtain rfl : i = j := by
          by_contra ij
          exact (others apart ij (n.trans_lt less)).not_gt hj
        have g : (push q W ω' ω (push q W ω ω' p)).1-q i = p.1-q i := by
          rw [f,n]
          change (moved W (ω' i p.2) (ω i p.2) φ*φ⁻¹) • _ = _
          rw [hφ,moved_back ha hc,← hφ,e,smul_smul]
          have : ‖p.1-q i‖*φ⁻¹*(φ*‖p.1-q i‖⁻¹) = 1 := by
            have := pos.ne'
            have := s0.ne'
            field_simp
          rw [this,one_smul]
        exact sub_left_injective g
    · have := norm_add_le ((push q W ω ω' p).1-q i) (q i)
      rw [sub_add_cancel,n] at this
      linarith [inside i]

include wide wide' in
lemma push_cont : ContinuousOn (push q W ω ω') ({p | p.2 < 1} ∩ Out q b ω) := by
  refine (continuousOn_fst.add (continuousOn_finsetSum _ fun i _ => ?_)).prodMk continuousOn_snd
  rintro p ⟨top,hp⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases hp i with h | h
  · have : nudge q W ω ω' i =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const h] with r hr
      exact nudge_low wide wide' hr.le
    exact continuousAt_const.congr this.symm
  · have s0 : ‖p.1-q i‖ ≠ 0 := ((wide.nonneg i p.2).trans_lt h).ne'
    have a0 : W-ω i p.2 ≠ 0 := sub_ne_zero.mpr (wide.small i p.2 top).ne'
    have z : Continuous fun r : H × ℝ => r.1-q i := by fun_prop
    have c := (wide.cont i).comp (continuous_snd (X := H))
    have c' := (wide'.cont i).comp (continuous_snd (X := H))
    refine ContinuousAt.smul (ContinuousAt.mul (ContinuousAt.div ?_ ?_ a0) ?_) z.continuousAt
    · exact ((c'.sub c).mul ((continuous_const.sub z.norm).max continuous_const)).continuousAt
    · exact (continuous_const.sub c).continuousAt
    · exact z.norm.continuousAt.inv₀ s0

include apart in
/-- Cuts of different widths leave homeomorphic parts of the cylinder. -/
def widen (wide : Widths b W ω) (wide' : Widths b W ω') (inside : ∀ i, ‖q i‖+W < 1) :
    ↥(Cyl H ∩ Out q b ω) ≃ₜ ↥(Cyl H ∩ Out q b ω') :=
  between (push q W ω ω') (push q W ω' ω)
    ((push_cont wide wide').mono fun _ h => ⟨h.1.2.2,h.2⟩)
    ((push_cont wide' wide).mono fun _ h => ⟨h.1.2.2,h.2⟩)
    (fun _ h => ⟨⟨(push_out wide wide' apart h.1.2.2 h.2).2.2 inside h.1.1,h.1.2⟩,
      (push_out wide wide' apart h.1.2.2 h.2).1⟩)
    (fun _ h => ⟨⟨(push_out wide' wide apart h.1.2.2 h.2).2.2 inside h.1.1,h.1.2⟩,
      (push_out wide' wide apart h.1.2.2 h.2).1⟩)
    (fun _ h => (push_out wide wide' apart h.1.2.2 h.2).2.1)
    fun _ h => (push_out wide' wide apart h.1.2.2 h.2).2.1

end Push
end
end Kinsey.TopologyOfSurfaces.Chapter11.Cuts
