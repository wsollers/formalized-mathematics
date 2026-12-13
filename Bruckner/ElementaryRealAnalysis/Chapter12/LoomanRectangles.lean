import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.LeftRight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rectangle localization argument for the sufficiency assertion on PDF 716.
For a subadditive excess, trim a positive rectangle until *every* edge meets
the exceptional set. A bound quadratic in the longer side suffices: if the
trimmed rectangle is thin, bisect the long side and repeat. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12.Looman

open Filter Set
open scoped Topology

abbrev Charge := ℝ → ℝ → ℝ → ℝ → ℝ

def Sound (P : Charge) (x y : ℝ) : Prop :=
  ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ V, ∀ d ∈ V, a ≤ b → c ≤ d → P a b c d ≤ 0

theorem sound_open (P : Charge) : IsOpen {p : ℝ × ℝ | Sound P p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ ⟨U, V, hu, hv, hx, hy, h⟩
  exact mem_of_superset (prod_mem_nhds (hu.mem_nhds hx) (hv.mem_nhds hy))
    fun _ hp => ⟨U, V, hu, hv, hp.1, hp.2, h⟩

structure Splits (P : Charge) : Prop where
  hor : ∀ a b c d t, P a b c d ≤ P a t c d + P t b c d
  ver : ∀ a b c d t, P a b c d ≤ P a b c t + P a b t d
  flatX : ∀ a c d, P a a c d = 0
  flatY : ∀ a b c, P a b c c = 0
  cont : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => P p.1.1 p.1.2 p.2.1 p.2.2)

variable {P : Charge} {a b c d : ℝ}

private theorem chain {R : ℝ → ℝ → Prop} (hab : a ≤ b)
    (ht : ∀ x y z, R x y → R y z → R x z)
    (hl : ∀ x ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, p ≤ q → R p q) :
    R a b := by
  choose U ho hu hr using (fun x : Icc a b => hl x x.property)
  let W (x : Icc a b) := (Subtype.val : Icc a b → ℝ) ⁻¹' U x
  have hw : ∀ x, IsOpen (W x) := fun x => (ho x).preimage continuous_subtype_val
  have hc : univ ⊆ ⋃ x, W x := fun x _ => mem_iUnion.mpr ⟨x, hu x⟩
  obtain ⟨t, h₀, hm, ⟨m, hend⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hw hc
  have h (n : ℕ) : R a (t n) := by
    induction n with
    | zero =>
      rw [h₀]
      let x : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
      exact hr x a (hu x) a (hu x) le_rfl
    | succ n ih =>
      obtain ⟨i, hi⟩ := hsub n
      have hn := hm (Nat.le_succ n)
      exact ht _ _ _ ih (hr i (t n) (hi (left_mem_Icc.mpr hn)) (t (n+1))
        (hi (right_mem_Icc.mpr hn)) hn)
  simpa only [hend m le_rfl] using h m

/-- If one edge is entirely regular, a thin strip around it has nonpositive excess. -/
private theorem strip (h : Splits P) (hcd : c ≤ d)
    (hl : ∀ y ∈ Icc c d, Sound P a y) :
    ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ ∀ s ∈ U, ∀ t ∈ U, s ≤ t → P s t c d ≤ 0 := by
  apply chain (R := fun y z => ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧
    ∀ s ∈ U, ∀ t ∈ U, s ≤ t → P s t y z ≤ 0) hcd
  · rintro x y z ⟨U, hu, ha, h₁⟩ ⟨V, hv, hb, h₂⟩
    refine ⟨U ∩ V, hu.inter hv, ⟨ha, hb⟩, ?_⟩
    intro s hs t ht hst
    exact (h.ver s t x z y).trans (add_nonpos (h₁ s hs.1 t ht.1 hst) (h₂ s hs.2 t ht.2 hst))
  · intro y hy
    obtain ⟨U, V, hu, hv, ha, hy', h'⟩ := hl y hy
    exact ⟨V, hv, hy', fun p hp q hq hpq =>
      ⟨U, hu, ha, fun s hs t ht hst => h' s hs t ht p hp q hq hst hpq⟩⟩

private theorem contactsX (h : Splits P) (hab : a < b) (hcd : c ≤ d)
    (hmin : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P a b c d ≤ P s t c d → b - a ≤ t - s) :
    (∃ y ∈ Icc c d, ¬ Sound P a y) ∧ (∃ y ∈ Icc c d, ¬ Sound P b y) := by
  constructor
  · by_contra! hn
    obtain ⟨U, ho, ha, hu⟩ := strip h hcd hn
    obtain ⟨s, has, hs, hsb⟩ : ∃ s, a < s ∧ s ∈ U ∧ s < b :=
      Eventually.exists_gt (inter_mem (ho.mem_nhds ha) (Iio_mem_nhds hab))
    have he := hmin s b has.le hsb.le le_rfl
      ((h.hor a b c d s).trans (add_le_of_nonpos_left (hu a ha s hs has.le)))
    linarith
  · by_contra! hn
    obtain ⟨U, ho, hb, hu⟩ := strip h hcd hn
    obtain ⟨t, htb, ht, hat⟩ : ∃ t, t < b ∧ t ∈ U ∧ a < t :=
      Eventually.exists_lt (inter_mem (ho.mem_nhds hb) (Ioi_mem_nhds hab))
    have he := hmin a t le_rfl hat.le htb.le
      ((h.hor a b c d t).trans (add_le_of_nonpos_right (hu t ht b hb htb.le)))
    linarith

def Contact (P : Charge) (a b c d : ℝ) : Prop :=
  (∃ y ∈ Icc c d, ¬ Sound P a y) ∧ (∃ y ∈ Icc c d, ¬ Sound P b y) ∧
  (∃ x ∈ Icc a b, ¬ Sound P x c) ∧ (∃ x ∈ Icc a b, ¬ Sound P x d)

private theorem contacts (h : Splits P) (hab : a < b) (hcd : c < d)
    (hm : ∀ s t u v, a ≤ s → s ≤ t → t ≤ b → c ≤ u → u ≤ v → v ≤ d →
      P a b c d ≤ P s t u v → b - a + (d - c) ≤ t - s + (v - u)) :
    Contact P a b c d := by
  have hx := contactsX h hab hcd.le fun s t hs hst ht he =>
    le_of_add_le_add_right (hm s t c d hs hst ht le_rfl hcd.le le_rfl he)
  let Q : Charge := fun u v s t => P s t u v
  have hq : Splits Q :=
    ⟨fun u v s t => h.ver s t u v, fun u v s t => h.hor s t u v,
      fun u s t => h.flatY s t u, fun u v s => h.flatX s u v,
      h.cont.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => (p.2, p.1))
        from continuous_snd.prodMk continuous_fst)⟩
  have hy := contactsX (P := Q) hq hcd hab.le fun u v hu huv hv he =>
    le_of_add_le_add_left (hm a b u v le_rfl hab.le le_rfl hu huv hv he)
  have flip {x y : ℝ} (hs : Sound P x y) : Sound Q y x := by
    obtain ⟨U, V, hu, hv, hx', hy', he⟩ := hs
    exact ⟨V, U, hv, hu, hy', hx', fun u hu' v hv' s hs t ht huv hst =>
      he s hs t ht u hu' v hv' hst huv⟩
  obtain ⟨⟨x, hx', hn⟩, ⟨y, hy', hn'⟩⟩ := hy
  exact ⟨hx.1, hx.2, ⟨x, hx', fun hs => hn (flip hs)⟩, ⟨y, hy', fun hs => hn' (flip hs)⟩⟩

/-- Minimize the perimeter subject to keeping at least the original excess. -/
theorem trim (h : Splits P) (hab : a ≤ b) (hcd : c ≤ d) (hp : 0 < P a b c d) :
    ∃ s t u v, a ≤ s ∧ s < t ∧ t ≤ b ∧ c ≤ u ∧ u < v ∧ v ≤ d ∧
      P a b c d ≤ P s t u v ∧ Contact P s t u v := by
  let K : Set ((ℝ × ℝ) × ℝ × ℝ) :=
    (((Icc a b ×ˢ Icc a b) ×ˢ (Icc c d ×ˢ Icc c d)) ∩
      {p | p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2}) ∩ {p | P a b c d ≤ P p.1.1 p.1.2 p.2.1 p.2.2}
  have hk : IsCompact K := by
    have hk₁ : IsCompact ((Icc a b ×ˢ Icc a b) ×ˢ (Icc c d ×ˢ Icc c d)) :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    have hk₂ : IsClosed {p : (ℝ × ℝ) × ℝ × ℝ | p.1.1 ≤ p.1.2 ∧ p.2.1 ≤ p.2.2} := by
      rw [setOf_and]
      exact (isClosed_le (continuous_fst.fst) (continuous_fst.snd)).inter
        (isClosed_le (continuous_snd.fst) (continuous_snd.snd))
    exact (hk₁.inter_right hk₂).inter_right
      (isClosed_le (continuous_const (y := P a b c d)) h.cont)
  have mem {s t u v : ℝ} (ha : a ≤ s) (hst : s ≤ t) (hb : t ≤ b)
      (hc : c ≤ u) (huv : u ≤ v) (hd : v ≤ d) (he : P a b c d ≤ P s t u v) :
      ((s, t), (u, v)) ∈ K :=
    ⟨⟨⟨⟨⟨ha, hst.trans hb⟩, ⟨ha.trans hst, hb⟩⟩,
       ⟨⟨hc, huv.trans hd⟩, ⟨hc.trans huv, hd⟩⟩⟩, hst, huv⟩, he⟩
  obtain ⟨⟨⟨s,t⟩,⟨u,v⟩⟩, hm, hmin⟩ :=
    hk.exists_isMinOn ⟨_, mem le_rfl hab le_rfl le_rfl hcd le_rfl le_rfl⟩
      (f := fun p => p.1.2 - p.1.1 + (p.2.2 - p.2.1)) (by fun_prop)
  have ha : a ≤ s := hm.1.1.1.1.1
  have hb : t ≤ b := hm.1.1.1.2.2
  have hc : c ≤ u := hm.1.1.2.1.1
  have hd : v ≤ d := hm.1.1.2.2.2
  have he : P a b c d ≤ P s t u v := hm.2
  have hst : s < t := lt_of_le_of_ne hm.1.2.1 fun eq => by
    subst t
    rw [h.flatX] at he
    exact hp.not_ge he
  have huv : u < v := lt_of_le_of_ne hm.1.2.2 fun eq => by
    subst v
    rw [h.flatY] at he
    exact hp.not_ge he
  refine ⟨s,t,u,v,ha,hst,hb,hc,huv,hd,he,contacts h hst huv ?_⟩
  intro i j k l hi hij hj hk' hkl hl he'
  exact isMinOn_iff.mp hmin ((i,j),(k,l))
    (mem (ha.trans hi) hij (hj.trans hb) (hc.trans hk') hkl (hl.trans hd) (he.trans he'))

def Inside (X Y : Set ℝ) (a b c d : ℝ) : Prop := Icc a b ⊆ X ∧ Icc c d ⊆ Y

theorem Inside.sub {X Y : Set ℝ} (h : Inside X Y a b c d) {s t u v : ℝ}
    (ha : a ≤ s) (hb : t ≤ b) (hc : c ≤ u) (hd : v ≤ d) : Inside X Y s t u v :=
  ⟨(Icc_subset_Icc ha hb).trans h.1, (Icc_subset_Icc hc hd).trans h.2⟩

private theorem bisect (h : Splits P) {X Y : Set ℝ} {K : ℝ}
    (hl : ∀ a b c d, a ≤ b → c ≤ d → Inside X Y a b c d →
      P a b c d ≤ K * max (b-a) (d-c) ^ 2)
    (hab : a < b) (hcd : c < d) (hi : Inside X Y a b c d)
    (hthin : 2 * (d-c) ≤ b-a ∨ 2 * (b-a) ≤ d-c) :
    P a b c d ≤ K / 2 * max (b-a) (d-c) ^ 2 := by
  rcases hthin with hx | hy
  · let m := (a+b)/2
    have h₁ : a ≤ m := by dsimp [m]; linarith
    have h₂ : m ≤ b := by dsimp [m]; linarith
    refine (h.hor a b c d m).trans ((add_le_add
      (hl a m c d h₁ hcd.le (hi.sub le_rfl h₂ le_rfl le_rfl))
      (hl m b c d h₂ hcd.le (hi.sub h₁ le_rfl le_rfl le_rfl))).trans ?_)
    rw [max_eq_left (show d-c ≤ m-a by dsimp [m]; linarith),
      max_eq_left (show d-c ≤ b-m by dsimp [m]; linarith),
      max_eq_left (show d-c ≤ b-a by linarith)]
    dsimp [m]
    exact le_of_eq (by ring)
  · let m := (c+d)/2
    have h₁ : c ≤ m := by dsimp [m]; linarith
    have h₂ : m ≤ d := by dsimp [m]; linarith
    refine (h.ver a b c d m).trans ((add_le_add
      (hl a b c m hab.le h₁ (hi.sub le_rfl le_rfl le_rfl h₂))
      (hl a b m d hab.le h₂ (hi.sub le_rfl le_rfl h₁ le_rfl))).trans ?_)
    rw [max_eq_right (show m-c ≥ b-a by dsimp [m]; linarith),
      max_eq_right (show d-m ≥ b-a by dsimp [m]; linarith),
      max_eq_right (show d-c ≥ b-a by linarith)]
    dsimp [m]
    exact le_of_eq (by ring)

/-- A positive trimmed rectangle would have to be thin. Each bisection then
halves the valid uniform quadratic bound on all subrectangles. -/
theorem eliminate (h : Splits P) {X Y : Set ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hcontact : ∀ a b c d, a < b → c < d → Inside X Y a b c d → Contact P a b c d →
      0 < P a b c d → P a b c d ≤ K * max (b-a) (d-c) ^ 2 ∧
        (2 * (d-c) ≤ b-a ∨ 2 * (b-a) ≤ d-c))
    (hab : a ≤ b) (hcd : c ≤ d) (hi : Inside X Y a b c d) : P a b c d ≤ 0 := by
  have bound (n : ℕ) : ∀ s t u v, s ≤ t → u ≤ v → Inside X Y s t u v →
      P s t u v ≤ (1/2 : ℝ)^n * K * max (t-s) (v-u) ^ 2 := by
    induction n with
    | zero =>
      intro s t u v hst huv hin
      rw [pow_zero, one_mul]
      by_cases hp : 0 < P s t u v
      · obtain ⟨i,j,k,l,hs,hij,ht,hu,hkl,hv,he,htouch⟩ := trim h hst huv hp
        refine he.trans ((hcontact i j k l hij hkl (hin.sub hs ht hu hv) htouch
          (hp.trans_le he)).1.trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          ((sub_nonneg.mpr hij.le).trans (le_max_left _ _))
          (max_le_max (sub_le_sub ht hs) (sub_le_sub hv hu)) 2) hk
      · exact (not_lt.mp hp).trans (by positivity)
    | succ n ih =>
      intro s t u v hst huv hin
      by_cases hp : 0 < P s t u v
      · obtain ⟨i,j,k,l,hs,hij,ht,hu,hkl,hv,he,htouch⟩ := trim h hst huv hp
        have hi' := hin.sub hs ht hu hv
        have thin := (hcontact i j k l hij hkl hi' htouch (hp.trans_le he)).2
        rw [show (1/2 : ℝ)^(n+1) * K = (1/2 : ℝ)^n * K / 2 by rw [pow_succ]; ring]
        refine he.trans ((bisect h ih hij hkl hi' thin).trans ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          ((sub_nonneg.mpr hij.le).trans (le_max_left _ _))
          (max_le_max (sub_le_sub ht hs) (sub_le_sub hv hu)) 2) (by positivity)
      · exact (not_lt.mp hp).trans (by positivity)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_const K).mul_const (max (b-a) (d-c) ^ 2)
  simpa only [zero_mul] using ge_of_tendsto' ht (fun n => bound n a b c d hab hcd hi)

end Bruckner.ElementaryRealAnalysis.Chapter12.Looman
