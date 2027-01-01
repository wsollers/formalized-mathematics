import Kinsey.TopologyOfSurfaces.Chapter10.Crossings
import Kinsey.TopologyOfSurfaces.Chapter10.Jordan

/-!
The number of crossings of a closed polygon by a ray, modulo two, does not
depend on the ray. Two rays from one point bound a sector, and an edge crosses
the two rays an odd number of times exactly when it leads into or out of the
sector; around a closed polygon the entries and exits cancel.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Complex Topology
open scoped Classical
noncomputable section
namespace Rays

def cross (d x : ℂ) : ℝ := d.re*x.im - d.im*x.re

/-- The ray from the origin in direction `d` meets the edge from `a` to `b`. -/
def Hit (d a b : ℂ) : Prop := ∃ s : ℝ, 0 < s ∧ (s:ℂ)*d ∈ segment ℝ a b

lemma cross_mix (d a b : ℂ) (t u : ℝ) :
    cross d (t • a + u • b) = t*cross d a + u*cross d b := by
  simp [cross]; ring

/-- The point where the line through the origin meets the edge. -/
lemma mix_point {d a b : ℂ} (h : cross d b - cross d a ≠ 0) :
    (cross d b/(cross d b - cross d a)) • a + (-cross d a/(cross d b - cross d a)) • b =
      ((cross a b/(cross d b - cross d a) : ℝ):ℂ)*d := by
  apply Complex.ext
  · simp only [add_re,real_smul,re_ofReal_mul]
    field_simp
    simp only [cross]; ring
  · simp only [add_im,real_smul,im_ofReal_mul]
    field_simp
    simp only [cross]; ring

lemma mix_mem {d a b : ℂ} (h : cross d a < 0 ∧ 0 < cross d b ∨ cross d b < 0 ∧ 0 < cross d a) :
    ((cross a b/(cross d b - cross d a) : ℝ):ℂ)*d ∈ segment ℝ a b := by
  have ne : cross d b - cross d a ≠ 0 := by rcases h with h|h <;> intro e <;> linarith
  rw [← mix_point ne]
  refine ⟨_,_,?_,?_,?_,rfl⟩
  · rcases h with h|h
    · exact div_nonneg h.2.le (by linarith)
    · exact div_nonneg_of_nonpos h.1.le (by linarith)
  · rcases h with h|h
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · field_simp; ring

lemma hit_iff {d a b : ℂ} (ha : cross d a ≠ 0) (hb : cross d b ≠ 0) :
    Hit d a b ↔ (0 < cross a b ∧ cross d a < 0 ∧ 0 < cross d b) ∨
      (cross a b < 0 ∧ cross d b < 0 ∧ 0 < cross d a) := by
  constructor
  · rintro ⟨s,hs,t,u,ht,hu,sum,e⟩
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [add_re,add_im,real_smul,re_ofReal_mul,im_ofReal_mul] at e1 e2
    have zero : t*cross d a + u*cross d b = 0 := by
      simp only [cross]; linear_combination d.re*e2 - d.im*e1
    have area : u*cross a b = -s*cross d a := by
      simp only [cross]; linear_combination a.re*e2 - a.im*e1
    have tp : 0 < t := lt_of_le_of_ne ht fun h => by
      subst h; have : u = 1 := by linarith
      subst this; exact hb (by linarith)
    have up : 0 < u := lt_of_le_of_ne hu fun h => by
      subst h; have : t = 1 := by linarith
      subst this; exact ha (by linarith)
    rcases lt_or_gt_of_ne ha with h|h
    · left
      refine ⟨?_,h,?_⟩
      · exact pos_of_mul_pos_right (a := u) (by rw [area]; nlinarith) up.le
      · exact pos_of_mul_pos_right (a := u) (by nlinarith) up.le
    · right
      refine ⟨?_,?_,h⟩
      · by_contra! k; nlinarith [mul_nonneg up.le k,mul_pos hs h]
      · by_contra! k; nlinarith [mul_nonneg up.le k,mul_pos tp h]
  · intro h
    refine ⟨cross a b/(cross d b - cross d a),?_,?_⟩
    · rcases h with h|h
      · exact div_pos h.1 (by linarith)
      · exact div_pos_of_neg_of_neg h.1 (by linarith)
    · exact mix_mem (by rcases h with h|h
                        · exact .inl h.2
                        · exact .inr h.2)

/-- An edge in line with the origin but avoiding it stays on one side of every ray. -/
lemma same_side {d a b : ℂ} (off : (0:ℂ) ∉ segment ℝ a b) (flat : cross a b = 0)
    (ha : cross d a ≠ 0) (hb : cross d b ≠ 0) : 0 < cross d a ↔ 0 < cross d b := by
  by_contra h
  apply off
  have := mix_mem (d := d) (a := a) (b := b) (by
    rcases lt_or_gt_of_ne ha with p|p <;> rcases lt_or_gt_of_ne hb with q|q
    · exact (h ⟨fun k => (lt_asymm k p).elim,fun k => (lt_asymm k q).elim⟩).elim
    · exact .inl ⟨p,q⟩
    · exact .inr ⟨q,p⟩
    · exact (h ⟨fun _ => q,fun _ => p⟩).elim)
  rwa [flat,zero_div,ofReal_zero,zero_mul] at this

def bit (p : Prop) : ZMod 2 := if p then 1 else 0

private lemma sector_pos {d e a b : ℂ} (turn : 0 ≤ cross d e) (area : 0 < cross a b)
    (da : cross d a ≠ 0) (db : cross d b ≠ 0) (ea : cross e a ≠ 0) (eb : cross e b ≠ 0) :
    bit (Hit d a b) + bit (Hit e a b) =
      bit (0 < cross d a ∧ cross e a < 0) + bit (0 < cross d b ∧ cross e b < 0) := by
  rw [hit_iff da db,hit_iff ea eb]
  have rel : cross d a*cross e b - cross e a*cross d b = cross a b*cross d e := by
    simp only [cross]; ring
  have big : 0 ≤ cross d a*cross e b - cross e a*cross d b := by rw [rel]; positivity
  rcases lt_or_gt_of_ne da with p|p <;> rcases lt_or_gt_of_ne db with q|q <;>
    rcases lt_or_gt_of_ne ea with r|r <;> rcases lt_or_gt_of_ne eb with s|s <;>
    first
    | (exfalso; nlinarith [mul_pos_of_neg_of_neg r q,mul_neg_of_neg_of_pos p s])
    | (exfalso; nlinarith [mul_pos r q,mul_neg_of_neg_of_pos p s])
    | (exfalso; nlinarith [mul_pos_of_neg_of_neg r q,mul_neg_of_pos_of_neg p s])
    | (exfalso; nlinarith [mul_pos r q,mul_neg_of_pos_of_neg p s])
    | (simp [bit,p,q,r,s,area,p.not_gt,q.not_gt,r.not_gt,s.not_gt,area.not_gt]; try decide)

private lemma hit_symm {d a b : ℂ} : Hit d a b ↔ Hit d b a := by
  unfold Hit; rw [segment_symm]

/-- One edge meets two rays an odd number of times exactly when it has one end in
the sector between them. -/
lemma sector {d e a b : ℂ} (off : (0:ℂ) ∉ segment ℝ a b) (turn : 0 ≤ cross d e)
    (da : cross d a ≠ 0) (db : cross d b ≠ 0) (ea : cross e a ≠ 0) (eb : cross e b ≠ 0) :
    bit (Hit d a b) + bit (Hit e a b) =
      bit (0 < cross d a ∧ cross e a < 0) + bit (0 < cross d b ∧ cross e b < 0) := by
  rcases lt_trichotomy (cross a b) 0 with h|h|h
  · rw [hit_symm,hit_symm (d := e),add_comm (bit (_ ∧ _))]
    exact sector_pos turn (by have : cross b a = -cross a b := by simp only [cross]; ring
                              linarith) db da eb ea
  · have neg (c : ℂ) (ca : cross c a ≠ 0) (cb : cross c b ≠ 0) : ¬ Hit c a b := by
      rw [hit_iff ca cb,h]; simp
    have s := same_side off h da db
    have t := same_side off h ea eb
    have t' : cross e a < 0 ↔ cross e b < 0 := by
      rw [← not_le,← not_le,le_iff_lt_or_eq,le_iff_lt_or_eq,t]
      simp [ea.symm,eb.symm]
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [s,t',two]
    simp [bit,neg d da db,neg e ea eb]
  · exact sector_pos turn h da db ea eb

end Rays
open Rays

/-- The union of the edges of a closed polygon, or of several. -/
def outline {J : Type} (v : J → ℂ) (next : Equiv.Perm J) : Set ℂ :=
  ⋃ i, segment ℝ (v i) (v (next i))

/-- The line through `p` in direction `d` misses every vertex. -/
def Generic {J : Type} (v : J → ℂ) (p d : ℂ) : Prop := ∀ i, cross d (v i - p) ≠ 0

variable {J : Type} [Fintype J] (v : J → ℂ) (next : Equiv.Perm J)

/-- The parity of the number of edges met by a ray. -/
def parity (p d : ℂ) : ZMod 2 := ∑ i, bit (Hit d (v i - p) (v (next i) - p))

lemma shifted {a b p : ℂ} {z : ℂ} : z ∈ segment ℝ (a-p) (b-p) ↔ p + z ∈ segment ℝ a b := by
  rw [← mem_segment_translate ℝ p]
  simp

lemma outline_off {v : J → ℂ} {next : Equiv.Perm J} {p : ℂ} (hp : p ∉ outline v next) (i : J) :
    (0:ℂ) ∉ segment ℝ (v i - p) (v (next i) - p) := fun h =>
  hp (mem_iUnion.mpr ⟨i,by simpa using shifted.mp h⟩)

theorem parity_any {v : J → ℂ} {next : Equiv.Perm J} {p d e : ℂ} (hp : p ∉ outline v next)
    (hd : Generic v p d) (he : Generic v p e) : parity v next p d = parity v next p e := by
  wlog turn : 0 ≤ cross d e generalizing d e
  · exact (this he hd (by
      have : cross e d = -cross d e := by simp only [cross]; ring
      linarith)).symm
  have two : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  apply two
  rw [parity,parity,← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ => sector (outline_off hp i) turn (hd i) (hd _) (he i) (he _),
    Finset.sum_add_distrib,Equiv.sum_comp next (fun i =>
      bit (0 < cross d (v i - p) ∧ cross e (v i - p) < 0))]
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  exact this _

lemma generic_exists {p : ℂ} (hp : p ∉ range v) :
    ∃ m : ℝ, Generic v p ⟨1,m⟩ ∧ ∀ i, v (next i) ≠ v i → cross ⟨1,m⟩ (v (next i) - v i) ≠ 0 := by
  let g (z : ℂ) : XY := (z.re,z.im)
  have gi : Function.Injective g := fun a b h =>
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨m,h1,h2⟩ := figure_10_9 (range (g ∘ v))
    {y | ∃ i, v (next i) ≠ v i ∧ y = g (v (next i) - v i)} (finite_range _)
    ((finite_range fun i => g (v (next i) - v i)).subset (by rintro _ ⟨i,-,rfl⟩; exact ⟨i,rfl⟩))
    (g p) (by rintro ⟨i,h⟩; exact hp ⟨i,gi h⟩)
    (by rintro ⟨i,ne,h⟩; exact ne (sub_eq_zero.mp (gi h.symm)))
  refine ⟨m,fun i h => h1 _ ⟨i,rfl⟩ ?_,fun i ne h => h2 _ ⟨i,ne,rfl⟩ ?_⟩
  · simp only [cross,sub_re,sub_im] at h
    simp only [test,g,Function.comp_apply]; linarith
  · simp only [cross] at h
    simp only [test,g]; linarith

lemma cross_cont {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => cross (f x) (g x) := by
  unfold cross
  exact ((continuous_re.comp hf).mul (continuous_im.comp hg)).sub
    ((continuous_im.comp hf).mul (continuous_re.comp hg))

/-- Moving the eye a little does not change whether the ray meets an edge. -/
lemma hit_near {p d a b : ℂ} (off : (0:ℂ) ∉ segment ℝ (a-p) (b-p))
    (ha : cross d (a-p) ≠ 0) (hb : cross d (b-p) ≠ 0) :
    ∀ᶠ z in 𝓝 p, cross d (a-z) ≠ 0 ∧ cross d (b-z) ≠ 0 ∧
      (Hit d (a-z) (b-z) ↔ Hit d (a-p) (b-p)) := by
  have keep (f : ℂ → ℝ) (hf : Continuous f) (ne : f p ≠ 0) :
      ∀ᶠ z in 𝓝 p, f z ≠ 0 ∧ (0 < f z ↔ 0 < f p) ∧ (f z < 0 ↔ f p < 0) := by
    rcases lt_or_gt_of_ne ne with h|h
    · filter_upwards [hf.continuousAt.eventually_lt_const h] with z hz
      exact ⟨hz.ne,by simp [h.not_gt,hz.not_gt],by simp [h,hz]⟩
    · filter_upwards [hf.continuousAt.eventually_const_lt h] with z hz
      exact ⟨hz.ne',by simp [h,hz],by simp [h.not_gt,hz.not_gt]⟩
  have go (c : ℂ) : Continuous fun z => c - z := by fun_prop
  have sa := keep (fun z => cross d (a-z)) (cross_cont continuous_const (go a)) ha
  have sb := keep (fun z => cross d (b-z)) (cross_cont continuous_const (go b)) hb
  by_cases h : cross (a-p) (b-p) = 0
  · filter_upwards [sa,sb] with z ⟨na,pa,ma⟩ ⟨nb,pb,mb⟩
    refine ⟨na,nb,?_⟩
    rw [hit_iff na nb,hit_iff ha hb,pa,ma,pb,mb]
    have s := same_side off h ha hb
    constructor <;> rintro (k|k)
    · exact absurd (s.mpr k.2.2) k.2.1.not_gt
    · exact absurd (s.mp k.2.2) k.2.1.not_gt
    · exact absurd (s.mpr k.2.2) k.2.1.not_gt
    · exact absurd (s.mp k.2.2) k.2.1.not_gt
  · filter_upwards [sa,sb,keep (fun z => cross (a-z) (b-z)) (cross_cont (go a) (go b)) h]
      with z ⟨na,pa,ma⟩ ⟨nb,pb,mb⟩ ⟨_,pc,mc⟩
    exact ⟨na,nb,by rw [hit_iff na nb,hit_iff ha hb,pa,ma,pb,mb,pc,mc]⟩

/-- Near a point the parity along one good direction does not change. -/
theorem parity_near {v : J → ℂ} {next : Equiv.Perm J} {p d : ℂ}
    (hp : p ∉ outline v next) (hd : Generic v p d) :
    ∀ᶠ z in 𝓝 p, Generic v z d ∧ parity v next z d = parity v next p d := by
  filter_upwards [Filter.eventually_all.mpr fun i =>
    hit_near (outline_off hp i) (hd i) (hd (next i))] with z hz
  exact ⟨fun i => (hz i).1,Finset.sum_congr rfl fun i _ => congrArg bit (propext (hz i).2.2)⟩

end
end Kinsey.TopologyOfSurfaces.Chapter10
