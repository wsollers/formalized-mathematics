import Kinsey.TopologyOfSurfaces.Chapter03.Wrapping

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Topology
noncomputable section

abbrev Strip := ℝ × unitInterval
def projectStrip : Strip → Cylinder := Prod.map Wrap id
def inStrip (p : Square) : Strip := (p.1.val,p.2)

/-- A Euclidean disc clipped only by the horizontal boundary of the strip. -/
def roundPatch (a b r : ℝ) : Set Strip :=
  {p | (p.1 - a)^2 + (p.2.val - b)^2 < r^2}

lemma patch_bounds {a b r : ℝ} (hr : 0 < r) {p : Strip} (hp : p ∈ roundPatch a b r) :
    a-r < p.1 ∧ p.1 < a+r ∧ b-r < p.2.val ∧ p.2.val < b+r := by
  change (p.1 - a)^2 + (p.2.val - b)^2 < r^2 at hp
  have h1 : |p.1-a| < r := by
    rw [← abs_of_pos hr,← sq_lt_sq]
    nlinarith [sq_nonneg (p.2.val-b)]
  have h2 : |p.2.val-b| < r := by
    rw [← abs_of_pos hr,← sq_lt_sq]
    nlinarith [sq_nonneg (p.1-a)]
  rw [abs_lt] at h1 h2
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem figure_3_9 (a : ℝ) (b : unitInterval) {r : ℝ} (hr : 0 < r) (hs : r < 1/2) :
    projectStrip (a,b) ∈ projectStrip '' roundPatch a b r ∧
    IsOpen (projectStrip '' roundPatch a b r) ∧
    IsOpenEmbedding ((roundPatch a b r).restrict projectStrip) := by
  have ho : IsOpen (roundPatch a b r) := isOpen_lt (by fun_prop) continuous_const
  have op : IsOpenMap projectStrip := figure_3_7.1.prodMap IsOpenMap.id
  have hc : Continuous projectStrip :=
    (figure_3_7.2.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨⟨(a,b),?_,rfl⟩,op _ ho,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (op.restrict ho)⟩
  · simp [roundPatch,hr]
    <;> positivity
  · intro x y he
    have hx := patch_bounds hr x.property
    have hy := patch_bounds hr y.property
    obtain ⟨n,hn⟩ := (p059_l08 x.val.1 y.val.1).mp (congrArg Prod.fst he)
    have lo : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    have hi : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have h0 : n = 0 := by omega
    rw [h0,Int.cast_zero,add_zero] at hn
    exact Subtype.ext (Prod.ext hn.symm (congrArg (fun p : Cylinder => p.2) he))
abbrev RoundCylinderChart := @figure_3_9

theorem figure_3_9_1 {a b r : ℝ} (hr : 0 < r) (ha : r < a) (ha' : a+r < 1)
    (hb : r < b) (hb' : b+r < 1) {p : Strip} (h : p ∈ roundPatch a b r) :
    p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.val ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨l,u,v,w⟩ := patch_bounds hr h
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
abbrev InteriorPatchUnclipped := @figure_3_9_1

theorem figure_3_9_2 {a b r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hb : b = 0 ∨ b = 1) (s t : ℝ) (h : (s-a)^2 + (t-b)^2 < r^2) :
    (∃ p ∈ roundPatch a b r, p.1 = s ∧ p.2.val = t) ↔
      (b = 0 ∧ 0 ≤ t) ∨ (b = 1 ∧ t ≤ 1) := by
  constructor
  · rintro ⟨p,_,rfl,rfl⟩
    exact hb.imp (fun e => ⟨e,p.2.property.1⟩) (fun e => ⟨e,p.2.property.2⟩)
  · intro he
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      rcases he with ⟨rfl,h0⟩ | ⟨rfl,h1⟩
      · exact ⟨h0,by nlinarith [sq_nonneg (s-a)]⟩
      · exact ⟨by nlinarith [sq_nonneg (s-a)],h1⟩
    exact ⟨(s,⟨t,ht⟩),h,rfl,rfl⟩
abbrev HorizontalBoundaryHalfDiscs := @figure_3_9_2

theorem figure_3_9_3 (b : unitInterval) {r : ℝ} (hr : 0 < r) (hs : r < 1/2) :
    cylinderMap ⁻¹' (projectStrip '' roundPatch 0 b r) =
      inStrip ⁻¹' (roundPatch 0 b r ∪ roundPatch 1 b r) := by
  ext p
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    have he : y = p.2 := congrArg Prod.snd e
    subst y
    obtain ⟨n,hn⟩ := (p059_l08 x p.1).mp (congrArg Prod.fst e)
    obtain ⟨hl,hu,_⟩ := patch_bounds hr h
    change 0-r < x at hl
    change x < 0+r at hu
    have h0 : (-1 : ℤ) < n := by
      exact_mod_cast (show (-1 : ℝ) < n by linarith [p.1.property.1])
    have h1 : n < 2 := by
      exact_mod_cast (show (n : ℝ) < 2 by linarith [p.1.property.2])
    change (x-0)^2 + (p.2.val-b.val)^2 < r^2 at h
    change (p.1.val-0)^2 + (p.2.val-b.val)^2 < r^2 ∨
      (p.1.val-1)^2 + (p.2.val-b.val)^2 < r^2
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · left; simpa [hn] using h
    · right; simpa [hn] using h
  · rintro (h | h)
    · exact ⟨inStrip p,h,rfl⟩
    · refine ⟨(p.1.val-1,p.2),?_,Prod.ext ((p059_l08 _ _).mpr ⟨1,by norm_num⟩) rfl⟩
      change (p.1.val-1-0)^2 + (p.2.val-b.val)^2 < r^2
      rw [sub_zero]
      exact h
abbrev SeamPatchSplitsIntoTwoBanks := @figure_3_9_3

end
end Kinsey.TopologyOfSurfaces.Chapter03
