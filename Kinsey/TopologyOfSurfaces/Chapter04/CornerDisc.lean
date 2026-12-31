import Kinsey.TopologyOfSurfaces.Chapter04.Manifolds

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Metric Topology
noncomputable section

namespace Seam

lemma smallTurn {x y : ℝ} (hx : |x| < 1/2) (hy : |y| < 1/2) {c : ℝ}
    (h : Wrap (c+x) = Wrap (c+y)) : x = y := by
  obtain ⟨n,hn⟩ := (p059_l08 _ _).mp h
  rw [abs_lt] at hx hy
  have lo : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have hi : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  rw [show n = 0 by omega,Int.cast_zero] at hn
  linarith

lemma bound {n : ℕ} {v : Chapter02.Point n} {r : ℝ} (hv : ‖v‖ ≤ r) (i : Fin n) :
    |v i| ≤ r := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ i).trans hv

lemma translated {a c q : unitInterval} {t : ℝ} (ha : ends a c)
    (hq : q.val = a.val + t) : Wrap (c.val+t) = loopMap q := by
  obtain ⟨n,hn⟩ := (p059_l08 c.val a.val).mp ((loop_ker _ _).mpr ha).symm
  exact (p059_l08 _ _).mpr ⟨n,by linarith⟩

lemma nearCorner {t : ℝ} (ht : |t| < 1/2) (q : unitInterval) :
    Wrap t = loopMap q ↔ ∃ a : unitInterval, (a = 0 ∨ a = 1) ∧ q.val = a.val + t := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (p059_l08 t q.val).mp h
    rw [abs_lt] at ht
    have lo : (-1 : ℤ) < n := by
      exact_mod_cast (show (-1 : ℝ) < n by linarith [q.property.1])
    have hi : n < 2 := by
      exact_mod_cast (show (n : ℝ) < 2 by linarith [q.property.2])
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact ⟨0,.inl rfl,by simpa using hn⟩
    · exact ⟨1,.inr rfl,by simpa [add_comm] using hn⟩
  · rintro ⟨a,ha,hq⟩
    have e : ends a 0 := by simpa [ends] using ha
    simpa using translated e hq

end Seam

def wrapPlane (v : Chapter02.Point 2) : Torus := (Wrap (v 0),Wrap (v 1))

private def planePair : Chapter02.Point 2 ≃ₜ ℝ × ℝ where
  toFun v := (v 0,v 1)
  invFun p := WithLp.toLp 2 ![p.1,p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

/-- The displacement from a corner is a signed coordinate in the full
disc. On the two copies of an axis the displacements agree. -/
theorem p072_l02 {r : ℝ} (hr : 0 < r) (hs : r < 1/2) :
    torusMap (0,0) ∈ wrapPlane '' ball 0 r ∧
    IsOpenEmbedding ((ball 0 r).restrict wrapPlane) ∧
    ∀ p : Square, ∀ v ∈ ball (0 : Chapter02.Point 2) r,
      wrapPlane v = torusMap p ↔ ∃ a : Square, torusMap a = torusMap (0,0) ∧
        p.1.val = a.1.val + v 0 ∧ p.2.val = a.2.val + v 1 := by
  have small {v : Chapter02.Point 2} (hv : v ∈ ball 0 r) (i : Fin 2) : |v i| < 1/2 :=
    (Seam.bound (mem_ball_zero_iff.mp hv).le i).trans_lt hs
  have op : IsOpenMap wrapPlane :=
    (figure_3_7.1.prodMap figure_3_7.1).comp planePair.isOpenMap
  have hc : Continuous wrapPlane :=
    (figure_3_7.2.continuous.prodMap figure_3_7.2.continuous).comp planePair.continuous
  refine ⟨⟨0,mem_ball_self hr,rfl⟩,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (op.restrict isOpen_ball),?_⟩
  · intro x y h
    have one (i : Fin 2) (e : Wrap (x.val i) = Wrap (y.val i)) : x.val i = y.val i :=
      Seam.smallTurn (c := 0) (small x.property i) (small y.property i) (by simpa using e)
    apply Subtype.ext
    ext i
    fin_cases i
    · exact one 0 (congrArg Prod.fst h)
    · exact one 1 (congrArg Prod.snd h)
  · intro p v hv
    change (Wrap (v 0),Wrap (v 1)) = (loopMap p.1,loopMap p.2) ↔ _
    rw [Prod.mk.injEq,Seam.nearCorner (small hv 0),Seam.nearCorner (small hv 1)]
    constructor
    · rintro ⟨⟨a,ha,hx⟩,⟨b,hb,hy⟩⟩
      exact ⟨(a,b),(figure_4_19 _).mpr ⟨ha,hb⟩,hx,hy⟩
    · rintro ⟨a,ha,hx,hy⟩
      obtain ⟨h₁,h₂⟩ := (figure_4_19 a).mp ha
      exact ⟨⟨_,h₁,hx⟩,⟨_,h₂,hy⟩⟩
abbrev FourCornerSectorsGiveDisc := @p072_l02

end
end Kinsey.TopologyOfSurfaces.Chapter04
