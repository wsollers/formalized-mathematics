import Kinsey.TopologyOfSurfaces.Chapter05.Differences
import Mathlib.Algebra.Field.ZMod

/-! The classes of locally additive functions on a polygon with paired sides, read off from the
jumps of their primitives across the seams. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Differences
open Chapter03 Chapter04 Chapter04.Words TwistBound Topology Filter Set Function
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

lemma disc_simple {K : Type*} [Field K] : Simple D K :=
  convex_simple (convex_closedBall (0:ℂ) 1) (isCompact_closedBall _ _) ⟨0,by simp⟩

private instance : PreconnectedSpace D :=
  Subtype.preconnectedSpace (convex_closedBall (0:ℂ) 1).isPreconnected

lemma tile_quotient (w : Word) : IsQuotientMap (tile [w] 0) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨tile_onto w,fun s => ⟨fun h =>
    h.preimage (tile [w] 0).continuous,fun h => isClosed_coinduced.mpr ?_⟩⟩
  have : (Quot.mk (pairing [w])) ⁻¹' s = Prod.snd ⁻¹' (tile [w] 0 ⁻¹' s) := by
    ext ⟨j,z⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    rfl
  rw [this]
  exact h.preimage continuous_snd

private lemma toward_cont (b : Bool) : Continuous (toward b) := by
  cases b
  · exact unitInterval.continuous_symm
  · exact continuous_id

section
variable {w : Word} {L : ℕ} {first second : ℕ → ℕ} {dir : Bool} {K : Type*} [Field K]

/-- The jump of the primitive across each seam. -/
def jumps (_ : Seams w L first second dir) : Closed (Pasted [w]) K →ₗ[K] (Fin L → K) where
  toFun s c := integral disc_simple (Chapter01.rim 1) (pull (tile [w] 0) s)
      (side w.length (second c) (toward dir 0)) -
    integral disc_simple (Chapter01.rim 1) (pull (tile [w] 0) s) (side w.length (first c) 0)
  map_add' s t := by
    funext c; simp only [map_add,Pi.add_apply]; ring
  map_smul' r s := by
    funext c; simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

lemma jumps_of (S : Seams w L first second dir) {s : Closed (Pasted [w]) K} {g : D → K}
    (hg : Primitive g (pull (tile [w] 0) s).val) (c : Fin L) (t : I) :
    g (side w.length (second c) (toward dir t)) - g (side w.length (first c) t) =
      jumps S s c := by
  let u : C(I,D) := ⟨fun t => side w.length (second c) (toward dir t),
    (side_cont _ _).comp (toward_cont _)⟩
  let v : C(I,D) := ⟨side w.length (first c),side_cont _ _⟩
  have a := Primitive.along (q := tile [w] 0) (r := tile [w] 0) (s := s) hg hg u v
    (fun t => (S.meet c.isLt t).symm) t 0
  have b := hg.unique (integral_primitive disc_simple (Chapter01.rim 1) (pull (tile [w] 0) s))
    (u 0) (v 0)
  change g (u t) - g (v t) = _
  rw [a]
  change _ = integral disc_simple (Chapter01.rim 1) (pull (tile [w] 0) s) (u 0) -
    integral disc_simple (Chapter01.rim 1) (pull (tile [w] 0) s) (v 0)
  linear_combination b

omit [Field K] in
/-- A function that takes the same values across all seams is a function on the pasted space. -/
lemma respects (S : Seams w L first second dir) (g : D → K)
    (h : ∀ c < L, ∀ t, g (side w.length (second c) (toward dir t)) = g (side w.length (first c) t))
    {a b : D} (ab : tile [w] 0 a = tile [w] 0 b) : g a = g b := by
  letI : TopologicalSpace K := ⊤
  obtain ⟨f,hf⟩ := S.descend ⟨g,continuous_top⟩ h
  exact (hf a).symm.trans ((congrArg f ab).trans (hf b))

lemma jumps_zero (S : Seams w L first second dir) (s : Closed (Pasted [w]) K) :
    jumps S s = 0 ↔ s ∈ Exact (Pasted [w]) K := by
  constructor
  · intro h
    have p := integral_primitive disc_simple (Chapter01.rim 1) (pull (tile [w] 0) s)
    exact exact_of_pieces (tile_quotient w) s _ p fun a b ab => respects S _ (fun c hc t => by
      have := jumps_of S p ⟨c,hc⟩ t
      rw [h] at this
      exact sub_eq_zero.mp this) ab
  · rintro ⟨g,hg⟩
    funext c
    rw [← jumps_of S (hg.pull (tile [w] 0)) c 0]
    change g _ - g _ = 0
    rw [S.meet c.isLt 0,sub_self]

def turns (S : Seams w L first second dir) : Classes (Pasted [w]) K →ₗ[K] (Fin L → K) :=
  (Exact (Pasted [w]) K).liftQ (jumps S) fun s hs => (jumps_zero S s).mpr hs

lemma turns_injective (S : Seams w L first second dir) :
    Injective (turns S : Classes (Pasted [w]) K →ₗ[K] (Fin L → K)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  intro h
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((jumps_zero S s).mp h)

lemma turns_range (S : Seams w L first second dir) :
    LinearMap.range (turns S : Classes (Pasted [w]) K →ₗ[K] (Fin L → K)) =
      LinearMap.range (jumps S) := Submodule.range_liftQ _ _ _

lemma dimension (S : Seams w L first second dir) :
    Module.finrank K (Classes (Pasted [w]) K) =
      Module.finrank K (LinearMap.range (jumps S : Closed (Pasted [w]) K →ₗ[K] (Fin L → K))) := by
  rw [← turns_range S]
  exact (LinearEquiv.ofInjective _ (turns_injective S)).finrank_eq

/-! ### Classes from circle-valued functions -/

private lemma round_near {a : ℝ} {m : ℤ} (h : |a - m| < 1/2) : round a = m := by
  rw [round_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith [h.1,h.2]

/-- A real function whose jumps are integers gives a class with those jumps. -/
lemma winding (S : Seams w L first second dir) (H : C(D,ℝ)) (x : ℕ → ℤ)
    (jump : ∀ c < L, ∀ t,
      H (side w.length (second c) (toward dir t)) = H (side w.length (first c) t) + x c) :
    (fun c : Fin L => (x c : K)) ∈ LinearMap.range (jumps S) := by
  obtain ⟨φ,hφ⟩ := S.descend (Z := UnitAddCircle) ⟨fun z => (H z : UnitAddCircle),
    (AddCircle.continuous_mk' _).comp H.continuous⟩ (by
      intro c hc t
      change ((H _ : ℝ) : UnitAddCircle) = ((H _ : ℝ) : UnitAddCircle)
      rw [jump c hc t,AddCircle.coe_add]
      have : ((x c : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_eq_zero_iff (1:ℝ) |>.mpr ⟨x c,by simp⟩
      rw [this,add_zero])
  choose l hl using tile_onto w
  let r : Pasted [w] → ℝ := fun y => H (l y)
  have hr (y) : φ y = (r y : UnitAddCircle) := by
    conv_lhs => rw [← hl y,hφ]
    rfl
  have near (y : Pasted [w]) : ∃ N ∈ 𝓝 y, ∀ a ∈ N, ∀ b ∈ N,
      |(r b - r a) - round (r b - r a)| < 1/6 := by
    refine ⟨φ ⁻¹' Metric.ball (φ y) (1/12),φ.continuous.continuousAt
      (Metric.ball_mem_nhds _ (by norm_num)),fun a ha b hb => ?_⟩
    rw [← UnitAddCircle.norm_eq,AddCircle.coe_sub,← hr,← hr,← dist_eq_norm]
    have ha' : dist (φ a) (φ y) < 1/12 := ha
    have hb' : dist (φ b) (φ y) < 1/12 := hb
    linarith [dist_triangle_right (φ b) (φ a) (φ y)]
  let s : Closed (Pasted [w]) K := ⟨fun a b => (round (r b - r a) : ℤ),fun y => by
    obtain ⟨N,hN,h⟩ := near y
    refine ⟨N,hN,fun a ha b hb c hc => ?_⟩
    have p := h a ha b hb
    have q := h b hb c hc
    rw [← Int.cast_add]
    congr 1
    refine (round_near ?_).symm
    rw [abs_lt] at *
    push_cast
    constructor <;> linarith [p.1,p.2,q.1,q.2]⟩
  have whole (z : D) : ∃ k : ℤ, r (tile [w] 0 z) = H z + k := by
    have : ((r (tile [w] 0 z) : ℝ) : UnitAddCircle) = (H z : ℝ) := by rw [← hr,hφ]; rfl
    obtain ⟨k,hk⟩ := AddCircle.coe_eq_zero_iff (1:ℝ) |>.mp
      (show ((r (tile [w] 0 z) - H z : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub,this,sub_self])
    exact ⟨k,by rw [zsmul_eq_mul,mul_one] at hk; linarith⟩
  choose k hk using whole
  refine ⟨-s,funext fun c => ?_⟩
  have pr : Primitive (fun z => -(k z : K)) (pull (tile [w] 0) (-s)).val := by
    intro z
    refine ⟨H ⁻¹' Metric.ball (H z) (1/4),H.continuous.continuousAt
      (Metric.ball_mem_nhds _ (by norm_num)),fun a ha b hb => ?_⟩
    have ha' : |H a - H z| < 1/4 := ha
    have hb' : |H b - H z| < 1/4 := hb
    change -((round (r (tile [w] 0 b) - r (tile [w] 0 a)) : ℤ) : K) - _ = 0
    rw [round_near (m := k b - k a) (by
      rw [hk,hk]; push_cast
      rw [abs_lt] at *
      constructor <;> linarith [ha'.1,ha'.2,hb'.1,hb'.2])]
    push_cast; ring
  rw [← jumps_of S pr c 0]
  have a := hk (side w.length (second c) (toward dir 0))
  have b := hk (side w.length (first c) 0)
  rw [← S.meet c.isLt 0,b,jump c c.isLt 0] at a
  have : k (side w.length (first c) 0) = x c + k (side w.length (second c) (toward dir 0)) := by
    have : (k (side w.length (first c) 0) : ℝ) =
      x c + k (side w.length (second c) (toward dir 0)) := by linarith
    exact_mod_cast this
  rw [this]; push_cast; ring

end

/-! ### Classes from lines in space -/

private def sg (x : ℝ) : Bit := if x < 0 then 1 else 0

private lemma sg_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sg (x*y) = sg x + sg y := by
  rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b
  · rw [sg,sg,sg,if_neg (mul_pos_of_neg_of_neg a b).le.not_gt,if_pos a,if_pos b]; rfl
  · rw [sg,sg,sg,if_pos (mul_neg_of_neg_of_pos a b),if_pos a,if_neg b.le.not_gt]; rfl
  · rw [sg,sg,sg,if_pos (mul_neg_of_pos_of_neg a b),if_neg a.le.not_gt,if_pos b]; rfl
  · rw [sg,sg,sg,if_neg (mul_pos a b).le.not_gt,if_neg a.le.not_gt,if_neg b.le.not_gt]; rfl

private lemma sg_pos {x : ℝ} (h : 0 < x) : sg x = 0 := if_neg h.le.not_gt
private lemma sg_neg {x : ℝ} (h : x ≠ 0) : sg (-x) = sg x + 1 := by
  rw [← neg_one_mul,sg_mul (by norm_num) h,add_comm]
  congr 1; exact if_pos (by norm_num)

private lemma bit_sub (a b : Bit) : a - b = a + b := by revert a b; decide
private lemma bit_three {a b c : Bit} (h : a + b + c = 0) : a + b = c := by
  revert a b c; decide

private lemma sg_three {x y z : ℝ} (h : 0 < x*y*z) : sg x + sg y = sg z := by
  have hz : z ≠ 0 := right_ne_zero_of_mul h.ne'
  have hxy := left_ne_zero_of_mul h.ne'
  apply bit_three
  rw [← sg_mul (left_ne_zero_of_mul hxy) (right_ne_zero_of_mul hxy),← sg_mul hxy hz,sg_pos h]

section
variable {w : Word} {L : ℕ} {first second : ℕ → ℕ} {dir : Bool}

private def dot (u v : Fin 3 → ℝ) : ℝ := ∑ i, u i * v i
private lemma dot_pos {u : Fin 3 → ℝ} (h : ∃ i, u i ≠ 0) : 0 < dot u u := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

/-- A vector on the polygon that changes only its sign across the seams gives a class whose
jumps record the changes of sign. -/
lemma lines_class (S : Seams w L first second dir) (V : Fin 3 → C(D,ℝ))
    (nz : ∀ z, ∃ i, V i z ≠ 0) (e : ℕ → Bit) (seam : ∀ c < L, ∀ t,
      (e c = 0 ∧ ∀ i, V i (side w.length (second c) (toward dir t)) =
        V i (side w.length (first c) t)) ∨
      (e c = 1 ∧ ∀ i, V i (side w.length (second c) (toward dir t)) =
        - V i (side w.length (first c) t))) :
    (fun c : Fin L => e c) ∈ LinearMap.range (jumps S) := by
  obtain ⟨φ,hφ⟩ := S.descend (Z := Fin 3 → Fin 3 → ℝ)
    ⟨fun z i j => V i z * V j z,by fun_prop⟩ (by
      intro c hc t
      funext i j
      change V i _ * V j _ = V i _ * V j _
      rcases seam c hc t with ⟨_,h⟩ | ⟨_,h⟩
      · rw [h,h]
      · rw [h,h,neg_mul_neg])
  choose l hl using tile_onto w
  let M : Pasted [w] → Fin 3 → ℝ := fun y i => V i (l y)
  have hM (y) (i j) : φ y i j = M y i * M y j := by
    conv_lhs => rw [← hl y,hφ]
    rfl
  have Mpos (y) : 0 < dot (M y) (M y) := dot_pos (nz (l y))
  let T : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ :=
    fun p q r => ∑ i, ∑ j, ∑ k, p k i * q i j * r j k
  have hT (a b c) : T (φ a) (φ b) (φ c) = dot (M a) (M b) * dot (M b) (M c) * dot (M a) (M c) := by
    simp only [T,dot,hM,Fin.sum_univ_three]; ring
  have near (y : Pasted [w]) : ∃ N ∈ 𝓝 y, ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
      0 < dot (M a) (M b) * dot (M b) (M c) * dot (M a) (M c) := by
    have cont : Continuous fun p : Pasted [w] × Pasted [w] × Pasted [w] =>
        T (φ p.1) (φ p.2.1) (φ p.2.2) := by
      unfold T; fun_prop
    have o : {p : Pasted [w] × Pasted [w] × Pasted [w] | 0 < T (φ p.1) (φ p.2.1) (φ p.2.2)} ∈
        𝓝 (y,y,y) := (isOpen_lt continuous_const cont).mem_nhds (by
      change 0 < T _ _ _
      rw [hT]; have := Mpos y; positivity)
    obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp o
    obtain ⟨B',hB',C,hC,sub'⟩ := mem_nhds_prod_iff.mp hB
    refine ⟨A ∩ (B' ∩ C),inter_mem hA (inter_mem hB' hC),fun a ha b hb c hc => ?_⟩
    rw [← hT]
    exact sub (a := (a,b,c)) ⟨ha.1,sub' ⟨hb.2.1,hc.2.2⟩⟩
  let s : Closed (Pasted [w]) Bit := ⟨fun a b => sg (dot (M a) (M b)),fun y => by
    obtain ⟨N,hN,h⟩ := near y
    exact ⟨N,hN,fun a ha b hb c hc => sg_three (h a ha b hb c hc)⟩⟩
  have sign (z : D) : ∃ r : ℝ, r * r = 1 ∧ ∀ i, V i z = r * M (tile [w] 0 z) i := by
    have h (i j) : V i z * V j z = M (tile [w] 0 z) i * M (tile [w] 0 z) j := by
      rw [← hM,hφ]; rfl
    obtain ⟨i,hi⟩ := nz z
    refine ⟨M (tile [w] 0 z) i / V i z,?_,fun j => ?_⟩
    · rw [div_mul_div_comm,← h,div_self (mul_ne_zero hi hi)]
    · rw [div_mul_eq_mul_div,← h,mul_div_assoc,mul_comm,div_mul_cancel₀ _ hi]
  choose ε hε hV using sign
  let n : D → ℝ := fun z => dot (fun i => V i z) (M (tile [w] 0 z))
  have hn (z) : n z = ε z * dot (M (tile [w] 0 z)) (M (tile [w] 0 z)) := by
    simp only [n,dot,hV,Fin.sum_univ_three]; ring
  have ε0 (z) : ε z ≠ 0 := fun h => by have := hε z; rw [h] at this; norm_num at this
  have n0 (z) : n z ≠ 0 := by rw [hn]; exact mul_ne_zero (ε0 z) (Mpos _).ne'
  refine ⟨s,funext fun c => ?_⟩
  have pr : Primitive (fun z => sg (n z)) (pull (tile [w] 0) s).val := by
    intro z
    have o : {p : D × D | 0 < ∑ i, V i p.1 * V i p.2} ∈ 𝓝 (z,z) :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (dot_pos (nz z))
    obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp o
    refine ⟨A ∩ B,inter_mem hA hB,fun a ha b hb => ?_⟩
    have p : 0 < ∑ i, V i a * V i b := sub (a := (a,b)) ⟨ha.1,hb.2⟩
    change sg (dot (M _) (M _)) - (sg (n b) - sg (n a)) = 0
    rw [sub_eq_zero,bit_sub]
    refine (sg_three ?_).symm
    have e1 : ∑ i, V i a * V i b = ε a * ε b * dot (M (tile [w] 0 a)) (M (tile [w] 0 b)) := by
      simp only [dot,hV,Fin.sum_univ_three]; ring
    have : n b * n a * dot (M (tile [w] 0 a)) (M (tile [w] 0 b)) =
        dot (M (tile [w] 0 a)) (M (tile [w] 0 a)) * dot (M (tile [w] 0 b)) (M (tile [w] 0 b)) *
        ∑ i, V i a * V i b := by rw [e1,hn,hn]; ring
    rw [this]
    exact mul_pos (mul_pos (Mpos _) (Mpos _)) p
  rw [← jumps_of S pr c 0]
  have m := S.meet c.isLt (0:I)
  rcases seam c c.isLt 0 with ⟨h0,h⟩ | ⟨h0,h⟩
  · have : n (side w.length (second c) (toward dir 0)) = n (side w.length (first c) 0) := by
      simp only [n,h,m]
    rw [this,sub_self,h0]
  · have : n (side w.length (second c) (toward dir 0)) = - n (side w.length (first c) 0) := by
      simp only [n,h,m,dot,Fin.sum_univ_three]; ring
    rw [this,sg_neg (n0 _),h0]; ring

end
end
end Kinsey.TopologyOfSurfaces.Chapter05.Differences
