import Kinsey.TopologyOfSurfaces.Chapter05.Genus
import Kinsey.TopologyOfSurfaces.Chapter05.Seams
import Kinsey.TopologyOfSurfaces.Chapter05.TorusMinimum
import Kinsey.TopologyOfSurfaces.Chapter07.Geometry

/-! The standard closed surfaces are pairwise different. Two invariants suffice: how many
nonvanishing complex functions can be independent up to squares, and whether every map to the
projective plane becomes trivial after complexification. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words TwistBound Roots Function Set
open Chapter07 hiding side
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval
private abbrev turn : ℂ := 2 * Real.pi * Complex.I

private instance : SimplyConnectedSpace D := by
  letI : ContractibleSpace D := (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,by simp⟩
  infer_instance
private instance : LocallyPathConnectedSpace D := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace

private lemma even_bit (z : ℤ) : Even z ↔ ((z : ℤ) : Bit) = 0 := by
  rw [even_iff_two_dvd]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).symm

private lemma parity {K : Type*} [Fintype K] (b : K → Bit) (x : K → ℤ) :
    Even (∑ k, ((b k).val : ℤ) * x k) ↔ ∑ k, b k * (x k : Bit) = 0 := by
  rw [even_bit]
  push_cast
  simp only [ZMod.natCast_zmod_val]

private lemma small {K : Type*} [Fintype K] {d : ℕ} (v : K → Fin d → Bit)
    (h : ∀ b : K → Bit, (∀ i, ∑ k, b k * v k i = 0) → b = 0) : Fintype.card K ≤ d := by
  have li : LinearIndependent Bit v := Fintype.linearIndependent_iff.mpr fun b hb k =>
    congrFun (h b fun i => by simpa using congrFun hb i) k
  simpa using li.fintype_card_le_finrank

/-- Two logarithms of the same function along an edge differ by a fixed number of turns. -/
private lemma turns (u v : I → ℂ) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ t, Complex.exp (u t) = Complex.exp (v t)) : ∃ m : ℤ, ∀ t, u t = v t + m * turn := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 0)
  refine ⟨m,fun t => congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hu
    (g₂ := fun t => v t + m * turn) (hv.add continuous_const) ?_ 0 hm) t⟩
  funext t
  apply Subtype.ext
  change Complex.exp (u t) = Complex.exp (v t + m * turn)
  rw [h,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

private lemma logs (f : D → ℂ) (hf : Continuous f) (ne : ∀ z, f z ≠ 0) :
    ∃ h : C(D,ℂ), ∀ z, Complex.exp (h z) = f z := Chapter01.lift_log (Chapter01.rim 1) f hf ne

section
variable {w : Word} {L : ℕ} {first second : ℕ → ℕ} {dir : Bool}

private lemma toward_cont (b : Bool) : Continuous (toward b) := by
  cases b
  · exact unitInterval.continuous_symm
  · exact continuous_id

/-- Logarithms on the polygon of an independent family, with their jumps across the seams. -/
lemma Seams.logarithms (S : Seams w L first second dir) {K : Type*} [Fintype K]
    {φ : K → C(Pasted [w],ℂ)} (free : Rootless φ) :
    ∃ (h : K → C(D,ℂ)) (m : K → ℕ → ℤ), (∀ k, ∀ c < L, ∀ t,
      h k (side w.length (second c) (toward dir t)) = h k (side w.length (first c) t) + m k c * turn) ∧
      ∀ b : K → Bit, (∀ c < L, Even (∑ k, ((b k).val : ℤ) * m k c)) → b = 0 := by
  choose h hh using fun k => logs (fun z => φ k (tile [w] 0 z))
    ((φ k).continuous.comp (tile [w] 0).continuous) fun z => free.1 k _
  have ex : ∀ k c, ∃ m : ℤ, c < L → ∀ t,
      h k (side w.length (second c) (toward dir t)) = h k (side w.length (first c) t) + m * turn := by
    intro k c
    by_cases hc : c < L
    · obtain ⟨m,hm⟩ := turns (fun t => h k (side w.length (second c) (toward dir t)))
        (fun t => h k (side w.length (first c) t))
        ((h k).continuous.comp ((side_cont _ _).comp (toward_cont _)))
        ((h k).continuous.comp (side_cont _ _))
        (fun t => by rw [hh,hh,S.meet hc])
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun h => absurd h hc⟩
  choose m hm using ex
  refine ⟨h,m,fun k c hc t => hm k c hc t,fun b hb => free.2 b ?_⟩
  let g : C(D,ℂ) := ⟨fun z => Complex.exp ((∑ k, ((b k).val : ℂ) * h k z)/2),by fun_prop⟩
  obtain ⟨f,hf⟩ := S.descend g (by
    intro c hc t
    obtain ⟨q,hq⟩ := hb c hc
    have hq' : ∑ k, ((b k).val : ℂ) * (m k c : ℂ) = q + q := by exact_mod_cast hq
    change Complex.exp _ = Complex.exp _
    rw [Finset.sum_congr rfl fun k _ => by rw [hm k c hc t]]
    have e : (∑ k, ((b k).val : ℂ) * (h k (side w.length (first c) t) + m k c * turn))/2 =
        (∑ k, ((b k).val : ℂ) * h k (side w.length (first c) t))/2 + q * turn := by
      simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
      rw [hq']; ring
    rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one])
  refine ⟨f,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := tile_onto w x
  rw [hf]
  change Complex.exp _ ^ 2 = _
  rw [← Complex.exp_nat_mul,show ((2:ℕ):ℂ) * ((∑ k, ((b k).val : ℂ) * h k z)/2) =
    ∑ k, ((b k).val : ℂ) * h k z by push_cast; ring,Complex.exp_sum]
  exact Finset.prod_congr rfl fun k _ => by rw [Complex.exp_nat_mul,hh]

/-- Real functions with independent integer jumps give an independent family. -/
lemma Seams.family (S : Seams w L first second dir) {K : Type*} [Fintype K]
    (H : K → C(D,ℝ)) (x : K → ℕ → ℤ) (jump : ∀ k, ∀ c < L, ∀ t,
      H k (side w.length (second c) (toward dir t)) = H k (side w.length (first c) t) + x k c)
    (free : ∀ b : K → Bit, (∀ c < L, Even (∑ k, ((b k).val : ℤ) * x k c)) → b = 0) :
    ∃ φ : K → C(Pasted [w],ℂ), Rootless φ := by
  choose φ hφ using fun k => S.descend ⟨fun z => Complex.exp (H k z * turn),by fun_prop⟩ (by
    intro c hc t
    change Complex.exp _ = Complex.exp _
    rw [jump k c hc t]
    push_cast
    rw [add_mul,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one])
  refine ⟨φ,fun k x => ?_,fun b ⟨g,hg⟩ => free b fun c hc => ?_⟩
  · obtain ⟨z,rfl⟩ := tile_onto w x
    rw [hφ]; exact Complex.exp_ne_zero _
  let s : D → ℂ := fun z => Complex.exp ((∑ k, ((b k).val : ℂ) * H k z) * (turn/2))
  have hs : Continuous s := by unfold s; fun_prop
  have sq : EqOn ((fun z => g (tile [w] 0 z))^2) (s^2) univ := by
    intro z _
    change g _ ^ 2 = Complex.exp _ ^ 2
    rw [hg,← Complex.exp_nat_mul,show ((2:ℕ):ℂ) * ((∑ k, ((b k).val : ℂ) * H k z) * (turn/2)) =
      ∑ k, ((b k).val : ℂ) * (H k z * turn) by
        rw [show ((2:ℕ):ℂ) * ((∑ k, ((b k).val : ℂ) * H k z) * (turn/2)) =
          (∑ k, ((b k).val : ℂ) * H k z) * turn by push_cast; ring,Finset.sum_mul]
        simp only [mul_assoc],Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ => by rw [Complex.exp_nat_mul,hφ]; rfl
  have seam : s (side w.length (second c) (toward dir 0)) = s (side w.length (first c) 0) := by
    have m := congrArg g (S.meet hc 0)
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq
      (g.continuous.comp (tile [w] 0).continuous).continuousOn hs.continuousOn sq
      (fun _ => Complex.exp_ne_zero _) with e | e
    · exact (e (mem_univ _)).symm.trans (m.symm.trans (e (mem_univ _)))
    · exact neg_injective ((e (mem_univ _)).symm.trans (m.symm.trans (e (mem_univ _))))
  change Complex.exp _ = Complex.exp _ at seam
  obtain ⟨q,hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp seam
  rw [Finset.sum_congr rfl fun k _ => by rw [jump k c hc 0]] at hq
  push_cast at hq
  simp only [mul_add,Finset.sum_add_distrib,add_mul] at hq
  have e : (∑ k, ((b k).val : ℂ) * (x k c : ℂ)) * (turn/2) = q * turn := add_left_cancel hq
  have tn : turn ≠ 0 := Complex.two_pi_I_ne_zero
  have e' : ∑ k, ((b k).val : ℂ) * (x k c : ℂ) = q + q := by
    apply mul_right_cancel₀ tn
    linear_combination 2 * e
  exact ⟨q,by exact_mod_cast e'⟩

end

/-- The largest number of nonvanishing functions independent up to squares is `d`. -/
def Rank (X : Type*) [TopologicalSpace X] (d : ℕ) : Prop :=
  (∃ φ : Fin d → C(X,ℂ), Rootless φ) ∧ ∀ (k : ℕ) (φ : Fin k → C(X,ℂ)), Rootless φ → k ≤ d

lemma Rootless.pull {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Fintype K]
    (e : X ≃ₜ Y) {φ : K → C(Y,ℂ)} (h : Rootless φ) :
    Rootless (fun k => (φ k).comp ⟨e,e.continuous⟩) := by
  refine ⟨fun k x => h.1 k _,fun c ⟨g,hg⟩ => h.2 c ⟨g.comp ⟨e.symm,e.symm.continuous⟩,fun y => ?_⟩⟩
  have := hg (e.symm y)
  simpa using this

lemma Rank.congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    (h : Rank X d) (e : X ≃ₜ Y) : Rank Y d :=
  ⟨h.1.imp' (fun φ k => (φ k).comp ⟨e.symm,e.symm.continuous⟩) fun _ r => Rootless.pull e.symm r,
    fun k _ r => h.2 k _ (Rootless.pull e r)⟩

lemma Rank.unique {X : Type*} [TopologicalSpace X] {d d' : ℕ} (h : Rank X d) (k : Rank X d') :
    d = d' :=
  le_antisymm (k.1.elim fun _ r => by exact (h.1.elim fun φ s => k.2 d φ s))
    (k.1.elim fun φ s => h.2 d' φ s)

theorem handle_rank {n : ℕ} (hn : 0 < n) : Rank (Pasted [HandleWord n]) (2*n) := by
  have S := handle_seams n
  constructor
  · choose H hH using fun k : Fin (2*n) => handle_jumps hn fun c => if c = k.val then 1 else 0
    refine S.family H (fun k c => if c = k.val then 1 else 0) (fun k c hc t => ?_) fun b hb => ?_
    · rw [handle_length]; exact hH k c hc t
    · funext k
      have := (parity b _).mp (hb k.val k.isLt)
      simpa [Fin.val_inj] using this
  · intro k φ free
    obtain ⟨h,m,_,hm⟩ := S.logarithms free
    have := small (fun k (c : Fin (2*n)) => (m k c : Bit)) fun b hb =>
      hm b fun c hc => (parity b _).mpr (hb ⟨c,hc⟩)
    simpa using this

theorem crosscap_rank {n : ℕ} (hn : 0 < n) : Rank (Pasted [CrosscapWord n]) (n-1) := by
  have S := crosscap_seams n
  constructor
  · let x : Fin (n-1) → ℕ → ℤ := fun k c => if c = k.val then 1 else if c = n-1 then -1 else 0
    have zero (k : Fin (n-1)) : ∑ c ∈ Finset.range n, x k c = 0 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hk : k.val < m := k.isLt
      rw [Finset.sum_range_succ]
      have : ∑ c ∈ Finset.range m, x k c = ∑ c ∈ Finset.range m, if c = k.val then (1:ℤ) else 0 :=
        Finset.sum_congr rfl fun c hc => by
          have := Finset.mem_range.mp hc
          simp only [x]
          rw [if_neg (show ¬ c = m.succ-1 by omega)]
      rw [this,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hk)]
      simp only [x]
      rw [if_neg (by omega),if_pos (by omega)]; rfl
    choose H hH using fun k => crosscap_jumps hn (x k) (zero k)
    refine S.family H x (fun k c hc t => ?_) fun b hb => ?_
    · rw [crosscap_length]; exact hH k c hc t
    · funext k
      have := (parity b _).mp (hb k.val (by omega))
      have e (j : Fin (n-1)) : x j k.val = if k = j then 1 else 0 := by
        simp only [x,Fin.val_inj]
        rw [if_neg (show ¬ k.val = n-1 by omega)]
      simpa [e] using this
  · intro k φ free
    obtain ⟨h,m,jump,hm⟩ := S.logarithms free
    have total (k) : ∑ c ∈ Finset.range n, m k c = 0 := by
      have := crosscap_total hn (h k) (fun c => m k c * turn) (fun c hc t => by
        have := jump k c hc t
        rwa [crosscap_length] at this)
      rw [← Finset.sum_mul] at this
      exact_mod_cast (mul_eq_zero.mp this).resolve_right Complex.two_pi_I_ne_zero
    have := small (fun k (c : Fin (n-1)) => (m k c : Bit)) fun b hb => hm b fun c hc => by
      have below : ∀ c < n-1, Even (∑ k, ((b k).val : ℤ) * m k c) := fun c hc =>
        (parity b _).mpr (hb ⟨c,hc⟩)
      rcases lt_or_ge c (n-1) with h | h
      · exact below c h
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      obtain rfl : c = p := by omega
      have z : ∑ j ∈ Finset.range (c+1), ∑ k, ((b k).val : ℤ) * m k j = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum,total,mul_zero]
      rw [Finset.sum_range_succ] at z
      rw [eq_neg_of_add_eq_zero_right z]
      exact (Finset.even_sum _ fun j hj => below j (Finset.mem_range.mp hj)).neg
    simpa using this

theorem sphere_rank : Rank (Pasted [[Mark.mk 0 true,Mark.mk 0 false]]) 0 := by
  refine ⟨⟨Fin.elim0,fun k => k.elim0,fun c _ => Subsingleton.elim _ _⟩,fun k φ free => ?_⟩
  obtain ⟨h,m,jump,hm⟩ := sphere_seams.logarithms free
  have z (k) : m k 0 = 0 := by
    have := jump k 0 one_pos 1
    have e : side 2 1 (toward false 1) = side 2 0 1 := by
      simp [side,toward_false]
    change h k (side 2 1 (toward false 1)) = h k (side 2 0 1) + _ at this
    rw [e,left_eq_add] at this
    exact_mod_cast (mul_eq_zero.mp this).resolve_right Complex.two_pi_I_ne_zero
  have := small (K := Fin k) (d := 0) (fun _ i => i.elim0) fun b _ => hm b fun c hc => by
    obtain rfl : c = 0 := by omega
    simp [z]
  simpa using this

/-! ### Lines in space -/

private def coords (s : Sky) : ℂ × ℂ × ℂ := (s.val.1.re,s.val.1.im,s.val.2)
private def dot (a : ℂ × ℂ × ℂ) (s : Sky) : ℂ :=
  a.1 * s.val.1.re + a.2.1 * s.val.1.im + a.2.2 * s.val.2

private lemma coords_cont : Continuous coords := by unfold coords; fun_prop
private lemma coords_anti (s : Sky) : coords (anti s) = - coords s := by
  simp [coords,anti,Chapter01.opposite]
private lemma dot_self (r : ℂ) (s : Sky) : dot (r • coords s) s = r := by
  have h : Complex.normSq s.val.1 + s.val.2^2 = 1 := s.property
  rw [Complex.normSq_apply] at h
  have h' : (s.val.1.re : ℂ) * s.val.1.re + s.val.1.im * s.val.1.im + (s.val.2 : ℂ)^2 = 1 := by
    exact_mod_cast h
  simp only [dot,coords,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination r * h'

/-- Every continuous choice of lines in space carries a continuous nonzero complex vector. -/
def Tame (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : C(X,ProjectivePlane), ∃ G : C(X,ℂ × ℂ × ℂ), ∀ x, ∃ (s : Sky) (r : ℂ), lines s = f x ∧ r ≠ 0 ∧ G x = r • coords s

lemma Tame.congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : Tame X)
    (e : X ≃ₜ Y) : Tame Y := fun f => by
  obtain ⟨G,hG⟩ := h (f.comp ⟨e,e.continuous⟩)
  refine ⟨G.comp ⟨e.symm,e.symm.continuous⟩,fun y => ?_⟩
  obtain ⟨s,r,a,b,c⟩ := hG (e.symm y)
  exact ⟨s,r,by simpa using a,b,c⟩

section
variable {w : Word} {L : ℕ} {first second : ℕ → ℕ} {dir : Bool}

private lemma lift_lines (f : C(Pasted [w],ProjectivePlane)) :
    ∃ F : C(D,Sky), ∀ z, lines (F z) = f (tile [w] 0 z) := by
  obtain ⟨x,hx⟩ := figure_7_20.2.1 (f (tile [w] 0 (Chapter01.rim 1)))
  obtain ⟨F,⟨_,hF⟩,_⟩ := example_7_17_cover.1.existsUnique_continuousMap_lifts
    (f.comp (tile [w] 0)) (Chapter01.rim 1) x hx
  exact ⟨F,fun p => congrFun hF p⟩

private lemma sides_lines (S : Seams w L first second dir) {f : C(Pasted [w],ProjectivePlane)}
    {F : C(D,Sky)} (hF : ∀ z, lines (F z) = f (tile [w] 0 z)) {c : ℕ} (hc : c < L) :
    (∀ t, F (side w.length (second c) (toward dir t)) = F (side w.length (first c) t)) ∨
    ∀ t, F (side w.length (second c) (toward dir t)) = anti (F (side w.length (first c) t)) := by
  have cu : Continuous fun t : I => F (side w.length (second c) (toward dir t)) :=
    F.continuous.comp ((side_cont _ _).comp (toward_cont _))
  have cv : Continuous fun t : I => F (side w.length (first c) t) :=
    F.continuous.comp (side_cont _ _)
  have same (t : I) : lines (F (side w.length (second c) (toward dir t))) =
      lines (F (side w.length (first c) t)) := by rw [hF,hF,S.meet hc]
  rcases (figure_7_20.2.2 _ _).mp (same 0) with h | h
  · exact .inl fun t => congrFun (example_7_17_cover.1.eq_of_comp_eq cu cv (funext same) 0 h) t
  · exact .inr fun t => congrFun (example_7_17_cover.1.eq_of_comp_eq cu (anti_cont.comp cv)
      (funext fun t => (same t).trans ((figure_7_20.2.2 _ _).mpr (.inr rfl)).symm) 0 h) t

private lemma tame_of (S : Seams w L first second dir) (x : C(Pasted [w],ProjectivePlane))
    (F : C(D,Sky)) (hF : ∀ z, lines (F z) = x (tile [w] 0 z)) (r : C(D,ℂ)) (hr : ∀ z, r z ≠ 0)
    (h : ∀ c < L, ∀ t, r (side w.length (second c) (toward dir t)) •
        coords (F (side w.length (second c) (toward dir t))) =
      r (side w.length (first c) t) • coords (F (side w.length (first c) t))) :
    ∃ G : C(Pasted [w],ℂ × ℂ × ℂ), ∀ y, ∃ (s : Sky) (r : ℂ), lines s = x y ∧ r ≠ 0 ∧ G y = r • coords s := by
  obtain ⟨G,hG⟩ := S.descend ⟨fun z => r z • coords (F z),
    r.continuous.smul (coords_cont.comp F.continuous)⟩ h
  refine ⟨G,fun y => ?_⟩
  obtain ⟨z,rfl⟩ := tile_onto w y
  exact ⟨F z,r z,hF z,hr z,hG z⟩

end

theorem sphere_tame : Tame (Pasted [[Mark.mk 0 true,Mark.mk 0 false]]) := by
  intro f
  obtain ⟨F,hF⟩ := lift_lines f
  refine tame_of sphere_seams f F hF (.const _ 1) (fun _ => one_ne_zero) fun c hc t => ?_
  obtain rfl : c = 0 := by omega
  rcases sides_lines sphere_seams hF hc with h | h
  · rw [h]; rfl
  · have e : side 2 1 (toward false 1) = side 2 0 1 := by simp [side,toward_false]
    have := h 1
    change F (side 2 1 (toward false 1)) = anti (F (side 2 0 1)) at this
    rw [e] at this
    exact absurd this.symm (Chapter01.opposite_ne _)

theorem handle_tame {n : ℕ} (hn : 0 < n) : Tame (Pasted [HandleWord n]) := by
  intro f
  have S := handle_seams n
  obtain ⟨F,hF⟩ := lift_lines f
  have ex : ∀ c, ∃ x : ℤ, c < 2*n → ∀ t : I,
      coords (F (side (HandleWord n).length (4*(c/2)+c%2+2) (toward false t))) =
        Complex.exp (x * (turn/2)) • coords (F (side (HandleWord n).length (4*(c/2)+c%2) t)) := by
    intro c
    by_cases hc : c < 2*n
    · rcases sides_lines S hF hc with h | h
      · exact ⟨0,fun _ t => by rw [h t]; simp⟩
      · refine ⟨1,fun _ t => ?_⟩
        rw [h t,coords_anti,show ((1:ℤ):ℂ) * (turn/2) = Real.pi * Complex.I by push_cast; ring,
          Complex.exp_pi_mul_I,neg_one_smul]
    · exact ⟨0,fun h => absurd h hc⟩
  choose x hx using ex
  obtain ⟨H,hH⟩ := handle_jumps hn x
  refine tame_of S f F hF ⟨fun z => Complex.exp (H z * (turn/2)),by fun_prop⟩
    (fun _ => Complex.exp_ne_zero _) fun c hc t => ?_
  rw [hx c hc t]
  change Complex.exp _ • _ = Complex.exp _ • _
  have e := hH c hc t
  rw [handle_length,toward_false,e,smul_smul,← Complex.exp_add]
  have : ((H (side (4*n) (4*(c/2)+c%2) t) + x c : ℝ) : ℂ) * (turn/2) + x c * (turn/2) =
      (H (side (4*n) (4*(c/2)+c%2) t) : ℂ) * (turn/2) + x c * turn := by push_cast; ring
  rw [this,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- The map of the crosscap polygon to the sphere that turns half way round on each side. -/
private def bulge (n : ℕ) : C(D,Sky) :=
  ⟨fun z => ⟨(z.val^n,Real.sqrt (1-‖z.val^n‖^2)),by
    have h : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have h' : ‖z.val^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
    change Complex.normSq (z.val^n) + Real.sqrt _ ^ 2 = 1
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg (z.val^n)]),Complex.normSq_eq_norm_sq]; ring⟩,by
    fun_prop⟩

private lemma bulge_step {n : ℕ} (hn : 0 < n) (c : ℕ) (t : I) :
    bulge n (side (2*n) (2*c+1) t) = anti (bulge n (side (2*n) (2*c) t)) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have val (i : ℕ) : (side (2*n) i t).val^n = Complex.exp ((i+t.val) * (Real.pi * Complex.I)) := by
    change ((Wrap _ : Circle) : ℂ)^n = _
    rw [Wrap,p057_l14,Circle.coe_exp,← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have neg : (side (2*n) (2*c+1) t).val^n = -(side (2*n) (2*c) t).val^n := by
    rw [val,val,show (((2*c+1:ℕ):ℂ)+t.val) * (Real.pi * Complex.I) =
      ((2*c:ℕ)+t.val) * (Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add,Complex.exp_pi_mul_I]; ring
  have rim (i : ℕ) : ‖(side (2*n) i t).val^n‖ = 1 := by
    rw [norm_pow]; change ‖((Wrap _ : Circle) : ℂ)‖^n = 1
    rw [Circle.norm_coe,one_pow]
  apply Subtype.ext
  change ((side (2*n) (2*c+1) t).val^n,Real.sqrt _) = -((side (2*n) (2*c) t).val^n,Real.sqrt _)
  rw [rim,rim,neg]
  simp

theorem crosscap_wild {n : ℕ} (hn : Odd n) : ¬ Tame (Pasted [CrosscapWord n]) := by
  intro h
  have pos := hn.pos
  have S := crosscap_seams n
  have step (c : ℕ) (t : I) : bulge n (side (CrosscapWord n).length (2*c+1) (toward true t)) =
      anti (bulge n (side (CrosscapWord n).length (2*c) t)) := by
    rw [crosscap_length]; exact bulge_step pos c t
  obtain ⟨f,hf⟩ := S.descend ((⟨lines,figure_7_20.1⟩ : C(Sky,ProjectivePlane)).comp (bulge n)) (by
    intro c _ t
    change lines _ = lines _
    rw [step]; exact (figure_7_20.2.2 _ _).mpr (.inr rfl))
  obtain ⟨G,hG⟩ := h f
  let r : D → ℂ := fun z => dot (G (tile [CrosscapWord n] 0 z)) (bulge n z)
  have cr : Continuous r := by
    have : Continuous fun z => G (tile [CrosscapWord n] 0 z) :=
      G.continuous.comp (tile [CrosscapWord n] 0).continuous
    unfold r dot; fun_prop
  have hr (z : D) : r z ≠ 0 ∧ G (tile [CrosscapWord n] 0 z) = r z • coords (bulge n z) := by
    obtain ⟨s,q,hs,hq,e⟩ := hG (tile [CrosscapWord n] 0 z)
    rw [hf] at hs
    rcases (figure_7_20.2.2 _ _).mp hs with rfl | rfl
    · have : r z = q := by unfold r; rw [e,dot_self]
      exact ⟨this ▸ hq,by rw [this,e]⟩
    · have e' : q • coords (anti (bulge n z)) = (-q) • coords (bulge n z) := by
        rw [coords_anti,smul_neg,neg_smul]
      have : r z = -q := by unfold r; rw [e,e',dot_self]
      exact ⟨this ▸ neg_ne_zero.mpr hq,by rw [this,e,e']⟩
  have flip (c : ℕ) (hc : c < n) (t : I) : r (side (2*n) (2*c+1) t) = -r (side (2*n) (2*c) t) := by
    have m := S.meet hc t
    have e : G (tile [CrosscapWord n] 0 (side (2*n) (2*c+1) t)) =
        G (tile [CrosscapWord n] 0 (side (2*n) (2*c) t)) := by
      rw [crosscap_length] at m; exact congrArg G m.symm
    rw [(hr (side (2*n) (2*c) t)).2] at e
    change dot (G _) _ = _
    rw [e,bulge_step pos c t]
    have : r (side (2*n) (2*c) t) • coords (bulge n (side (2*n) (2*c) t)) =
        (-r (side (2*n) (2*c) t)) • coords (anti (bulge n (side (2*n) (2*c) t))) := by
      rw [coords_anti,smul_neg,neg_smul,neg_neg]
    rw [this,dot_self]
  obtain ⟨l,hl⟩ := logs r cr fun z => (hr z).1
  have ex : ∀ c, ∃ m : ℤ, c < n → ∀ t : I,
      l (side (2*n) (2*c+1) t) = l (side (2*n) (2*c) t) + turn/2 + m * turn := by
    intro c
    by_cases hc : c < n
    · obtain ⟨m,hm⟩ := turns (fun t => l (side (2*n) (2*c+1) t))
        (fun t => l (side (2*n) (2*c) t) + turn/2) (l.continuous.comp (side_cont _ _))
        ((l.continuous.comp (side_cont _ _)).add continuous_const) (fun t => by
          rw [hl,flip c hc,Complex.exp_add,hl,show turn/2 = Real.pi * Complex.I by ring,
            Complex.exp_pi_mul_I]; ring)
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun h => absurd h hc⟩
  choose m hm using ex
  have z := crosscap_total pos l (fun c => turn/2 + m c * turn) fun c hc t => by
    rw [hm c hc t]; ring
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at z
  have e : (n:ℂ) + 2 * ∑ c ∈ Finset.range n, (m c : ℂ) = 0 := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    linear_combination 2 * z
  have e' : (n:ℤ) + 2 * ∑ c ∈ Finset.range n, m c = 0 := by exact_mod_cast e
  obtain ⟨q,rfl⟩ := hn
  omega

/-- The polygon of each closed standard type. -/
def Normal.word (a : Normal) : Word :=
  if a.twisted then CrosscapWord a.genus
  else if a.genus = 0 then [Mark.mk 0 true,Mark.mk 0 false] else HandleWord a.genus

private def rank (a : Normal) : ℕ := if a.twisted then a.genus-1 else 2*a.genus

private lemma word_sphere {a : Normal} (h : a.twisted = false) (g : a.genus = 0) :
    a.word = [Mark.mk 0 true,Mark.mk 0 false] := by simp [Normal.word,h,g]
private lemma word_handles {a : Normal} (h : a.twisted = false) (g : a.genus ≠ 0) :
    a.word = HandleWord a.genus := by simp [Normal.word,h,g]
private lemma word_crosscaps {a : Normal} (h : a.twisted = true) :
    a.word = CrosscapWord a.genus := by simp [Normal.word,h]

private lemma rank_spec (a : Normal) : Rank (Pasted [a.word]) (rank a) := by
  have hp := a.positive
  rcases h : a.twisted with _ | _
  · by_cases g : a.genus = 0
    · rw [word_sphere h g,show rank a = 0 by simp [rank,h,g]]; exact sphere_rank
    · rw [word_handles h g,show rank a = 2*a.genus by simp [rank,h]]
      exact handle_rank (Nat.pos_of_ne_zero g)
  · rw [word_crosscaps h,show rank a = a.genus-1 by simp [rank,h]]
    exact crosscap_rank (hp h)

private lemma tame_spec (a : Normal) (h : a.twisted = false) : Tame (Pasted [a.word]) := by
  by_cases g : a.genus = 0
  · rw [word_sphere h g]; exact sphere_tame
  · rw [word_handles h g]; exact handle_tame (Nat.pos_of_ne_zero g)

private lemma separate {a b : Normal} (ht : a.twisted = true) (hf : b.twisted = false)
    (e : Pasted [b.word] ≃ₜ Pasted [a.word]) : False := by
  have r := ((rank_spec b).congr e).unique (rank_spec a)
  have t := (tame_spec b hf).congr e
  have p := a.positive ht
  simp only [rank,ht,hf,if_true,Bool.false_eq_true,if_false] at r
  rw [word_crosscaps ht] at t
  exact crosscap_wild ⟨b.genus,by omega⟩ t

/-- Page 90. The sphere, the sums of tori and the sums of projective planes, as pasted from
their polygons, are pairwise different surfaces. -/
theorem p096_l07 {a b : Normal} (ha : a.holes = 0) (hb : b.holes = 0) :
    Nonempty (Pasted [a.word] ≃ₜ Pasted [b.word]) ↔ a = b := by
  refine ⟨fun ⟨e⟩ => ?_,fun h => h ▸ ⟨.refl _⟩⟩
  have r := ((rank_spec a).congr e).unique (rank_spec b)
  rw [theorem_5_17_normal,ha,hb]
  rcases ta : a.twisted with _ | _ <;> rcases tb : b.twisted with _ | _
  · simp only [rank,ta,tb,Bool.false_eq_true,if_false] at r
    refine ⟨rfl,rfl,?_⟩
    simp only [Normal.chi,ta,tb,ha,hb,show a.genus = b.genus by omega]
  · exact (separate tb ta e).elim
  · exact (separate ta tb e.symm).elim
  · simp only [rank,ta,tb,if_true] at r
    have := a.positive ta
    have := b.positive tb
    refine ⟨rfl,rfl,?_⟩
    simp only [Normal.chi,ta,tb,ha,hb,show a.genus = b.genus by omega]
abbrev StandardSurfacesPairwiseDifferent := @p096_l07

end
end Kinsey.TopologyOfSurfaces.Chapter05
