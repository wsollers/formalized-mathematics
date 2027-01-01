import Kinsey.TopologyOfSurfaces.Chapter04.OneCorner
import Mathlib.Topology.TietzeExtension

/-! Functions on a polygon whose sides are glued in pairs: when they descend to the surface, and
how to prescribe the jumps of a real function across the seams. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Function Set Topology
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- The sides of a polygon come in pairs, one for each label below `L`. The first side of each
pair points forward; the second sides all point in the same direction. -/
structure Seams (w : Word) (L : ℕ) (first second : ℕ → ℕ) (dir : Bool) : Prop where
  at_first : ∀ c < L, w[first c]? = some ⟨c,true⟩
  at_second : ∀ c < L, w[second c]? = some ⟨c,dir⟩
  only : ∀ i c b, w[i]? = some ⟨c,b⟩ →
    c < L ∧ ((i = first c ∧ b = true) ∨ (i = second c ∧ b = dir))

namespace Seams
variable {w : Word} {L : ℕ} {first second : ℕ → ℕ} {dir : Bool} {Z : Type*} [TopologicalSpace Z]

lemma meet (S : Seams w L first second dir) {c : ℕ} (hc : c < L) (t : I) :
    tile [w] 0 (side w.length (first c) t) = tile [w] 0 (side w.length (second c) (toward dir t)) := by
  have r := tile_reads [w] 0
  refine ((r.at (S.at_first c hc) t).trans ?_).trans (r.at (S.at_second c hc) (toward dir t)).symm
  rw [toward_twice,toward_true]

lemma descend (S : Seams w L first second dir) (g : C(D,Z))
    (h : ∀ c < L, ∀ t, g (side w.length (second c) (toward dir t)) = g (side w.length (first c) t)) :
    ∃ f : C(Pasted [w],Z), ∀ z, f (tile [w] 0 z) = g z := by
  have rd : Reads w g (fun c t => g (side w.length (first c) t)) := reads_of (by
    intro i c b hi t
    obtain ⟨hc,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := S.only i c b hi
    · rfl
    · rw [← h c hc,toward_twice])
  exact ⟨paste [w] (fun _ => g) _ (by intro j; obtain rfl := Subsingleton.elim (α := Fin 1) j 0; exact rd),
    fun z => rfl⟩

end Seams

lemma tile_onto (w : Word) (x : Pasted [w]) : ∃ z, tile [w] 0 z = x := by
  obtain ⟨j,z,h⟩ := tile_cover [w] x
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  exact ⟨z,h⟩

/-- A closed path of real numbers extends from the rim to the whole polygon. -/
lemma fill {N : ℕ} (hN : 0 < N) (G : ℝ → ℝ) (hG : Continuous G) (closed : G 0 = G N) :
    ∃ H : C(D,ℝ), ∀ x : ℝ, 0 ≤ x → x ≤ N → H (post N x) = G x := by
  obtain ⟨γ,hγ⟩ := weave hN G hG closed
  have emb : IsClosedEmbedding Chapter01.rim := rim_cont.isClosedEmbedding rim_inj
  obtain ⟨H,hH⟩ := γ.exists_extension emb
  refine ⟨H,fun x h0 h1 => ?_⟩
  rw [← hγ x h0 h1]
  exact DFunLike.congr_fun hH (Wrap (x/N))

/-- Climb from zero to one over the unit interval. -/
def climb (s : ℝ) : ℝ := max 0 (min 1 s)

@[fun_prop] lemma climb_cont : Continuous climb := by unfold climb; fun_prop
lemma climb_low {s : ℝ} (h : s ≤ 0) : climb s = 0 :=
  max_eq_left ((min_le_right _ _).trans h)
lemma climb_high {s : ℝ} (h : 1 ≤ s) : climb s = 1 := by
  rw [climb,min_eq_left h]; norm_num
lemma climb_mid {s : ℝ} (h : 0 ≤ s) (k : s ≤ 1) : climb s = s := by
  rw [climb,min_eq_right k,max_eq_right h]

lemma crosscap_seams (n : ℕ) : Seams (CrosscapWord n) n (fun c => 2*c) (fun c => 2*c+1) true := by
  refine ⟨fun c h => (crosscap_get h).1,fun c h => (crosscap_get h).2,fun i c b hi => ?_⟩
  have hl := get_lt hi
  rw [crosscap_length] at hl
  rcases Nat.even_or_odd' i with ⟨k,rfl | rfl⟩
  · have := (crosscap_get (show k < n by omega)).1
    rw [hi] at this; cases this
    exact ⟨by omega,.inl ⟨rfl,rfl⟩⟩
  · have := (crosscap_get (show k < n by omega)).2
    rw [hi] at this; cases this
    exact ⟨by omega,.inr ⟨rfl,rfl⟩⟩

lemma handle_seams (n : ℕ) : Seams (HandleWord n) (2*n) (fun c => 4*(c/2)+c%2)
    (fun c => 4*(c/2)+c%2+2) false := by
  refine ⟨fun c h => ?_,fun c h => ?_,fun i c b hi => ?_⟩
  · obtain ⟨h0,h1,h2,h3⟩ := handle_get (show c/2 < n by omega)
    rcases Nat.mod_two_eq_zero_or_one c with e | e <;> simp only [e]
    · rw [add_zero,h0]; congr 2; omega
    · rw [h1]; congr 2; omega
  · obtain ⟨h0,h1,h2,h3⟩ := handle_get (show c/2 < n by omega)
    rcases Nat.mod_two_eq_zero_or_one c with e | e <;> simp only [e]
    · rw [add_zero,h2]; congr 2; omega
    · rw [show 4*(c/2)+1+2 = 4*(c/2)+3 by rfl,h3]; congr 2; omega
  · have hl := get_lt hi
    rw [handle_length] at hl
    obtain ⟨h0,h1,h2,h3⟩ := handle_get (show i/4 < n by omega)
    have hr : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hq : i = 4*(i/4) + i%4 := (Nat.div_add_mod i 4).symm
    interval_cases hm : i % 4
    · rw [hq,add_zero,h0] at hi; cases hi
      exact ⟨by omega,.inl ⟨by omega,rfl⟩⟩
    · rw [hq,h1] at hi; cases hi
      exact ⟨by omega,.inl ⟨by omega,rfl⟩⟩
    · rw [hq,h2] at hi; cases hi
      exact ⟨by omega,.inr ⟨by omega,rfl⟩⟩
    · rw [hq,h3] at hi; cases hi
      exact ⟨by omega,.inr ⟨by omega,rfl⟩⟩

lemma sphere_seams : Seams [Mark.mk 0 true,Mark.mk 0 false] 1 (fun _ => 0) (fun _ => 1) false := by
  refine ⟨fun c h => ?_,fun c h => ?_,fun i c b hi => ?_⟩
  · obtain rfl : c = 0 := by omega
    rfl
  · obtain rfl : c = 0 := by omega
    rfl
  · rcases i with _ | _ | i
    · cases hi; exact ⟨one_pos,.inl ⟨rfl,rfl⟩⟩
    · cases hi; exact ⟨one_pos,.inr ⟨rfl,rfl⟩⟩
    · simp at hi

/-- On the crosscap polygon the jumps can be anything with total zero. -/
lemma crosscap_jumps {n : ℕ} (hn : 0 < n) (x : ℕ → ℤ) (hx : ∑ c ∈ Finset.range n, x c = 0) :
    ∃ H : C(D,ℝ), ∀ c < n, ∀ t : I, H (side (2*n) (2*c+1) t) = H (side (2*n) (2*c) t) + x c := by
  let G : ℝ → ℝ := fun s => ∑ j ∈ Finset.range n, (x j : ℝ) * (climb (s-2*j) + climb (s-2*j-1))
  have hG : Continuous G := by unfold G; fun_prop
  have G0 : G 0 = 0 := Finset.sum_eq_zero fun j _ => by
    rw [climb_low (by have := Nat.cast_nonneg (α := ℝ) j; linarith),
      climb_low (by have := Nat.cast_nonneg (α := ℝ) j; linarith)]; ring
  have G1 : G (2*n : ℕ) = 0 := by
    have : G (2*n : ℕ) = ∑ j ∈ Finset.range n, (x j : ℝ) * 2 := Finset.sum_congr rfl fun j hj => by
      have h : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
      push_cast
      rw [climb_high (by linarith),climb_high (by linarith)]; norm_num
    rw [this,← Finset.sum_mul]
    have : ∑ c ∈ Finset.range n, (x c : ℝ) = 0 := by exact_mod_cast hx
    rw [this,zero_mul]
  obtain ⟨H,hH⟩ := fill (N := 2*n) (by omega) G hG (G0.trans G1.symm)
  refine ⟨H,fun c hc t => ?_⟩
  have b1 := side_bounds (m := 2*n) (i := 2*c+1) (by omega) t
  have b0 := side_bounds (m := 2*n) (i := 2*c) (by omega) t
  rw [side,side,hH _ b1.1 b1.2,hH _ b0.1 b0.2,← sub_eq_iff_eq_add']
  unfold G
  rw [← Finset.sum_sub_distrib]
  have t0 := t.property.1
  have t1 := t.property.2
  have each : ∀ j ∈ Finset.range n, (x j : ℝ) * (climb (((2*c+1 : ℕ):ℝ)+t.val-2*j) +
      climb (((2*c+1 : ℕ):ℝ)+t.val-2*j-1)) - (x j : ℝ) * (climb (((2*c : ℕ):ℝ)+t.val-2*j) +
      climb (((2*c : ℕ):ℝ)+t.val-2*j-1)) = if c = j then (x j : ℝ) else 0 := by
    intro j _
    push_cast
    rcases lt_trichotomy c j with h | rfl | h
    · have : (c:ℝ)+1 ≤ j := by exact_mod_cast h
      rw [if_neg h.ne,climb_low (by linarith),climb_low (by linarith),climb_low (by linarith),
        climb_low (by linarith)]; ring
    · rw [if_pos rfl,climb_high (by linarith),climb_mid (by linarith) (by linarith),
        climb_mid (by linarith) (by linarith),climb_low (by linarith)]; ring
    · have : (j:ℝ)+1 ≤ c := by exact_mod_cast h
      rw [if_neg h.ne',climb_high (by linarith),climb_high (by linarith),climb_high (by linarith),
        climb_high (by linarith)]; ring
  rw [Finset.sum_congr rfl each,Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr hc)]

/-- On the handle polygon the jumps can be anything. -/
lemma handle_jumps {n : ℕ} (hn : 0 < n) (x : ℕ → ℤ) :
    ∃ H : C(D,ℝ), ∀ c < 2*n, ∀ t : I, H (side (4*n) (4*(c/2)+c%2+2) (unitInterval.symm t)) =
      H (side (4*n) (4*(c/2)+c%2) t) + x c := by
  let K : ℕ → ℝ → ℝ := fun j s => -(x (2*j+1) : ℝ) * (climb (s-4*j) - climb (s-4*j-2)) +
    (x (2*j) : ℝ) * (climb (s-4*j-1) - climb (s-4*j-3))
  let G : ℝ → ℝ := fun s => ∑ j ∈ Finset.range n, K j s
  have hG : Continuous G := by unfold G K; fun_prop
  have low (j : ℕ) (s : ℝ) (h : s ≤ 4*j) : K j s = 0 := by
    unfold K
    rw [climb_low (by linarith),climb_low (by linarith),climb_low (by linarith),
      climb_low (by linarith)]; ring
  have high (j : ℕ) (s : ℝ) (h : 4*j+4 ≤ s) : K j s = 0 := by
    unfold K
    rw [climb_high (by linarith),climb_high (by linarith),climb_high (by linarith),
      climb_high (by linarith)]; ring
  have G0 : G 0 = 0 := Finset.sum_eq_zero fun j _ => low j 0 (by positivity)
  have G1 : G (4*n : ℕ) = 0 := Finset.sum_eq_zero fun j hj => high j _ (by
    have h : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    push_cast; linarith)
  obtain ⟨H,hH⟩ := fill (N := 4*n) (by omega) G hG (G0.trans G1.symm)
  have only (i : ℕ) (hi : i < n) (s : ℝ) (h0 : 4*i ≤ s) (h1 : s ≤ 4*i+4) : G s = K i s := by
    refine Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) fun j _ hj => ?_
    rcases lt_or_gt_of_ne hj with h | h
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      exact high j s (by linarith)
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      exact low j s (by linarith)
  refine ⟨H,fun c hc t => ?_⟩
  have hr := Nat.mod_lt c (show 0 < 2 by norm_num)
  have b1 := side_bounds (m := 4*n) (i := 4*(c/2)+c%2+2) (by omega) (unitInterval.symm t)
  have b0 := side_bounds (m := 4*n) (i := 4*(c/2)+c%2) (by omega) t
  have t0 := t.property.1
  have t1 := t.property.2
  have hc' := Nat.div_add_mod c 2
  have hi : c/2 < n := by omega
  rw [side,side,hH _ b1.1 b1.2,hH _ b0.1 b0.2]
  rw [unitInterval.coe_symm_eq]
  generalize c/2 = i at *
  rcases Nat.mod_two_eq_zero_or_one c with e | e <;> rw [e] at hc' ⊢ <;> subst hc' <;> push_cast <;>
    rw [only i hi _ (by linarith) (by linarith),only i hi _ (by linarith) (by linarith)] <;>
    unfold K
  · rw [climb_high (by linarith),climb_mid (by linarith) (by linarith),climb_high (by linarith),
      climb_low (by linarith),climb_mid (s := (4*i+0+t.val)-4*i) (by linarith) (by linarith),
      climb_low (by linarith),climb_low (by linarith),climb_low (by linarith)]
    simp only [add_zero]
    ring
  · rw [climb_high (by linarith),climb_high (by linarith),climb_high (by linarith),
      climb_mid (by linarith) (by linarith),climb_high (by linarith),
      climb_low (by linarith),climb_mid (by linarith) (by linarith),climb_low (by linarith)]
    ring

/-- Across a doubled letter the same jump is met twice on the way round, so the jumps of a
function on the crosscap polygon have total zero. -/
lemma crosscap_sum {K : Type*} [Field K] (two : (2:K) ≠ 0) {n : ℕ} (hn : 0 < n) (h : D → K)
    (κ : ℕ → K)
    (jump : ∀ c < n, ∀ t : I, h (side (2*n) (2*c+1) t) = h (side (2*n) (2*c) t) + κ c) :
    ∑ c ∈ Finset.range n, κ c = 0 := by
  have start (i : ℕ) : side (2*n) i 0 = post (2*n) i := by simp [side]
  have stop (i : ℕ) : side (2*n) i 1 = post (2*n) ((i+1 : ℕ) : ℝ) := by simp [side]
  have climbs : ∀ k ≤ n, h (post (2*n) ((2*k : ℕ) : ℝ)) =
      h (post (2*n) 0) + 2 * ∑ c ∈ Finset.range k, κ c := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have a := jump k (by omega) 0
      have b := jump k (by omega) 1
      rw [start,start] at a
      rw [stop,stop] at b
      rw [show 2*(k+1) = 2*k+1+1 by ring,b,a,ih (by omega),Finset.sum_range_succ]
      ring
  have e := climbs n le_rfl
  rw [post_period (N := 2*n) (by omega)] at e
  have : (2:K) * ∑ c ∈ Finset.range n, κ c = 0 := by
    have := e.symm; rwa [add_eq_left] at this
  exact (mul_eq_zero.mp this).resolve_left two

lemma crosscap_total {n : ℕ} (hn : 0 < n) (h : D → ℂ) (κ : ℕ → ℂ)
    (jump : ∀ c < n, ∀ t : I, h (side (2*n) (2*c+1) t) = h (side (2*n) (2*c) t) + κ c) :
    ∑ c ∈ Finset.range n, κ c = 0 := crosscap_sum two_ne_zero hn h κ jump

end
end Kinsey.TopologyOfSurfaces.Chapter05
