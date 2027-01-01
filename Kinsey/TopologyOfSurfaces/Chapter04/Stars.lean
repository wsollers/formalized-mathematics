import Kinsey.TopologyOfSurfaces.Chapter04.MeshSpace
import Kinsey.TopologyOfSurfaces.Chapter04.Arcs
import Kinsey.TopologyOfSurfaces.Chapter04.Sums

/-! The triangles around a vertex, met in cyclic order, fill a disc with the vertex at its
center. Removing the open star of the vertex removes the interior of that disc. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function
noncomputable section

private abbrev D := Chapter01.Disc

/-- The triangles at `c` are `c, u 0, u 1`, then `c, u 1, u 2`, and so on around to `u k = u 0`. -/
structure Fan {I V : Type*} [DecidableEq V] (L : I → Finset V) (c : V) (k : ℕ) (u : ℕ → V) : Prop where
  three : 3 ≤ k
  inj : ∀ i < k, ∀ j < k, u i = u j → i = j
  close : u k = u 0
  away : ∀ i < k, u i ≠ c
  here : ∀ i < k, ∃ j, L j = {c,u i,u (i+1)}
  all : ∀ j, c ∈ L j → ∃ i < k, L j = {c,u i,u (i+1)}

/-- The point that divides the outer side number `i` in the ratio `t`. -/
private def spotOn {n : ℕ} (u : ℕ → Fin n) (i : ℕ) (t : ℝ) : Fin n → ℝ :=
  Pi.single (u i) (1-t) + Pi.single (u (i+1)) t

private def tents {n : ℕ} (k : ℕ) (u : ℕ → Fin n) (x : ℝ) : Fin n → ℝ :=
  ∑ j ∈ Finset.range (k+1), Pi.single (u j) (max 0 (1-|x-j|))

private lemma tents_cont {n : ℕ} (k : ℕ) (u : ℕ → Fin n) : Continuous (tents k u) := by
  unfold tents
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_single (u j)).comp (by fun_prop)

private lemma tents_at {n k : ℕ} (u : ℕ → Fin n) {i : ℕ} (hi : i < k) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    tents k u (i+t) = spotOn u i t := by
  unfold tents spotOn
  rw [Finset.sum_eq_add i (i+1) (by omega)]
  · congr 2
    · rw [add_sub_cancel_left,abs_of_nonneg t0,max_eq_right (by linarith)]
    · rw [show (i:ℝ)+t-((i+1 : ℕ) : ℝ) = -(1-t) by push_cast; ring,abs_neg,abs_of_nonneg (by linarith),
        max_eq_right (by linarith)]
      ring
  · intro j _ hj
    have : 1 ≤ |(i:ℝ)+t-j| := by
      rcases lt_or_gt_of_ne hj.1 with h | h
      · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
      · have : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
        exact le_trans (by linarith) (neg_le_abs _)
    rw [max_eq_left (by linarith)]
    exact Pi.single_zero _
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

section
variable {m n : ℕ} {L : Mesh m n} {c : Fin n} {k : ℕ} {u : ℕ → Fin n}

private lemma Fan.next (h : Fan L c k u) {i j : ℕ} (hi : i < k) (hj : j < k)
    (e : u (i+1) = u j) : j = i+1 ∨ (i+1 = k ∧ j = 0) := by
  rcases Nat.lt_or_ge (i+1) k with h' | h'
  · exact Or.inl (h.inj _ h' _ hj e).symm
  · have : i+1 = k := by omega
    rw [this,h.close] at e
    exact Or.inr ⟨this,(h.inj _ (by have := h.three; omega) _ hj e).symm⟩

private lemma Fan.step (h : Fan L c k u) {i : ℕ} (hi : i < k) : u (i+1) ≠ u i := by
  intro e
  have := h.three
  rcases h.next hi hi e with h | h <;> omega

private lemma Fan.outer (h : Fan L c k u) {i : ℕ} (hi : i < k) : u (i+1) ≠ c := by
  rcases Nat.lt_or_ge (i+1) k with h' | h'
  · exact h.away _ h'
  · have : i+1 = k := by omega
    rw [this,h.close]
    exact h.away _ (by have := h.three; omega)

private lemma Fan.wrap (h : Fan L c k u) {i j : ℕ} (hi : i < k) (hj : j < k) (e : u (i+1) = u j) :
    Wrap (((i+1 : ℕ) : ℝ)/k) = Wrap ((j : ℝ)/k) := by
  rcases h.next hi hj e with rfl | ⟨h1,rfl⟩
  · rfl
  · have : (k : ℝ) ≠ 0 := by have := h.three; positivity
    rw [h1,div_self this,Nat.cast_zero,zero_div,p057_l18.1,p057_l18.2.2.2.1]

private lemma spot_center (h : Fan L c k u) {i : ℕ} (hi : i < k) (t : ℝ) : spotOn u i t c = 0 := by
  simp [spotOn,(h.away i hi).symm,(h.outer hi).symm]

private lemma spot_low (h : Fan L c k u) {i : ℕ} (hi : i < k) (t : ℝ) : spotOn u i t (u i) = 1-t := by
  simp [spotOn,(h.step hi).symm]

private lemma spot_high (h : Fan L c k u) {i : ℕ} (hi : i < k) (t : ℝ) : spotOn u i t (u (i+1)) = t := by
  simp [spotOn,h.step hi]

private lemma spot_off {i : ℕ} {t : ℝ} {v : Fin n} (h1 : v ≠ u i) (h2 : v ≠ u (i+1)) :
    spotOn u i t v = 0 := by simp [spotOn,h1,h2]

private lemma spot_inj (h : Fan L c k u) {i j : ℕ} (hi : i < k) (hj : j < k) {t s : ℝ}
    (e : spotOn u i t = spotOn u j s) : Wrap ((i+t)/k) = Wrap ((j+s)/k) := by
  have three := h.three
  by_cases ij : i = j
  · subst j
    have := congrFun e (u (i+1))
    rw [spot_high h hi,spot_high h hi] at this
    rw [this]
  have a := congrFun e (u i)
  have b := congrFun e (u (i+1))
  rw [spot_low h hi] at a
  rw [spot_high h hi] at b
  have ne1 : u i ≠ u j := fun x => ij (h.inj _ hi _ hj x)
  have ne2 : u (i+1) ≠ u (j+1) := by
    intro x
    have w : ∀ a < k, a+1 = k ∨ a+1 < k := by omega
    rcases w i hi with p | p <;> rcases w j hj with q | q
    · omega
    · rw [p,h.close] at x; have := h.inj _ (by omega) _ q x; omega
    · rw [q,h.close] at x; have := h.inj _ p _ (by omega) x; omega
    · have := h.inj _ p _ q x; omega
  by_cases c1 : u (j+1) = u i
  · have c2 : u (i+1) ≠ u j := by
      intro x
      rcases h.next hi hj x with p | p <;> rcases h.next hj hi c1 with q | q <;> omega
    rw [c1.symm,spot_high h hj] at a
    rw [spot_off c2 ne2] at b
    have w := h.wrap hj hi c1
    rw [b,← a,b]
    push_cast at w
    simpa using w.symm
  · rw [spot_off ne1 (Ne.symm c1)] at a
    by_cases c2 : u (i+1) = u j
    · rw [c2,spot_low h hj] at b
      have w := h.wrap hi hj c2
      have t1 : t = 1 := by linarith
      have s0 : s = 0 := by linarith
      rw [t1,s0]
      push_cast at w
      simpa using w
    · rw [spot_off c2 ne2] at b
      linarith

/-- The closed star of a vertex with a cyclic fan is a disc centered at that vertex. The open
star corresponds to the open disc. -/
theorem Fan.disc (h : Fan L c k u) : ∃ F : C(D,MeshSpace L), Injective F ∧
    (∀ z, (F z).val c = 1-‖z.val‖) ∧
    range F = {w | ∃ j, c ∈ L j ∧ ∀ v, v ∉ L j → w.val v = 0} := by
  have three := h.three
  have k0 : (0:ℝ) < k := by positivity
  have hk : 0 < k := by omega
  have first : tents k u 0 = Pi.single (u 0) 1 := by
    have := tents_at u hk (le_refl (0:ℝ)) zero_le_one
    rw [Nat.cast_zero,add_zero] at this
    rw [this]
    simp [spotOn]
  have last : tents k u k = Pi.single (u 0) 1 := by
    have := tents_at u (show k-1 < k by omega) zero_le_one (le_refl (1:ℝ))
    rw [show ((k-1 : ℕ) : ℝ)+1 = k by rw [Nat.cast_sub (by omega)]; push_cast; ring] at this
    rw [this]
    simp [spotOn,show k-1+1 = k by omega,h.close]
  obtain ⟨γ,hγ⟩ := weave hk (tents k u) (tents_cont k u) (first.trans last.symm)
  have place (z : Circle) : ∃ i < k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = Wrap ((i+t)/k) := by
    obtain ⟨x,x0,x1,hx⟩ := rim_position hk z
    have hz := (rim_inj hx).symm
    rcases lt_or_eq_of_le x1 with h1 | h1
    · refine ⟨⌊x⌋₊,(Nat.floor_lt x0).mpr h1,x-⌊x⌋₊,?_,?_,by rw [hz]; congr 2; ring⟩
      · linarith [Nat.floor_le x0]
      · linarith [Nat.lt_floor_add_one x]
    · refine ⟨k-1,by omega,1,zero_le_one,le_refl _,?_⟩
      rw [hz,h1,Nat.cast_sub (by omega)]
      push_cast
      congr 2; ring
  have val {i : ℕ} (hi : i < k) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
      γ (Wrap ((i+t)/k)) = spotOn u i t := by
    have : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    rw [hγ _ (by positivity) (by linarith),tents_at u hi t0 t1]
  let P : C(Cylinder,D) := ⟨polar,polar_cont⟩
  have hP : IsQuotientMap P := IsQuotientMap.of_surjective_continuous polar_surj polar_cont
  let G : C(Cylinder,Fin n → ℝ) :=
    ⟨fun p => (Pi.single c (1-p.2.val) : Fin n → ℝ) + p.2.val • γ p.1,by
      have : Continuous fun p : Cylinder => (1-p.2.val : ℝ) := by fun_prop
      have a : Continuous fun p : Cylinder => (Pi.single c (1-p.2.val) : Fin n → ℝ) :=
        (continuous_single (A := fun _ => ℝ) c).comp this
      have b : Continuous fun p : Cylinder => p.2.val • γ p.1 := by fun_prop
      exact a.add b⟩
  have comp : ∀ p q, P p = P q → G p = G q := by
    rintro ⟨z,r⟩ ⟨w,s⟩ e
    have hr : r = s := by
      apply Subtype.ext
      rw [← polar_norm (z,r),← polar_norm (w,s)]
      exact congrArg (fun x : D => ‖x.val‖) e
    subst s
    by_cases h' : r.val = 0
    · change (Pi.single c (1-r.val) : Fin n → ℝ) + r.val • γ z = Pi.single c (1-r.val) + r.val • γ w
      rw [h',zero_smul,zero_smul]
    · have e : (r.val : ℂ) * z = r.val * w := by
        simpa [P,polar] using congrArg (fun x : D => x.val) e
      have : z = w := Subtype.ext (mul_left_cancel₀ (by exact_mod_cast h') e)
      rw [this]
  let E := hP.lift G comp
  have hE (p : Cylinder) : E (polar p) = G p := DFunLike.congr_fun (hP.lift_comp G comp) p
  have center (z : Circle) : γ z c = 0 := by
    obtain ⟨i,hi,t,t0,t1,rfl⟩ := place z
    rw [val hi t0 t1,spot_center h hi]
  have gc (p : Cylinder) : G p c = 1-p.2.val := by
    change ((Pi.single c (1-p.2.val) : Fin n → ℝ) + p.2.val • γ p.1) c = _
    simp [center]
  have mem (x : D) : ∃ j, c ∈ L j ∧ (∀ v, v ∉ L j → E x v = 0) ∧ (∀ v, 0 ≤ E x v) ∧ ∑ v, E x v = 1 := by
    obtain ⟨⟨z,r⟩,rfl⟩ := polar_surj x
    obtain ⟨i,hi,t,t0,t1,rfl⟩ := place z
    obtain ⟨j,hj⟩ := h.here i hi
    have r0 := r.property.1
    have r1 := r.property.2
    have e : E (polar (Wrap ((i+t)/k),r)) = Pi.single c (1-r.val) + r.val • spotOn u i t := by
      rw [hE,← val hi t0 t1]; rfl
    refine ⟨j,by rw [hj]; simp,?_,?_,?_⟩
    · intro v hv
      rw [hj] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      rw [e]
      simp [spot_off hv.2.1 hv.2.2,hv.1]
    · intro v
      rw [e]
      have a : 0 ≤ (Pi.single c (1-r.val) : Fin n → ℝ) v := by
        rw [Pi.single_apply]; split_ifs <;> linarith
      have b : 0 ≤ spotOn u i t v := by
        simp only [spotOn,Pi.add_apply,Pi.single_apply]
        split_ifs <;> linarith
      exact add_nonneg a (mul_nonneg r0 b)
    · rw [e]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,spotOn,
        Finset.sum_pi_single',Finset.mem_univ,if_true]
      ring
  refine ⟨⟨fun x => ⟨E x,(mem x).choose_spec.2.2.1,⟨_,(mem x).choose_spec.2.1⟩,(mem x).choose_spec.2.2.2⟩,
    E.continuous.subtype_mk _⟩,?_,?_,?_⟩
  · intro x y e
    replace e : E x = E y := congrArg (fun w : MeshSpace L => w.val) e
    obtain ⟨⟨z,r⟩,rfl⟩ := polar_surj x
    obtain ⟨⟨w,s⟩,rfl⟩ := polar_surj y
    rw [hE,hE] at e
    have hr : r = s := by
      have := congrFun e c
      rw [gc,gc] at this
      exact Subtype.ext (by dsimp only at this; linarith)
    subst s
    by_cases h' : r.val = 0
    · apply Subtype.ext
      simp [polar,h']
    · have e' := add_left_cancel
        (show (Pi.single c (1-r.val) : Fin n → ℝ) + r.val • γ z = Pi.single c (1-r.val) + r.val • γ w from e)
      have e' := smul_right_injective (Fin n → ℝ) h' e'
      obtain ⟨i,hi,t,t0,t1,rfl⟩ := place z
      obtain ⟨j,hj,s,s0,s1,rfl⟩ := place w
      rw [val hi t0 t1,val hj s0 s1] at e'
      rw [spot_inj h hi hj e']
  · intro x
    obtain ⟨p,rfl⟩ := polar_surj x
    change E (polar p) c = _
    rw [hE,gc,polar_norm]
  · apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨j,a,b,_⟩ := mem x
      exact ⟨j,a,b⟩
    · rintro w ⟨j,hc,off⟩
      obtain ⟨i,hi,hj⟩ := h.all j hc
      have nn := w.property.1
      have tot := w.property.2.2
      have total : w.val c + w.val (u i) + w.val (u (i+1)) = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (L j)) fun v _ hv => off v hv,hj,
          Finset.sum_insert (by simp [(h.away i hi).symm,(h.outer hi).symm]),
          Finset.sum_pair (h.step hi).symm,← add_assoc] at tot
        exact tot
      have a := nn c
      have b := nn (u i)
      have d := nn (u (i+1))
      let r : unitInterval := ⟨1-w.val c,by linarith,by linarith⟩
      have back (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (q : r.val * (1-t) = w.val (u i))
          (q' : r.val * t = w.val (u (i+1))) : ∃ x, E x = w.val := by
        refine ⟨polar (Wrap ((i+t)/k),r),?_⟩
        rw [hE]
        change (Pi.single c (1-r.val) : Fin n → ℝ) + r.val • γ (Wrap ((i+t)/k)) = _
        rw [val hi t0 t1]
        funext v
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        by_cases v1 : v = c
        · subst v
          rw [spot_center h hi]; simp [r]
        rw [Pi.single_eq_of_ne v1,zero_add]
        by_cases v2 : v = u i
        · rw [v2,spot_low h hi,q]
        by_cases v3 : v = u (i+1)
        · rw [v3,spot_high h hi,q']
        rw [spot_off v2 v3,mul_zero,off v (by rw [hj]; simp [v1,v2,v3])]
      have found : ∃ x, E x = w.val := by
        by_cases r0 : r.val = 0
        · have : 1-w.val c = 0 := r0
          exact back 0 (le_refl _) zero_le_one (by rw [r0]; linarith) (by rw [r0]; linarith)
        · have rp : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm r0)
          have rr : r.val = 1-w.val c := rfl
          refine back (w.val (u (i+1)) / r.val) (by positivity) ((div_le_one rp).mpr (by linarith)) ?_ ?_
          · field_simp; linarith
          · field_simp
      obtain ⟨x,hx⟩ := found
      exact ⟨x,Subtype.ext hx⟩

/-- The star as a patch: its core consists of the points that use the vertex. -/
lemma Fan.patch (h : Fan L c k u) : ∃ p : Patch (MeshSpace L), p.core = {w | 0 < w.val c} ∧
    range p.map = {w | ∃ j, c ∈ L j ∧ ∀ v, v ∉ L j → w.val v = 0} := by
  obtain ⟨F,inj,mid,full⟩ := h.disc
  have core : F '' {z | ‖z.val‖ < 1} = {w | 0 < w.val c} := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change 0 < (F z).val c
      rw [mid]; exact sub_pos.mpr hz
    · intro w hw
      obtain ⟨j,off⟩ := w.property.2.1
      have : w ∈ range F := by
        rw [full]
        exact ⟨j,by by_contra hc; exact hw.ne' (off c hc),off⟩
      obtain ⟨z,rfl⟩ := this
      refine ⟨z,?_,rfl⟩
      have : 0 < (F z).val c := hw
      rw [mid] at this
      exact sub_pos.mp this
  refine ⟨⟨F,(F.continuous.isClosedEmbedding inj).isEmbedding,?_⟩,core,full⟩
  rw [core]
  exact isOpen_lt continuous_const ((continuous_apply c).comp continuous_subtype_val)

end

/-- Filling boundary circuits with cones and then removing the open cones again changes nothing.
The last `h` vertices of `L'` are the cone points. -/
theorem uncapped {m n m' h : ℕ} (L : Mesh m n) (L' : Mesh m' (n+h)) (k : Fin h → ℕ) (u : Fin h → ℕ → Fin (n+h))
    (fan : ∀ a, Fan L' (Fin.natAdd n a) (k a) (u a))
    (old : ∀ i, ∃ j, ∀ v ∈ L i, Fin.castAdd h v ∈ L' j)
    (new : ∀ j, ∃ i, ∀ v, Fin.castAdd h v ∈ L' j → v ∈ L i)
    (apart : ∀ i j a b, Fin.natAdd n a ∈ L' i → Fin.natAdd n b ∈ L' j → a ≠ b → Disjoint (L' i) (L' j)) :
    ∃ p : Fin h → Patch (MeshSpace L'),
      Pairwise (fun a b => Disjoint (range (p a).map) (range (p b).map)) ∧
      Nonempty (MeshSpace L ≃ₜ ↥((⋃ a, (p a).core)ᶜ)) := by
  choose p core full using fun a => (fan a).patch
  refine ⟨p,?_,?_⟩
  · intro a b ab
    rw [full,full,Set.disjoint_left]
    rintro w ⟨i,hi,off⟩ ⟨j,hj,off'⟩
    have dis := apart i j a b hi hj ab
    have z : ∀ v, w.val v = 0 := fun v => by
      by_cases hv : v ∈ L' i
      · exact off' v (Finset.disjoint_left.mp dis hv)
      · exact off v hv
    have := w.property.2.2
    simp [z] at this
  have out (w : MeshSpace L') : w ∈ (⋃ a, (p a).core)ᶜ ↔ ∀ a : Fin h, w.val (Fin.natAdd n a) = 0 := by
    simp only [mem_compl_iff,mem_iUnion,not_exists,core,mem_setOf_eq,not_lt]
    exact forall_congr' fun a => ⟨fun q => le_antisymm q (w.property.1 _),fun q => q.le⟩
  let wide (w : Fin n → ℝ) : Fin (n+h) → ℝ := Fin.append w fun _ => 0
  have wl (w v) : wide w (Fin.castAdd h v) = w v := Fin.append_left _ _ _
  have wr (w v) : wide w (Fin.natAdd n v) = 0 := Fin.append_right _ _ _
  have wc : Continuous wide := continuous_pi fun v => by
    induction v using Fin.addCases with
    | left v => simp only [wl]; exact continuous_apply v
    | right v => simp only [wr]; exact continuous_const
  have good (w : MeshSpace L) : (∀ v, 0 ≤ wide w.val v) ∧ OnMesh L' (wide w.val) ∧ ∑ v, wide w.val v = 1 := by
    refine ⟨fun v => ?_,?_,?_⟩
    · induction v using Fin.addCases with
      | left v => rw [wl]; exact w.property.1 v
      | right v => rw [wr]
    · obtain ⟨i,off⟩ := w.property.2.1
      obtain ⟨j,hj⟩ := old i
      refine ⟨j,fun v hv => ?_⟩
      induction v using Fin.addCases with
      | left v => rw [wl]; exact off v fun q => hv (hj v q)
      | right v => exact wr _ _
    · rw [Fin.sum_univ_add]
      simp only [wl,wr,Finset.sum_const_zero,add_zero]
      exact w.property.2.2
  have thin (w : ↥((⋃ a, (p a).core)ᶜ)) : (∀ v, 0 ≤ w.val.val (Fin.castAdd h v)) ∧
      OnMesh L (fun v => w.val.val (Fin.castAdd h v)) ∧ ∑ v, w.val.val (Fin.castAdd h v) = 1 := by
    refine ⟨fun v => w.val.property.1 _,?_,?_⟩
    · obtain ⟨j,off⟩ := w.val.property.2.1
      obtain ⟨i,hi⟩ := new j
      exact ⟨i,fun v hv => off _ fun q => hv (hi v q)⟩
    · have := w.val.property.2.2
      rw [Fin.sum_univ_add] at this
      simpa [(out w.val).mp w.property] using this
  exact ⟨{
    toFun := fun w => ⟨⟨wide w.val,good w⟩,(out _).mpr fun a => wr _ _⟩
    invFun := fun w => ⟨fun v => w.val.val (Fin.castAdd h v),thin w⟩
    left_inv := fun w => Subtype.ext (funext fun v => wl _ _)
    right_inv := fun w => by
      apply Subtype.ext; apply Subtype.ext; funext v
      change wide _ v = _
      induction v using Fin.addCases with
      | left v => exact wl _ _
      | right v => rw [wr]; exact ((out w.val).mp w.property v).symm
    continuous_toFun := ((wc.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
      exact (continuous_apply (Fin.castAdd h v)).comp (continuous_subtype_val.comp continuous_subtype_val) }⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
