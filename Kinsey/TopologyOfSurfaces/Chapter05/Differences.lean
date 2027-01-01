import Kinsey.TopologyOfSurfaces.Chapter05.Distinct

/-! Two-point functions that add up on small sets, modulo differences of one-point functions.
They form a vector space attached to a topological space, which counts its independent loops
without any reference to a triangulation. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Differences
open Topology Filter Set Function
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {K : Type*} [Field K]

/-- Additive on all triples of nearby points. -/
def Additive (s : X → X → K) : Prop :=
  ∀ x, ∃ N ∈ 𝓝 x, ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, s a b + s b c = s a c

/-- Zero on all pairs of nearby points. -/
def Flat (s : X → X → K) : Prop := ∀ x, ∃ N ∈ 𝓝 x, ∀ a ∈ N, ∀ b ∈ N, s a b = 0

def diff (g : X → K) : X → X → K := fun a b => g b - g a

/-- Nearby values are the differences of `g`. -/
def Primitive (g : X → K) (s : X → X → K) : Prop := Flat (fun a b => s a b - (g b - g a))

variable (X K) in
def Closed : Submodule K (X → X → K) where
  carrier := {s | Additive s}
  zero_mem' x := ⟨univ,univ_mem,fun _ _ _ _ _ _ => add_zero _⟩
  add_mem' {s t} hs ht x := by
    obtain ⟨N,hN,h⟩ := hs x
    obtain ⟨M,hM,k⟩ := ht x
    refine ⟨N ∩ M,inter_mem hN hM,fun a ha b hb c hc => ?_⟩
    have u := h a ha.1 b hb.1 c hc.1
    have v := k a ha.2 b hb.2 c hc.2
    simp only [Pi.add_apply]
    rw [← u,← v]; ring
  smul_mem' r s hs x := by
    obtain ⟨N,hN,h⟩ := hs x
    refine ⟨N,hN,fun a ha b hb c hc => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← h a ha b hb c hc]; ring

lemma Flat.add {s t : X → X → K} (hs : Flat s) (ht : Flat t) : Flat (s+t) := fun x => by
  obtain ⟨N,hN,h⟩ := hs x
  obtain ⟨M,hM,k⟩ := ht x
  refine ⟨N ∩ M,inter_mem hN hM,fun a ha b hb => ?_⟩
  simp only [Pi.add_apply]
  rw [h a ha.1 b hb.1,k a ha.2 b hb.2,add_zero]

lemma Flat.smul {s : X → X → K} (hs : Flat s) (r : K) : Flat (r • s) := fun x => by
  obtain ⟨N,hN,h⟩ := hs x
  refine ⟨N,hN,fun a ha b hb => ?_⟩
  simp only [Pi.smul_apply,h a ha b hb,smul_zero]

lemma Flat.same {s t : X → X → K} (hs : Flat s) (h : ∀ a b, s a b = t a b) : Flat t :=
  (funext₂ h : s = t) ▸ hs

lemma Flat.closed {s : X → X → K} (hs : Flat s) : s ∈ Closed X K := fun x => by
  obtain ⟨N,hN,h⟩ := hs x
  exact ⟨N,hN,fun a ha b hb c hc => by rw [h a ha b hb,h b hb c hc,h a ha c hc,add_zero]⟩

lemma diff_closed (g : X → K) : diff g ∈ Closed X K :=
  fun x => ⟨univ,univ_mem,fun _ _ _ _ _ _ => by simp only [diff]; ring⟩

lemma diag {s : X → X → K} (hs : s ∈ Closed X K) (x : X) : s x x = 0 := by
  obtain ⟨N,hN,h⟩ := hs x
  have m := mem_of_mem_nhds hN
  simpa using h x m x m x m

variable (X K) in
/-- The closed functions that are differences near the diagonal. -/
def Exact : Submodule K (Closed X K) where
  carrier := {s | ∃ g, Primitive g s.val}
  zero_mem' := ⟨0,fun x => ⟨univ,univ_mem,fun _ _ _ _ => by simp⟩⟩
  add_mem' := by
    rintro s t ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨g+h,(hg.add hh).same fun a b => by simp only [Pi.add_apply,Submodule.coe_add]; ring⟩
  smul_mem' := by
    rintro r s ⟨g,hg⟩
    exact ⟨r•g,(hg.smul r).same fun a b => by
      simp only [Pi.smul_apply,smul_eq_mul,Submodule.coe_smul]; ring⟩

lemma mem_exact {s : Closed X K} : s ∈ Exact X K ↔ ∃ g, Primitive g s.val := Iff.rfl

variable (X K) in
abbrev Classes := Closed X K ⧸ Exact X K

/-- Composition with a continuous map. -/
def pull (f : C(Y,X)) : Closed X K →ₗ[K] Closed Y K where
  toFun s := ⟨fun a b => s.val (f a) (f b),fun y => by
    obtain ⟨N,hN,h⟩ := s.property (f y)
    exact ⟨f ⁻¹' N,f.continuous.continuousAt hN,fun a ha b hb c hc => h _ ha _ hb _ hc⟩⟩
  map_add' s t := rfl
  map_smul' r s := rfl

@[simp] lemma pull_apply (f : C(Y,X)) (s : Closed X K) (a b : Y) :
    (pull f s).val a b = s.val (f a) (f b) := rfl

lemma Flat.pull {s : X → X → K} (hs : Flat s) (f : C(Y,X)) : Flat (fun a b => s (f a) (f b)) :=
  fun y => by
    obtain ⟨N,hN,h⟩ := hs (f y)
    exact ⟨f ⁻¹' N,f.continuous.continuousAt hN,fun a ha b hb => h _ ha _ hb⟩

lemma Primitive.pull {g : X → K} {s : X → X → K} (h : Primitive g s) (f : C(Y,X)) :
    Primitive (g ∘ f) (fun a b => s (f a) (f b)) := Flat.pull h f

lemma exact_pull (f : C(Y,X)) : Exact X K ≤ (Exact Y K).comap (pull f) := by
  rintro s ⟨g,hg⟩
  exact ⟨g ∘ f,hg.pull f⟩

def classes (f : C(Y,X)) : Classes X K →ₗ[K] Classes Y K :=
  Submodule.mapQ _ _ (pull f) (exact_pull f)

/-- The classes depend only on the space. -/
def invariant (e : X ≃ₜ Y) : Classes X K ≃ₗ[K] Classes Y K :=
  LinearEquiv.ofLinear (classes ⟨e.symm,e.symm.continuous⟩) (classes ⟨e,e.continuous⟩)
    (by
      apply Submodule.linearMap_qext; ext s : 1
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; funext a b
      simp)
    (by
      apply Submodule.linearMap_qext; ext s : 1
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; funext a b
      simp)

/-- Two primitives differ by a constant on a connected space. -/
lemma Primitive.unique [PreconnectedSpace X] {g h : X → K} {s : X → X → K}
    (hg : Primitive g s) (hh : Primitive h s) (x y : X) : g x - h x = g y - h y := by
  have : IsLocallyConstant fun x => g x - h x := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨N,hN,a⟩ := hg x
    obtain ⟨M,hM,b⟩ := hh x
    filter_upwards [hN,hM] with z zN zM
    have u := a x (mem_of_mem_nhds hN) z zN
    have v := b x (mem_of_mem_nhds hM) z zM
    have : g z - g x = h z - h x := by
      rw [← sub_eq_zero.mp u,← sub_eq_zero.mp v]
    linear_combination this
  exact this.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial

/-- On a compact space that contracts to a point every closed function is a difference. -/
theorem contract {X : Type*} [MetricSpace X] [CompactSpace X] (c : C(X × unitInterval,X)) (p : X)
    (c0 : ∀ x, c (x,0) = p) (c1 : ∀ x, c (x,1) = x) {s : X → X → K} (hs : s ∈ Closed X K) :
    ∃ g, Primitive g s := by
  choose N hN h using hs
  obtain ⟨δ,pos,leb⟩ := lebesgue_number_lemma_of_metric (s := univ) (c := fun x => interior (N x))
    isCompact_univ (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hN x)⟩)
  have near (u a b d : X) (ha : dist a u < δ) (hb : dist b u < δ) (hd : dist d u < δ) :
      s a b + s b d = s a d := by
    obtain ⟨i,hi⟩ := leb u trivial
    exact h i a (interior_subset (hi ha)) b (interior_subset (hi hb)) d (interior_subset (hi hd))
  have zero (x : X) : s x x = 0 := by
    have := near x x x x (by simpa) (by simpa) (by simpa)
    simpa using this
  have uc := CompactSpace.uniformContinuous_of_continuous c.continuous
  obtain ⟨η,ηpos,hη⟩ := Metric.uniformContinuous_iff.mp uc (δ/2) (half_pos pos)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ηpos
  let t : ℕ → unitInterval := fun k => projIcc 0 1 zero_le_one (k/(n+1:ℝ))
  have step (k : ℕ) : dist (t (k+1)) (t k) < η := by
    have l := (LipschitzWith.projIcc (show (0:ℝ) ≤ 1 from zero_le_one)).dist_le_mul
      ((k+1:ℕ)/(n+1:ℝ)) (k/(n+1:ℝ))
    refine l.trans_lt ?_
    have pn : (0:ℝ) < n+1 := by positivity
    rw [Real.dist_eq,show ((k+1:ℕ):ℝ)/(n+1) - k/(n+1) = 1/(n+1) by push_cast; field_simp; ring,
      abs_of_pos (by positivity)]
    simpa using hn
  have t0 : t 0 = 0 := by simp [t,projIcc_left]
  have t1 : t (n+1) = 1 := by
    have pn : (n+1:ℝ) ≠ 0 := by positivity
    simp only [t,Nat.cast_add,Nat.cast_one,div_self pn]
    exact projIcc_right (h := (zero_le_one : (0:ℝ) ≤ 1))
  refine ⟨fun x => ∑ k ∈ Finset.range (n+1), s (c (x,t k)) (c (x,t (k+1))),fun x =>
    ⟨Metric.ball x (η/2),Metric.ball_mem_nhds _ (half_pos ηpos),fun a ha b hb => ?_⟩⟩
  have ab : dist a b < η := by
    have := dist_triangle_right a b x
    rw [Metric.mem_ball] at ha hb
    linarith
  have key (m : ℕ) : ∑ k ∈ Finset.range m, s (c (b,t k)) (c (b,t (k+1))) -
      ∑ k ∈ Finset.range m, s (c (a,t k)) (c (a,t (k+1))) =
      s (c (a,t m)) (c (b,t m)) - s (c (a,t 0)) (c (b,t 0)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have d1 : dist (c (b,t m)) (c (a,t m)) < δ/2 := hη (by
        rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm]; exact ab)
      have d2 : dist (c (a,t (m+1))) (c (a,t m)) < δ/2 := hη (by
        rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]; exact step m)
      have d3 : dist (c (b,t (m+1))) (c (b,t m)) < δ/2 := hη (by
        rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]; exact step m)
      have d4 := dist_triangle (c (b,t (m+1))) (c (b,t m)) (c (a,t m))
      have e1 := near (c (a,t m)) (c (a,t m)) (c (b,t m)) (c (b,t (m+1))) (by simpa) (by linarith)
        (by linarith)
      have e2 := near (c (a,t m)) (c (a,t m)) (c (a,t (m+1))) (c (b,t (m+1))) (by simpa)
        (by linarith) (by linarith)
      linear_combination ih + e1 - e2
  have := key (n+1)
  rw [t0,t1,c0,c0,c1,c1,zero,sub_zero] at this
  beta_reduce
  rw [this,sub_self]

/-- If a closed function is flat on the pieces from which a space is pasted, then it is flat. -/
lemma flat_of_pieces {q : C(Y,X)} (hq : IsQuotientMap q) (s : Closed X K)
    (h : Flat (pull q s).val) : Flat s.val := fun x => by
  obtain ⟨N,hN,hs⟩ := s.property x
  have hx := mem_of_mem_nhds (interior_mem_nhds.mpr hN)
  let W := {y | y ∈ interior N ∧ s.val x y = 0}
  have W_open : IsOpen W := by
    rw [← hq.isOpen_preimage,isOpen_iff_mem_nhds]
    rintro z ⟨z1,z2⟩
    obtain ⟨M,hM,flat⟩ := h z
    filter_upwards [hM,q.continuous.continuousAt (isOpen_interior.mem_nhds z1)] with w wM wN
    refine ⟨wN,?_⟩
    have e := hs x (interior_subset hx) (q z) (interior_subset z1) (q w) (interior_subset wN)
    have f := flat z (mem_of_mem_nhds hM) w wM
    rw [pull_apply] at f
    rw [← e,z2,f,add_zero]
  refine ⟨W,W_open.mem_nhds ⟨hx,diag s.property x⟩,fun a ha b hb => ?_⟩
  have e := hs x (interior_subset hx) a (interior_subset ha.1) b (interior_subset hb.1)
  rw [ha.2,hb.2,zero_add] at e
  exact e

/-- Primitives on the pieces that agree where the pieces are pasted give a primitive. -/
lemma exact_of_pieces {q : C(Y,X)} (hq : IsQuotientMap q) (s : Closed X K) (g : Y → K)
    (hg : Primitive g (pull q s).val) (agree : ∀ a b, q a = q b → g a = g b) :
    s ∈ Exact X K := by
  let h : X → K := fun x => g (surjInv hq.surjective x)
  have hh (y) : h (q y) = g y := agree _ _ (surjInv_eq hq.surjective _)
  have f := flat_of_pieces hq (s - ⟨diff h,diff_closed h⟩) (hg.same fun a b => by
    change _ = s.val (q a) (q b) - (h (q b) - h (q a))
    rw [hh,hh]; rfl)
  exact ⟨h,f.same fun a b => rfl⟩

/-- Every closed function is a difference. -/
def Simple (X K : Type*) [TopologicalSpace X] [Field K] : Prop :=
  ∀ s ∈ Closed X K, ∃ g, Primitive g s

/-- The primitive that vanishes at the base point. -/
def integral [PreconnectedSpace X] (h : Simple X K) (p : X) : Closed X K →ₗ[K] (X → K) :=
  have ex (s : Closed X K) : ∃ g, Primitive g s.val ∧ g p = 0 := by
    obtain ⟨g,hg⟩ := h s.val s.property
    exact ⟨fun x => g x - g p,hg.same fun a b => by ring,sub_self _⟩
  have uniq (s : X → X → K) {g h : X → K} (a : Primitive g s) (b : Primitive h s) (c : g p = 0)
      (d : h p = 0) : g = h := funext fun x => by
    have := a.unique b x p
    rw [c,d,sub_self] at this
    exact sub_eq_zero.mp this
  { toFun := fun s => (ex s).choose
    map_add' := fun s t => uniq (s+t).val (ex _).choose_spec.1
      (((ex s).choose_spec.1.add (ex t).choose_spec.1).same fun a b => by
        simp only [Pi.add_apply,Submodule.coe_add]; ring) (ex _).choose_spec.2
      (by rw [Pi.add_apply,(ex s).choose_spec.2,(ex t).choose_spec.2,add_zero])
    map_smul' := fun r s => uniq (r•s).val (ex _).choose_spec.1
      (((ex s).choose_spec.1.smul r).same fun a b => by
        simp only [Pi.smul_apply,Submodule.coe_smul,RingHom.id_apply,smul_eq_mul]; ring)
      (ex _).choose_spec.2
      (by rw [RingHom.id_apply,Pi.smul_apply,(ex s).choose_spec.2,smul_zero]) }

lemma integral_primitive [PreconnectedSpace X] (h : Simple X K) (p : X) (s : Closed X K) :
    Primitive (integral h p s) s.val := by
  have ex : ∃ g, Primitive g s.val ∧ g p = 0 := by
    obtain ⟨g,hg⟩ := h s.val s.property
    exact ⟨fun x => g x - g p,hg.same fun a b => by ring,sub_self _⟩
  exact ex.choose_spec.1

/-- A convex compact set is simple. -/
theorem convex_simple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) (comp : IsCompact C) (ne : C.Nonempty) : Simple C K := fun s hs => by
  haveI := isCompact_iff_compactSpace.mp comp
  obtain ⟨p,hp⟩ := ne
  let c (x : C × unitInterval) : C := ⟨(1-(x.2:ℝ)) • p + (x.2:ℝ) • (x.1:E),
    hC hp x.1.property (by linarith [x.2.2.2]) x.2.2.1 (by ring)⟩
  have cont : Continuous c := Continuous.subtype_mk (by fun_prop) _
  exact contract ⟨c,cont⟩ ⟨p,hp⟩ (fun x => Subtype.ext (by simp [c]))
    (fun x => Subtype.ext (by simp [c])) hs

lemma interval_simple : Simple unitInterval K :=
  convex_simple (convex_Icc 0 1) isCompact_Icc ⟨0,by simp⟩

theorem square_simple : Simple (unitInterval × unitInterval) K := fun s hs =>
  contract ⟨fun x => (x.1.1*x.2,x.1.2*x.2),by fun_prop⟩ (0,0) (fun x => by simp)
    (fun x => by simp) hs

/-- Primitives of a closed function along two paths in the pieces that meet in the space
differ by a constant. -/
lemma Primitive.along {W : Type*} [TopologicalSpace W] [PreconnectedSpace W] {q : C(Y,X)}
    {r : C(Z,X)} {s : Closed X K} {g : Y → K} {h : Z → K} (hg : Primitive g (Differences.pull q s).val)
    (hh : Primitive h (Differences.pull r s).val) (u : C(W,Y)) (v : C(W,Z)) (e : ∀ w, q (u w) = r (v w))
    (x y : W) : g (u x) - h (v x) = g (u y) - h (v y) := by
  have b : Primitive (h ∘ v) (fun a c => (Differences.pull q s).val (u a) (u c)) :=
    (hh.pull v).same fun a c => by simp only [pull_apply,e]
  exact (hg.pull u).unique b x y

end
end Kinsey.TopologyOfSurfaces.Chapter05.Differences
