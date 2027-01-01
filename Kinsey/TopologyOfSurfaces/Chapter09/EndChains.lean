import Kinsey.TopologyOfSurfaces.Chapter09.Ends

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter07 Chapter08 Chapter08.Frame Chapter08.Staircase Set unitInterval
open scoped Classical
noncomputable section

namespace EndChains
variable {X Y Z V W U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Supports V X} {B : Supports W Y} {C : Supports U Z}

abbrev Linked (a b : Morph A B) := ChainHomotopic a.action b.action

variable {a b c : Morph A B}

lemma reverse (h : Linked a b) : Linked b a := by
  obtain ⟨G,hG⟩ := lemma_8_17_corrected _ _ h
  apply cylinderOf (a := b.action) (b := a.action) (G := fun k => -G k)
  constructor
  · intro x
    rw [LinearMap.neg_apply,map_neg,hG.1,neg_sub]
  · intro k x
    rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,← neg_add,hG.2,neg_sub]

lemma join (h : Linked a b) (l : Linked b c) : Linked a c := by
  obtain ⟨G,hG⟩ := lemma_8_17_corrected _ _ h
  obtain ⟨H,hH⟩ := lemma_8_17_corrected _ _ l
  apply cylinderOf (a := a.action) (b := c.action) (G := fun k => G k + H k)
  constructor
  · intro x
    rw [LinearMap.add_apply,map_add,hG.1,hH.1]
    abel
  · intro k x
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,add_add_add_comm,hG.2,hH.2]
    abel

lemma afterMap (h : Linked a b) (d : Morph B C) : Linked (a.thenMap d) (b.thenMap d) := by
  obtain ⟨F,hF⟩ := h
  let P : Action (ProductCellChains (simplices A)) (simplices C) := {
    m := fun k => (d.action.m k).comp (F.m k)
    comm := by
      intro k z
      rw [LinearMap.comp_apply,d.action.comm,F.comm,LinearMap.comp_apply] }
  refine ⟨P,fun k z => ?_⟩
  exact ⟨congrArg (d.action.m k) (hF k z).1,congrArg (d.action.m k) (hF k z).2⟩

lemma beforeMap (d : Morph C A) (h : Linked a b) : Linked (d.thenMap a) (d.thenMap b) := by
  obtain ⟨G,hG⟩ := lemma_8_17_corrected _ _ h
  apply cylinderOf (a := (d.thenMap a).action) (b := (d.thenMap b).action)
    (G := fun k => (G k).comp (d.action.m k))
  constructor
  · exact fun x => hG.1 (d.action.m 0 x)
  · intro k x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← d.action.comm]
    exact hG.2 k (d.action.m (k+1) x)

private lemma sameMaps {p q : Morph A B} (h : p.m = q.m) : p = q := by
  cases p with
  | mk m _ _ _ =>
    cases q with
    | mk n _ _ _ =>
      change m = n at h
      cases h
      rfl

lemma compose {u : V → W} {v : W → U} (p : OnFaces A B u) (q : OnFaces B C v) :
    (Morph.vertex p).thenMap (Morph.vertex q) = Morph.vertex (q.comp p) :=
  sameMaps (funext fun _ => (p158_l14 u v).symm)

-- Project the two fine ends. Each agrees up to contiguity with the
-- corresponding coarse end after source projection. Subdivide the
-- resulting homotopy and cancel target projection at both ends.
lemma step {K : Frame X} {L : Frame Y} {f g : X → Y}
    {i j : K.V → L.V} {r s : K.sd.V → L.sd.V}
    (p : Approximates K.support L.support f i)
    (q : Approximates K.support L.support g j)
    (p' : Approximates K.sd.support L.sd.support f r)
    (q' : Approximates K.sd.support L.sd.support g s)
    (h : Linked (Morph.vertex p.2.1) (Morph.vertex q.2.1)) :
    Linked (Morph.vertex p'.2.1) (Morph.vertex q'.2.1) := by
  have left : Linked ((Morph.vertex p'.2.1).thenMap L.project)
      (K.project.thenMap (Morph.vertex p.2.1)) := by
    rw [Frame.project,Frame.project,compose,compose]
    have fine := exercise_8_11 p' L.projection
    have coarse := exercise_8_11 K.projection p
    exact theorem_8_16_chains (f := f) fine coarse
  have right : Linked ((Morph.vertex q'.2.1).thenMap L.project)
      (K.project.thenMap (Morph.vertex q.2.1)) := by
    rw [Frame.project,Frame.project,compose,compose]
    have fine := exercise_8_11 q' L.projection
    have coarse := exercise_8_11 K.projection q
    exact theorem_8_16_chains (f := g) fine coarse
  have bridge := afterMap (join left (join (beforeMap K.project h) (reverse right))) L.subdivide
  exact join (reverse (beforeMap (Morph.vertex p'.2.1) L.rightChain))
    (join bridge (beforeMap (Morph.vertex q'.2.1) L.rightChain))

variable (K : Frame X) [LinearOrder K.V]

def Under (s : Set K.V) (t : Set (K.V × Bool)) :=
  (∀ w ∈ t, w.1 ∈ s) ∧ ∀ i j, top i ∈ t → bottom j ∈ t → i ≤ j

private lemma fitsPrism {s : Set K.V} {t : Set (K.V × Bool)}
    (hs : Fits K.support s) (ht : Under K s t) : Fits (triangulation K).support t := by
  obtain ⟨x,hx⟩ := hs
  rcases t.eq_empty_or_nonempty with eq|live
  · exact ⟨(0,x),by rw [eq]; exact empty_subset _⟩
  have size : 0 < (t.toFinset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show t.toFinset.Nonempty by simpa using live)
  let b := fun w => if w ∈ t.toFinset then (t.toFinset.card : ℝ)⁻¹ else 0
  have pos (w) : 0 < b w ↔ w ∈ t := by
    by_cases h : w ∈ t
    · rw [show b w = (t.toFinset.card : ℝ)⁻¹ from if_pos (Set.mem_toFinset.mpr h)]
      exact iff_of_true (inv_pos.mpr size) h
    · simp [b,h]
  obtain ⟨z,e⟩ := (p185_l18 K b).mpr ⟨by intro w; unfold b; split <;> positivity,
    by unfold b; rw [Frame.mass,mul_inv_cancel₀ size.ne'],
    fun i j hi hj => ht.2 i j ((pos _).mp hi) ((pos _).mp hj),
    x,fun w hw => (K.mem_active x _).mp (hx (ht.1 w ((pos w).mp hw)))⟩
  refine ⟨z,fun w hw => ((triangulation K).mem_active z w).mpr ?_⟩
  rw [e]
  exact (pos w).mpr hw

-- Over a face, its least vertex at the top can be adjoined to every
-- staircase simplex. This cones the prism without ordering chain words.
def prismCarrier : Carrier K.support (triangulation K).support where
  holds := Under K
  mono h ht := ⟨fun w hw => h (ht.1 w hw),ht.2⟩
  valid := fitsPrism K
  base := by
    intro s _
    exact ⟨fun _ e => False.elim e,fun _ _ e => False.elim e⟩
  apex := by
    intro s _ hn
    obtain ⟨v,hv,least⟩ := s.toFinset.exists_min_image id (by simpa using hn)
    refine ⟨top v,fun t ht => ⟨?_,?_⟩⟩
    · rintro w (eq|hw)
      · rw [eq]
        exact Set.mem_toFinset.mp hv
      · exact ht.1 w hw
    · rintro i j hi (eq|hj)
      · exact (Bool.false_ne_true (congrArg (fun w : K.V × Bool => w.2) eq)).elim
      rcases hi with eq|hi
      · have h : i = v := congrArg Prod.fst eq
        rw [h]
        exact least j (Set.mem_toFinset.mpr (ht.1 _ hj))
      · exact ht.2 i j hi hj

private lemma carried (e : Bool)
    (p : OnFaces K.support (triangulation K).support (fun v => (v,e))) :
    (prismCarrier K).carries (Morph.vertex p) := by
  intro t _
  change push (fun v => (v,e)) (word t) ∈ block (Under K (letters t)) t.length
  rw [pushWord]
  refine inBlock (V := K.V × Bool) (B := Under K (letters t)) (t := t.map (fun v => (v,e)))
    (n := t.length) (List.length_map (fun v => (v,e))) ?_
  rw [lettersMap]
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact hv
  · rintro i j ⟨v,_,hv⟩ ⟨u,_,hu⟩
    have a : e = true := congrArg Prod.snd hv
    have b : e = false := congrArg Prod.snd hu
    exact (Bool.false_ne_true (b.symm.trans a)).elim

lemma ends (k : ℕ) :
    ∃ i j, ∃ p : FullFace (K.iter k) ((triangulation K).iter k) (fun x => (0,x)) i,
      ∃ q : FullFace (K.iter k) ((triangulation K).iter k) (fun x => (1,x)) j,
        Linked (Morph.vertex (p.approx (continuous_const.prodMk continuous_id)).2.1)
          (Morph.vertex (q.approx (continuous_const.prodMk continuous_id)).2.1) := by
  induction k with
  | zero =>
    have p := endFace K false
    have q := endFace K true
    exact ⟨_,_,p,q,(prismCarrier K).homotopy
      (carried K false (p.approx (continuous_const.prodMk continuous_id)).2.1)
      (carried K true (q.approx (continuous_const.prodMk continuous_id)).2.1)⟩
  | succ k ih =>
    obtain ⟨i,j,p,q,h⟩ := ih
    obtain ⟨r,p'⟩ := p192_l11 K false (k+1)
    obtain ⟨s,q'⟩ := p192_l11 K true (k+1)
    exact ⟨r,s,p',q',step (K := K.iter k) (L := (triangulation K).iter k)
      (p.approx (continuous_const.prodMk continuous_id))
      (q.approx (continuous_const.prodMk continuous_id))
      (p'.approx (continuous_const.prodMk continuous_id))
      (q'.approx (continuous_const.prodMk continuous_id)) h⟩

end EndChains

-- Restrict the actual product approximation, then apply its chain map
-- to the homotopy between the two subdivided inclusions (p. 186).
theorem p192_l24 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (K : Frame X) [LinearOrder K.V] (L : Frame Y) {k : ℕ} {F : I × X → Y}
    {u : ((triangulation K).iter k).V → L.V}
    (h : Approximates ((triangulation K).iter k).support L.support F u) :
    ∃ i j, ∃ p : Approx K L (fun x => F (0,x)) k (u ∘ i),
      ∃ q : Approx K L (fun x => F (1,x)) k (u ∘ j),
        ChainHomotopic (Morph.vertex p.2.1).action (Morph.vertex q.2.1).action := by
  obtain ⟨i,j,a,b,bridge⟩ := EndChains.ends K k
  have p := a.approx (continuous_const.prodMk continuous_id)
  have q := b.approx (continuous_const.prodMk continuous_id)
  have chain := EndChains.afterMap bridge (Morph.vertex h.2.1)
  rw [EndChains.compose,EndChains.compose] at chain
  have first := exercise_8_11 p h
  have last := exercise_8_11 q h
  exact ⟨i,j,first,last,chain⟩
abbrev ProductApproximationCylinder := @p192_l24

end
end Kinsey.TopologyOfSurfaces.Chapter09
