import Kinsey.TopologyOfSurfaces.Chapter04.ThreeSheets
import Kinsey.TopologyOfSurfaces.Chapter04.Wedges
import Kinsey.TopologyOfSurfaces.Chapter04.FlagStars
import Kinsey.TopologyOfSurfaces.Chapter05.AngleSurfaces

/-!
Conditions (1) and (2) of Definition 4.16 hold for every triangulation of a surface with boundary.
No edge lies on three triangles, since three sheets do not fit into a plane. The triangles around a
vertex form one fan, since small neighborhoods of the vertex stay connected without it.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Function Topology Filter
open Chapter04 hiding Flag
noncomputable section

/-- The alternatives of Definition 4.6 at one point. -/
abbrev Near {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  RoundAt 2 x ∨ ∃ r : ℝ, 0 < r ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ half 1 r)

section Local
variable {X : Type*} [TopologicalSpace X]

lemma planar {x : X} (h : Near x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ j : U → ℂ, Continuous j ∧ Injective j := by
  let g : Chapter02.Point 2 → ℂ := Complex.orthonormalBasisOneI.repr.symm
  have gc : Continuous g := Complex.orthonormalBasisOneI.repr.symm.continuous
  have gi : Injective g := Complex.orthonormalBasisOneI.repr.symm.injective
  rcases h with ⟨U,oU,xU,⟨e⟩⟩ | ⟨r,_,U,oU,xU,⟨e⟩⟩
  · exact ⟨U,oU,xU,fun u => g (e u).val,gc.comp (continuous_subtype_val.comp e.continuous),
      gi.comp (Subtype.val_injective.comp e.injective)⟩
  · exact ⟨U,oU,xU,fun u => g (e u).val,gc.comp (continuous_subtype_val.comp e.continuous),
      gi.comp (Subtype.val_injective.comp e.injective)⟩

/-- A point has small neighborhoods that stay connected when the point is taken out. -/
lemma Near.punctured {x : X} (h : Near x) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, N ⊆ W ∧ IsPreconnected (N \ {x}) := by
  rcases h with h | ⟨r,hr,U,oU,xU,⟨e⟩⟩
  · exact (Angles.flat_iff.mpr h).punctured hW
  let i : half 1 r → X := Subtype.val ∘ e.symm
  have hi : IsOpenEmbedding i := oU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  let c := e ⟨x,xU⟩
  have ic : i c = x := congrArg Subtype.val (e.symm_apply_apply _)
  have hc : Continuous fun p : Chapter02.Point 2 => p (Fin.last 1) := by fun_prop
  have pre : i ⁻¹' W ∈ 𝓝 c := hi.continuous.continuousAt (by rw [ic]; exact hW)
  rcases c.property.2.lt_or_eq with pos | zero
  · refine (Angles.flat_iff.mpr ?_).punctured hW
    rw [← ic]
    let Q : Set (Chapter02.Point 2) := {p | ‖p‖ < r ∧ 0 < p (Fin.last 1)}
    have oQ : IsOpen Q := (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const hc)
    have sub : Q ⊆ half 1 r := fun p hp => ⟨hp.1,hp.2.le⟩
    let j : Q → half 1 r := inclusion sub
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.inclusion sub,?_⟩
      rw [range_inclusion]
      exact oQ.preimage continuous_subtype_val
    exact round_push (hi.comp hj) (x := ⟨c.val,c.property.1,pos⟩)
      (round_pull oQ subset_rfl _ (Subtype.property _)
        (round_iff.mpr ⟨id,IsOpenEmbedding.id,_,rfl⟩))
  · obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp pre
    have inj := hi.injective
    refine ⟨i '' Metric.ball c ε,by rw [← ic]; exact hi.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ he),
      image_subset_iff.mpr sub,?_⟩
    rw [← ic,← image_singleton,← image_sdiff inj]
    refine IsPreconnected.image ?_ _ hi.continuous.continuousOn
    let O : Set (half 1 r) := {p | p ∈ Metric.ball c ε ∧ 0 < p.val (Fin.last 1)}
    have co : IsPreconnected O := by
      have cQ : Convex ℝ (Metric.ball c.val ε ∩ (Metric.ball (0 : Chapter02.Point 2) r ∩
          {p | 0 < p (Fin.last 1)})) :=
        (convex_ball _ _).inter ((convex_ball _ _).inter
          (convex_halfSpace_gt (𝕜 := ℝ) (f := fun p : Chapter02.Point 2 => p (Fin.last 1))
            ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0))
      refine (IsInducing.subtypeVal.isPreconnected_image).mp ?_
      convert cQ.isPreconnected using 1
      refine Set.ext fun p => ⟨?_,?_⟩
      · rintro ⟨q,⟨h1,h2⟩,rfl⟩
        exact ⟨h1,mem_ball_zero_iff.mpr q.property.1,h2⟩
      · rintro ⟨h1,h2,h3⟩
        exact ⟨⟨p,mem_ball_zero_iff.mp h2,le_of_lt h3⟩,⟨h1,h3⟩,rfl⟩
    refine co.subset_closure (fun p hp => ⟨hp.1,fun q => ?_⟩) ?_
    · have q' : p = c := q
      have := hp.2; rw [q',← zero] at this; exact this.false
    rintro p ⟨hp,-⟩
    let u : Chapter02.Point 2 := EuclideanSpace.single (Fin.last 1) 1
    rw [closure_subtype]
    have F : Continuous fun t : ℝ => p.val+t•u := by fun_prop
    have F0 : p.val+(0:ℝ)•u = p.val := by simp
    have lim : Tendsto (fun t : ℝ => p.val+t•u) (𝓝[>] 0) (𝓝 p.val) := by
      have := (F.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [F0] at this
    refine mem_closure_of_tendsto lim ?_
    have A : ∀ᶠ t in 𝓝[>] (0:ℝ), p.val+t•u ∈ Metric.ball c.val ε ∩ Metric.ball 0 r :=
      lim.eventually ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
        ⟨hp,mem_ball_zero_iff.mpr p.property.1⟩)
    filter_upwards [A,self_mem_nhdsWithin] with t ht t0
    have l : (p.val+t•u) (Fin.last 1) = p.val (Fin.last 1)+t := by simp [u]
    have pos : 0 < (p.val+t•u) (Fin.last 1) := by
      rw [l]; have := p.property.2; have : 0 < t := t0; linarith
    exact ⟨⟨_,mem_ball_zero_iff.mp ht.2,pos.le⟩,⟨ht.1,pos⟩,rfl⟩

end Local

/-- A finite connected graph whose vertices have at most two neighbors is one path or one ring. -/
theorem line_or_ring {I : Type*} [Finite I] {R : I → I → Prop} (symm : ∀ i j, R i j → R j i)
    (irr : ∀ i, ¬ R i i) {P : Set I} (ne : P.Nonempty)
    (few : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, ∀ l ∈ P, R i j → R i k → R i l → j = k ∨ j = l ∨ k = l)
    (conn : ∀ S ⊆ P, S.Nonempty → (∀ i ∈ S, ∀ j ∈ P, R i j → j ∈ S) → P ⊆ S) :
    ∃ l : List I, l.Nodup ∧ (∀ j, j ∈ l ↔ j ∈ P) ∧ l.IsChain R ∧ ∃ h : l ≠ [],
      R (l.getLast h) (l.head h) ∨
        (∀ j ∈ P, ∀ k ∈ P, R (l.head h) j → R (l.head h) k → j = k) ∧
        (∀ j ∈ P, ∀ k ∈ P, R (l.getLast h) j → R (l.getLast h) k → j = k) := by
  classical
  have := Fintype.ofFinite I
  let Good (l : List I) := l.Nodup ∧ (∀ j ∈ l, j ∈ P) ∧ l.IsChain R
  obtain ⟨i0,hi0⟩ := ne
  have bdd : BddAbove {n | ∃ l, Good l ∧ l.length = n} :=
    ⟨Fintype.card I,by rintro n ⟨l,g,rfl⟩; exact g.1.length_le_card⟩
  have g0 : Good [i0] := ⟨by simp,by simpa using hi0,by simp⟩
  obtain ⟨l,⟨nodup,sub,chain⟩,len⟩ := Nat.sSup_mem
    (s := {n | ∃ l, Good l ∧ l.length = n}) ⟨1,[i0],g0,rfl⟩ bdd
  have top (l') (g : Good l') : l'.length ≤ l.length := len ▸ le_csSup bdd ⟨l',g,rfl⟩
  have pos : 0 < l.length := top _ g0
  have l0 : l ≠ [] := List.length_pos_iff.mp pos
  have next (t : ℕ) (ht : t+1 < l.length) : R l[t] l[t+1] := List.isChain_iff_getElem.mp chain t ht
  have diff {s t : ℕ} (hs : s < l.length) (ht : t < l.length) (e : l[s] = l[t]) : s = t :=
    (nodup.getElem_inj_iff).mp e
  have inP (t : ℕ) (ht : t < l.length) : l[t] ∈ P := sub _ (List.getElem_mem ht)
  have hd : l.head l0 = l[0] := List.head_eq_getElem l0
  have hl : l.getLast l0 = l[l.length-1] := List.getLast_eq_getElem l0
  have inner {t : ℕ} (t0 : 0 < t) (ht : t+1 < l.length) {j : I} (hj : j ∈ P) (e : R l[t] j) :
      j = l[t-1] ∨ j = l[t+1] := by
    have a : R l[t] l[t-1] := symm _ _ (by
      have := next (t-1) (by omega)
      simpa only [Nat.sub_add_cancel t0] using this)
    rcases few _ (inP t (by omega)) _ hj _ (inP (t-1) (by omega)) _ (inP (t+1) ht) e a (next t ht)
      with q | q | q
    · exact .inl q
    · exact .inr q
    · have := diff _ _ q; omega
  have all : P ⊆ {i | i ∈ l} := by
    refine conn _ sub ⟨l[0],List.getElem_mem pos⟩ fun i hi j hj e => ?_
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem hi
    by_contra out
    have out' : j ∉ l := out
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · have := top (j::l) ⟨List.nodup_cons.mpr ⟨out',nodup⟩,
        by simpa [hj] using sub,?_⟩
      · simp at this
      · refine List.isChain_cons.mpr ⟨fun y hy => ?_,chain⟩
        rw [List.head?_eq_some_head l0,hd] at hy
        cases hy
        exact symm _ _ e
    rcases Nat.lt_or_ge (t+1) l.length with h | h
    · rcases inner t0 h hj e with q | q <;> exact out (q ▸ List.getElem_mem _)
    · obtain rfl : t = l.length-1 := by omega
      have := top (l++[j]) ⟨?_,?_,?_⟩
      · simp at this
      · exact List.nodup_append.mpr ⟨nodup,by simp,by
          intro a ha b hb ab
          rw [List.mem_singleton] at hb
          exact out' (hb ▸ ab ▸ ha)⟩
      · intro a ha
        rcases List.mem_append.mp ha with q | q
        · exact sub _ q
        · rw [List.mem_singleton.mp q]; exact hj
      · refine List.isChain_append.mpr ⟨chain,by simp,fun x hx y hy => ?_⟩
        rw [List.getLast?_eq_some_getLast l0,hl] at hx
        cases hx
        cases hy
        exact e
  refine ⟨l,nodup,fun j => ⟨sub j,fun h => all h⟩,chain,l0,?_⟩
  rw [or_iff_not_imp_left,hd,hl]
  intro open'
  have open2 : ¬ R l[0] l[l.length-1] := fun h => open' (symm _ _ h)
  have one {j : I} (hj : j ∈ P) (e : R l[0] j) : ∃ h : 1 < l.length, j = l[1] := by
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem (all hj)
    have t0 : t ≠ 0 := by rintro rfl; exact irr _ e
    have t1 : t ≠ l.length-1 := by rintro rfl; exact open2 e
    rcases inner (by omega) (by omega) (inP 0 pos) (symm _ _ e) with q | q
    · have := diff _ _ q
      obtain rfl : t = 1 := by omega
      exact ⟨ht,rfl⟩
    · have := diff _ _ q; omega
  have two {j : I} (hj : j ∈ P) (e : R l[l.length-1] j) : ∃ h : 1 < l.length, j = l[l.length-2] := by
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem (all hj)
    have t0 : t ≠ 0 := by rintro rfl; exact open' e
    have t1 : t ≠ l.length-1 := by rintro rfl; exact irr _ e
    rcases inner (by omega) (by omega) (inP _ (by omega)) (symm _ _ e) with q | q
    · have := diff _ _ q; omega
    · have := diff _ _ q
      obtain rfl : t = l.length-2 := by omega
      exact ⟨by omega,rfl⟩
  exact ⟨fun j hj k hk a b => (one hj a).choose_spec.trans (one hk b).choose_spec.symm,
    fun j hj k hk a b => (two hj a).choose_spec.trans (two hk b).choose_spec.symm⟩

section Mesh
variable {I V : Type*} [DecidableEq V] {X : Type*} [TopologicalSpace X] (T : Triangulation I V X)

/-- Continuous coordinates give a continuous map into a triangle. -/
lemma face_map {Z : Type*} [TopologicalSpace Z] (i : I) (f : Z → V → ℝ)
    (cont : ∀ v, Continuous fun z => f z v) (pos : ∀ z v, 0 ≤ f z v)
    (off : ∀ z v, v ∉ T.labels i → f z v = 0) (total : ∀ z, ∑ v ∈ T.labels i, f z v = 1) :
    ∃ g : Z → X, Continuous g ∧ ∀ z, g z ∈ tile T i ∧ coordinate T (g z) = f z := by
  let p (z : Z) : Face (T.labels i) := ⟨fun v => f z v.val,fun v => pos _ _,by
    rw [← total z]; exact Finset.sum_coe_sort _ (f z)⟩
  have pc : Continuous p := Continuous.subtype_mk (continuous_pi fun v : ↥(T.labels i) => cont v.val) _
  refine ⟨fun z => T.chart i (p z),(T.continuous i).comp pc,fun z => ⟨⟨p z,rfl⟩,?_⟩⟩
  rw [coordinate_chart]
  funext v
  unfold weight
  split_ifs with h
  · rfl
  · exact (off z v h).symm

/-- A page of the book of triangles along the edge `a b`. -/
lemma page (i : I) {a b c : V} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (hi : T.labels i = {a,b,c}) :
    ∃ g : ℝ × ℝ → X, Continuous g ∧ ∀ q : ℝ × ℝ, |q.1| ≤ 1 → 0 ≤ q.2 → q.2 ≤ 1 →
      coordinate T (g q) a = 1/2-q.2/4+q.1/8 ∧ coordinate T (g q) b = 1/2-q.2/4-q.1/8 ∧
      coordinate T (g q) c = q.2/2 ∧ ∀ v, v ≠ a → v ≠ b → v ≠ c → coordinate T (g q) v = 0 := by
  let s (q : ℝ × ℝ) : ℝ := max 0 (min 1 q.2)
  let t (q : ℝ × ℝ) : ℝ := max (-1) (min 1 q.1)
  have sc : Continuous s := by fun_prop
  have tc : Continuous t := by fun_prop
  have s0 (q) : 0 ≤ s q := le_max_left _ _
  have s1 (q) : s q ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have t0 (q) : -1 ≤ t q := le_max_left _ _
  have t1 (q) : t q ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  let f (q : ℝ × ℝ) (v : V) : ℝ := if v = a then 1/2-s q/4+t q/8 else
    if v = b then 1/2-s q/4-t q/8 else if v = c then s q/2 else 0
  obtain ⟨g,gc,gf⟩ := face_map T i f (fun v => by
      dsimp only [f]; split_ifs <;> fun_prop) (fun q v => by
      have := s0 q; have := s1 q; have := t0 q; have := t1 q
      dsimp only [f]; split_ifs <;> linarith) (fun q v hv => by
      rw [hi] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
      simp only [f,if_neg hv.1,if_neg hv.2.1,if_neg hv.2.2]) fun q => by
      rw [hi,Finset.sum_insert (by simp [ab,ca.symm]),Finset.sum_insert (by simp [cb.symm]),
        Finset.sum_singleton]
      simp only [f,if_true,if_neg ab.symm,if_neg ca,if_neg cb]
      ring
  refine ⟨g,gc,fun q h1 h2 h3 => ?_⟩
  have es : s q = q.2 := by simp only [s,min_eq_right h3,max_eq_right h2]
  have et : t q = q.1 := by
    simp only [t,min_eq_right (abs_le.mp h1).2,max_eq_right (abs_le.mp h1).1]
  rw [(gf q).2]
  refine ⟨?_,?_,?_,fun v va vb vc => ?_⟩
  · simp only [f,if_true,es,et]
  · simp only [f,if_true,if_neg ab.symm,es,et]
  · simp only [f,if_true,if_neg ca,if_neg cb,es]
  · simp only [f,if_neg va,if_neg vb,if_neg vc]

/-- No edge lies on three triangles. -/
theorem no_three (h : ∀ x : X, Near x) {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {e : Finset V} (he : e.card = 2) (hi : e ⊆ T.labels i) (hj : e ⊆ T.labels j)
    (hk : e ⊆ T.labels k) : False := by
  obtain rfl : ‹DecidableEq V› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp he
  obtain ⟨c,ca,cb,ic⟩ := third T.three (a := ⟨{a,b},he⟩) (x := a) (y := b) rfl hi
  obtain ⟨d,da,db,jd⟩ := third T.three (a := ⟨{a,b},he⟩) (x := a) (y := b) rfl hj
  obtain ⟨f,fa,fb,kf⟩ := third T.three (a := ⟨{a,b},he⟩) (x := a) (y := b) rfl hk
  have cd : c ≠ d := by rintro rfl; exact ij (T.unique (ic.trans jd.symm))
  have cf : c ≠ f := by rintro rfl; exact ik (T.unique (ic.trans kf.symm))
  have df : d ≠ f := by rintro rfl; exact jk (T.unique (jd.trans kf.symm))
  obtain ⟨g,gc,hg⟩ := page T i ab ca cb ic
  obtain ⟨g',gc',hg'⟩ := page T j ab da db jd
  obtain ⟨g'',gc'',hg''⟩ := page T k ab fa fb kf
  have seam {g₁ g₂ : ℝ × ℝ → X} {c₁ c₂ : V} (h₁ : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → 0 ≤ q.2 → q.2 ≤ 1 →
      coordinate T (g₁ q) a = 1/2-q.2/4+q.1/8 ∧ coordinate T (g₁ q) b = 1/2-q.2/4-q.1/8 ∧
      coordinate T (g₁ q) c₁ = q.2/2 ∧ ∀ v, v ≠ a → v ≠ b → v ≠ c₁ → coordinate T (g₁ q) v = 0)
      (h₂ : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → 0 ≤ q.2 → q.2 ≤ 1 →
      coordinate T (g₂ q) a = 1/2-q.2/4+q.1/8 ∧ coordinate T (g₂ q) b = 1/2-q.2/4-q.1/8 ∧
      coordinate T (g₂ q) c₂ = q.2/2 ∧ ∀ v, v ≠ a → v ≠ b → v ≠ c₂ → coordinate T (g₂ q) v = 0)
      (x : ℝ) (hx : |x| ≤ 1) : g₁ (x,0) = g₂ (x,0) := by
    obtain ⟨p1,p2,p3,p4⟩ := h₁ (x,0) hx le_rfl zero_le_one
    obtain ⟨q1,q2,q3,q4⟩ := h₂ (x,0) hx le_rfl zero_le_one
    refine coordinate_inj T (funext fun v => ?_)
    by_cases va : v = a
    · rw [va,p1,q1]
    by_cases vb : v = b
    · rw [vb,p2,q2]
    have z1 : coordinate T (g₁ (x,0)) v = 0 := by
      by_cases vc : v = c₁
      · rw [vc,p3]; simp
      · exact p4 v va vb vc
    have z2 : coordinate T (g₂ (x,0)) v = 0 := by
      by_cases vc : v = c₂
      · rw [vc,q3]; simp
      · exact q4 v va vb vc
    rw [z1,z2]
  let cut (x : ℝ) : ℝ := max (-1) (min 1 x)
  have cutc : Continuous cut := by fun_prop
  have cut1 (x) : |cut x| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have cute {x : ℝ} (hx : |x| ≤ 1) : cut x = x := by
    simp only [cut,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  let sheet (z : ℂ) : X := if 0 ≤ z.im then g (cut z.re,z.im) else g' (cut z.re,-z.im)
  have sheetc : Continuous sheet := by
    refine Continuous.if_le (gc.comp ((cutc.comp Complex.continuous_re).prodMk Complex.continuous_im))
      (gc'.comp ((cutc.comp Complex.continuous_re).prodMk Complex.continuous_im.neg))
      continuous_const Complex.continuous_im fun z hz => ?_
    simp only [← hz,neg_zero]
    exact seam hg hg' _ (cut1 _)
  have up {z : ℂ} (hz : ‖z‖ < 1) (h0 : 0 ≤ z.im) : sheet z = g (z.re,z.im) := by
    simp only [sheet,if_pos h0,cute ((Complex.abs_re_le_norm z).trans hz.le)]
  have down {z : ℂ} (hz : ‖z‖ < 1) (h0 : ¬ 0 ≤ z.im) : sheet z = g' (z.re,-z.im) := by
    simp only [sheet,if_neg h0,cute ((Complex.abs_re_le_norm z).trans hz.le)]
  have hsheet {z : ℂ} (hz : ‖z‖ < 1) : coordinate T (sheet z) a - coordinate T (sheet z) b = z.re/4 ∧
      coordinate T (sheet z) c = max 0 z.im/2 ∧ coordinate T (sheet z) d = max 0 (-z.im)/2 ∧
      coordinate T (sheet z) f = 0 := by
    have hr := (Complex.abs_re_le_norm z).trans hz.le
    have hm := abs_le.mp ((Complex.abs_im_le_norm z).trans hz.le)
    by_cases h0 : 0 ≤ z.im
    · obtain ⟨p1,p2,p3,p4⟩ := hg (z.re,z.im) hr h0 hm.2
      rw [up hz h0,p1,p2,p3,p4 d da db cd.symm,p4 f fa fb cf.symm,max_eq_right h0,
        max_eq_left (by linarith)]
      exact ⟨by ring,rfl,by simp,rfl⟩
    · have h1 := not_le.mp h0
      obtain ⟨p1,p2,p3,p4⟩ := hg' (z.re,-z.im) hr (by simpa using h1.le) (by linarith [hm.1])
      rw [down hz h0,p1,p2,p3,p4 c ca cb cd,p4 f fa fb df.symm,max_eq_left h1.le,
        max_eq_right (by linarith)]
      exact ⟨by ring,by simp,rfl,rfl⟩
  obtain ⟨U,oU,xU,w,wc,wi⟩ := planar (h (sheet 0))
  refine three_sheets oU wc wi sheetc (spur := fun t => g'' (0,t))
    (gc''.comp (continuous_const.prodMk continuous_id)) ?_ xU ?_ ?_
  · rw [up (by simp) (by simp)]
    exact seam hg'' hg 0 (by simp)
  · intro z z' hz hz' e
    obtain ⟨a1,a2,a3,-⟩ := hsheet hz
    obtain ⟨b1,b2,b3,-⟩ := hsheet hz'
    rw [e] at a1 a2 a3
    refine Complex.ext (by linarith) ?_
    have m1 : max 0 z.im = max 0 z'.im := by linarith
    have m2 : max 0 (-z.im) = max 0 (-z'.im) := by linarith
    have := max_zero_sub_eq_self z.im
    have := max_zero_sub_eq_self z'.im
    simp only [max_comm _ (0:ℝ)] at *
    linarith
  · intro z hz t t0 t1 e
    have q := (hg'' (0,t) (by simp) t0.le t1.le).2.2.1
    have := (hsheet hz).2.2.2
    rw [e] at this
    linarith [q.symm.trans this]

/-- The triangles around a vertex are linked along their common edges. -/
theorem linked [Finite I] (h : ∀ x : X, Near x) (v : V) {S : Set I} (sub : S ⊆ incident T.labels v)
    (ne : S.Nonempty) (clos : ∀ i ∈ S, ∀ j ∈ incident T.labels v, adjacent T.labels i j → j ∈ S) :
    incident T.labels v ⊆ S := by
  intro j hj
  by_contra out
  have := hausdorff T
  obtain ⟨i,hi⟩ := ne
  have vertex (i) (hi : i ∈ incident T.labels v) : ∃ g : ℝ → X, Continuous g ∧
      coordinate T (g 0) v = 1 ∧ (∀ t, 0 < t → g t ∈ tile T i ∧ coordinate T (g t) v ≠ 1) := by
    obtain ⟨a,b,va,vb,ab,e⟩ : ∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ T.labels i = {v,a,b} := by
      have c : ((T.labels i).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hi,T.three]
      obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp c
      have ma := Finset.mem_erase.mp (e.ge (show a ∈ ({a,b} : Finset V) by simp))
      have mb := Finset.mem_erase.mp (e.ge (show b ∈ ({a,b} : Finset V) by simp))
      exact ⟨a,b,ma.1.symm,mb.1.symm,ab,by rw [← e,Finset.insert_erase hi]⟩
    let s (t : ℝ) : ℝ := max 0 (min 1 t)
    have sc : Continuous s := by fun_prop
    have s0 (t) : 0 ≤ s t := le_max_left _ _
    have s1 (t) : s t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    let f (t : ℝ) (w : V) : ℝ := if w = v then 1-s t else if w = a then s t else 0
    obtain ⟨g,gc,hg⟩ := face_map T i f (fun w => by dsimp only [f]; split_ifs <;> fun_prop)
      (fun t w => by
        have := s0 t; have := s1 t
        dsimp only [f]; split_ifs <;> linarith)
      (fun t w hw => by
        rw [e] at hw
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
        simp only [f,if_neg hw.1,if_neg hw.2.1]) fun t => by
        rw [e,Finset.sum_insert (by simp [va,vb]),Finset.sum_insert (by simp [ab]),
          Finset.sum_singleton]
        simp only [f,if_true,if_neg va.symm,if_neg vb.symm,if_neg ab.symm]
        ring
    refine ⟨g,gc,?_,fun t t0 => ⟨(hg t).1,?_⟩⟩
    · rw [(hg 0).2]; simp [f,s]
    · rw [(hg t).2]
      have : 0 < s t := lt_max_of_lt_right (lt_min one_pos t0)
      simp only [f,if_true]
      intro q; linarith
  have top {x y : X} (hx : coordinate T x v = 1) (hy : coordinate T y v = 1) : x = y := by
    have other {x : X} (hx : coordinate T x v = 1) (w) (wv : w ≠ v) : coordinate T x w = 0 := by
      obtain ⟨k,p,hp⟩ := covered T x
      have hk : x ∈ tile T k := ⟨p,hp⟩
      by_cases hw : w ∈ T.labels k
      · have hv : v ∈ T.labels k := by
          by_contra n; rw [coordinate_off T hk n] at hx; exact zero_ne_one hx
        have t := coordinate_total T hk
        rw [← Finset.add_sum_erase _ _ hv,hx] at t
        have z : ∑ w ∈ (T.labels k).erase v, coordinate T x w = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => coordinate_nonneg T x w).mp z w
          (Finset.mem_erase.mpr ⟨wv,hw⟩)
      · exact coordinate_off T hk hw
    refine coordinate_inj T (funext fun w => ?_)
    by_cases wv : w = v
    · rw [wv,hx,hy]
    · rw [other hx w wv,other hy w wv]
  obtain ⟨g,gc,g0,hg⟩ := vertex i (sub hi)
  obtain ⟨g',gc',g0',hg'⟩ := vertex j hj
  have oW : IsOpen {y | 0 < coordinate T y v} := isOpen_lt continuous_const (coordinate_cont T v)
  obtain ⟨N,hN,NW,conn⟩ := (h (g 0)).punctured
    (oW.mem_nhds (show 0 < coordinate T (g 0) v by rw [g0]; exact one_pos))
  let A := ⋃ i ∈ S, tile T i
  let B := ⋃ i ∈ incident T.labels v \ S, tile T i
  have cA : IsClosed A := (Set.toFinite S).isClosed_biUnion fun i _ => (tile_compact T i).isClosed
  have cB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun i _ => (tile_compact T i).isClosed
  have meets {k : I} {g₁ : ℝ → X} (c₁ : Continuous g₁) (z₁ : coordinate T (g₁ 0) v = 1)
      (h₁ : ∀ t, 0 < t → g₁ t ∈ tile T k ∧ coordinate T (g₁ t) v ≠ 1) :
      ∃ y ∈ N \ {g 0}, y ∈ tile T k := by
    have hN' : N ∈ 𝓝 (g₁ 0) := by rwa [top z₁ g0]
    have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), g₁ t ∈ N :=
      ((c₁.tendsto 0).eventually hN').filter_mono nhdsWithin_le_nhds
    obtain ⟨t,tN,t0⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨g₁ t,⟨tN,fun q => (h₁ t t0).2 (by rw [mem_singleton_iff.mp q,g0])⟩,(h₁ t t0).1⟩
  obtain ⟨y,hy,ya⟩ := meets gc g0 hg
  obtain ⟨y',hy',ya'⟩ := meets gc' g0' hg'
  obtain ⟨x,hx,xA,xB⟩ := isPreconnected_closed_iff.mp conn A B cA cB (fun x hx => by
      obtain ⟨k,vk,xk⟩ := in_tile T (NW hx.1)
      by_cases kS : k ∈ S
      · exact .inl (mem_iUnion₂.mpr ⟨k,kS,xk⟩)
      · exact .inr (mem_iUnion₂.mpr ⟨k,⟨vk,kS⟩,xk⟩))
    ⟨y,hy,mem_iUnion₂.mpr ⟨i,hi,ya⟩⟩ ⟨y',hy',mem_iUnion₂.mpr ⟨j,⟨hj,out⟩,ya'⟩⟩
  obtain ⟨k,kS,xk⟩ := mem_iUnion₂.mp xA
  obtain ⟨l,lS,xl⟩ := mem_iUnion₂.mp xB
  have kl : k ≠ l := by rintro rfl; exact lS.2 kS
  refine lS.2 (clos k kS l lS.1 (le_antisymm ((p080_l02 T k l).2 kl) ?_))
  by_contra small
  have one : (T.labels k ∩ T.labels l).card ≤ 1 := by omega
  have only (w) (wv : w ≠ v) : coordinate T x w = 0 := by
    by_cases w1 : w ∈ T.labels k
    · by_cases w2 : w ∈ T.labels l
      · exact (wv (Finset.card_le_one.mp one w (Finset.mem_inter.mpr ⟨w1,w2⟩) v
          (Finset.mem_inter.mpr ⟨sub kS,lS.1⟩))).elim
      · exact coordinate_off T xl w2
    · exact coordinate_off T xk w1
  have t := coordinate_total T xk
  rw [← Finset.add_sum_erase _ _ (sub kS),
    Finset.sum_eq_zero fun w hw => only w (Finset.ne_of_mem_erase hw),add_zero] at t
  exact hx.2 (top t g0)

/-- The first two conditions of Definition 4.16 hold for every finite triangulation of a surface with
boundary. -/
theorem natural_stars [Finite I] (h : definition_4_6 1 X) :
    (∀ e : Finset V, e.card = 2 → (edgeStar T.labels e).Nonempty →
      BoundaryEdge T.labels e ∨ ∃ i j, i ≠ j ∧ edgeStar T.labels e = {i,j}) ∧
    ∀ v, (incident T.labels v).Nonempty → cyclicStar T.labels v ∨ openStar T.labels v := by
  obtain rfl : ‹DecidableEq V› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have edges : ∀ e : Finset V, e.card = 2 → (edgeStar T.labels e).Nonempty →
      BoundaryEdge T.labels e ∨ ∃ i j, i ≠ j ∧ edgeStar T.labels e = {i,j} := by
    rintro e he ⟨i,hi⟩
    by_cases o : ∃ j, j ≠ i ∧ e ⊆ T.labels j
    · obtain ⟨j,ji,hj⟩ := o
      refine .inr ⟨i,j,ji.symm,Set.ext fun k => ⟨fun hk => ?_,?_⟩⟩
      · by_contra n
        simp only [mem_insert_iff,mem_singleton_iff,not_or] at n
        exact no_three T h ji.symm (Ne.symm n.1) (Ne.symm n.2) he hi hj hk
      · rintro (rfl | rfl)
        · exact hi
        · exact hj
    · push Not at o
      exact .inl ⟨he,i,Set.ext fun k => ⟨fun hk => by_contra fun n => o k n hk,
        fun hk => mem_singleton_iff.mp hk ▸ hi⟩⟩
  refine ⟨edges,fun v used => ?_⟩
  have irr (i) : ¬ adjacent T.labels i i := by
    intro q; unfold adjacent at q; rw [Finset.inter_self,T.three] at q; omega
  have symm (i j) (q : adjacent T.labels i j) : adjacent T.labels j i := by
    unfold adjacent at *; rwa [Finset.inter_comm]
  have common {i j : I} (hi : v ∈ T.labels i) (hj : v ∈ T.labels j) (q : adjacent T.labels i j) :
      ∃ a : Pair V, v ∈ a.val ∧ a.val = T.labels i ∩ T.labels j :=
    ⟨⟨_,q⟩,Finset.mem_inter.mpr ⟨hi,hj⟩,rfl⟩
  have three := T.three
  obtain ⟨l,nodup,mem,chain,l0,shape⟩ := line_or_ring (R := adjacent T.labels) symm irr used
    (by
      intro i hi j hj k hk l hl ij ik il
      by_contra n
      simp only [not_or] at n
      obtain ⟨a,va,ea⟩ := common hi hj ij
      obtain ⟨b,vb,eb⟩ := common hi hk ik
      obtain ⟨c,vc,ec⟩ := common hi hl il
      have sa := ea.le.trans Finset.inter_subset_left
      have sa' := ea.le.trans Finset.inter_subset_right
      have sb := eb.le.trans Finset.inter_subset_left
      have sb' := eb.le.trans Finset.inter_subset_right
      have sc := ec.le.trans Finset.inter_subset_left
      have sc' := ec.le.trans Finset.inter_subset_right
      have iv {m} (q : adjacent T.labels i m) : i ≠ m := by rintro rfl; exact irr _ q
      obtain ⟨d,-,-,-,all⟩ := other_edge three va sa
      have bad {p : Pair V} {m m' : I} (im : adjacent T.labels i m) (im' : adjacent T.labels i m')
          (mm : m ≠ m') (s : p.val ⊆ T.labels i) (s' : p.val ⊆ T.labels m)
          (s'' : p.val ⊆ T.labels m') : False :=
        no_three T h (iv im) (iv im') mm p.property s s' s''
      rcases all b vb sb with rfl | rfl
      · exact bad ij ik n.1 sa sa' sb'
      rcases all c vc sc with rfl | rfl
      · exact bad ij il n.2.1 sa sa' sc'
      · exact bad ik il n.2.2 sb sb' sc')
    (fun S sub ne clos => linked T h v sub ne clos)
  rcases shape with ring | ⟨first,last⟩
  · left
    obtain ⟨i,t,rfl⟩ := List.exists_cons_of_ne_nil l0
    refine ⟨i,t,nodup,mem,?_⟩
    have := List.isChain_append.mpr ⟨chain,List.isChain_singleton i,fun x hx y hy => ?_⟩
    · simpa using this
    · rw [List.getLast?_eq_some_getLast l0] at hx
      cases hx
      cases hy
      exact ring
  right
  -- A triangle with at most one neighbor has an exposed edge at the vertex.
  have expose {i : I} (hi : v ∈ T.labels i) {a : Pair V} (va : v ∈ a.val) (sa : a.val ⊆ T.labels i)
      (n : ¬ BoundaryEdge T.labels a.val) : ∃ j, v ∈ T.labels j ∧ adjacent T.labels i j ∧
        a.val ⊆ T.labels j := by
    rcases edges a.val a.property ⟨i,sa⟩ with b | ⟨p,q,pq,e⟩
    · exact (n b).elim
    obtain ⟨j,ji,hj⟩ : ∃ j, i ≠ j ∧ a.val ⊆ T.labels j := by
      have m : i ∈ edgeStar T.labels a.val := sa
      rw [e] at m
      rcases m with rfl | m
      · exact ⟨q,pq,e.ge (.inr rfl)⟩
      · rw [mem_singleton_iff.mp m]; exact ⟨p,pq.symm,e.ge (.inl rfl)⟩
    refine ⟨j,hj va,le_antisymm ((p080_l02 T i j).2 ji) ?_,hj⟩
    exact a.property.ge.trans (Finset.card_le_card (Finset.subset_inter sa hj))
  have start {i : I} (hi : v ∈ T.labels i) : ∃ a b : Pair V, a ≠ b ∧ v ∈ a.val ∧ v ∈ b.val ∧
      a.val ⊆ T.labels i ∧ b.val ⊆ T.labels i := by
    have c : ((T.labels i).erase v).card = 2 := by rw [Finset.card_erase_of_mem hi,T.three]
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [c]; norm_num)
    have my := Finset.mem_erase.mp hy
    have sa : ({v,y} : Finset V) ⊆ T.labels i := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hi
      · rw [Finset.mem_singleton.mp hz]; exact my.2
    let a : Pair V := ⟨{v,y},Finset.card_pair my.1.symm⟩
    obtain ⟨b,ba,vb,sb,-⟩ := other_edge three (a := a) (x := v) (by simp [a]) sa
    exact ⟨a,b,ba.symm,by simp [a],vb,sa,sb⟩
  have exposed {i : I} (hi : v ∈ T.labels i) (few : ∀ j ∈ incident T.labels v,
      ∀ k ∈ incident T.labels v, adjacent T.labels i j → adjacent T.labels i k → j = k) :
      ∃ a : Pair V, v ∈ a.val ∧ a.val ⊆ T.labels i ∧ BoundaryEdge T.labels a.val := by
    obtain ⟨a,b,ab,va,vb,sa,sb⟩ := start hi
    by_contra! n
    obtain ⟨j,vj,ij,aj⟩ := expose hi va sa (n a va sa)
    obtain ⟨k,vk,ik,bk⟩ := expose hi vb sb (n b vb sb)
    obtain rfl := few j vj k vk ij ik
    have e : (⟨T.labels i ∩ T.labels j,ij⟩ : Pair V).val = T.labels i ∩ T.labels j := rfl
    exact ab ((shared e sa aj).trans (shared e sb bk).symm)
  have vh := (mem _).mp (List.head_mem l0)
  have vt := (mem _).mp (List.getLast_mem l0)
  refine (fun ⟨a,b,ha,hb,ab⟩ => ⟨l,l.head l0,l.getLast l0,a,b,nodup,mem,chain,
    List.head?_eq_some_head l0,List.getLast?_eq_some_getLast l0,ha,hb,ab⟩ :
    (∃ a b, rimEnd T.labels v (l.head l0) a ∧ rimEnd T.labels v (l.getLast l0) b ∧ a ≠ b) → _) ?_
  by_cases one : l.head l0 = l.getLast l0
  · obtain ⟨a,b,ab,va,vb,sa,sb⟩ := start vh
    have single (j) (hj : v ∈ T.labels j) : ¬ adjacent T.labels (l.head l0) j := by
      intro q
      have len : l.length = 1 := by
        have hd := List.head_eq_getElem l0
        have hl := List.getLast_eq_getElem l0
        have := nodup.getElem_inj_iff.mp (hd.symm.trans (one.trans hl))
        have := List.length_pos_iff.mpr l0
        omega
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
      have := List.mem_singleton.mp ((mem j).mpr hj)
      subst this
      exact irr _ q
    have ex (c : Pair V) (vc : v ∈ c.val) (sc : c.val ⊆ T.labels (l.head l0)) :
        BoundaryEdge T.labels c.val := by
      by_contra n
      obtain ⟨j,vj,q,-⟩ := expose vh vc sc n
      exact single j vj q
    exact ⟨a.val,b.val,⟨ex a va sa,va,sa⟩,one ▸ ⟨ex b vb sb,vb,sb⟩,fun e => ab (Subtype.ext e)⟩
  · obtain ⟨a,va,sa,ea⟩ := exposed vh first
    obtain ⟨b,vb,sb,eb⟩ := exposed vt last
    refine ⟨a.val,b.val,⟨ea,va,sa⟩,⟨eb,vb,sb⟩,fun e => one ?_⟩
    obtain ⟨-,i,hi⟩ := ea
    exact (mem_singleton_iff.mp (hi.le sa)).trans
      (mem_singleton_iff.mp (hi.le (show a.val ⊆ _ from e ▸ sb))).symm

end Mesh

end
end Kinsey.TopologyOfSurfaces.Chapter05
