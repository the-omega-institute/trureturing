/- GID: D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFour/CycleSectors
   generality: I
   mirror-B: none(waiver:covered-by-degree-four-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.List.FinRange, mathlib/module/Mathlib.Data.Fintype.Prod]
   utility: none
   digest: Normalize the exceptional margins into five cycle sectors and enumerate their hosts. -/

module

import all D5.S3.Combinatorics.Graph.Distances.RadialMoore.DegreeFour.RootedGraph
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod

namespace DegreeFour

def DegreeFour (a : Adjacency) : Prop :=
  ∀ u, Vertex.vertices.countP (a u) = 4

theorem degree_relabel [Fintype V] [DecidableEq V] (e : Vertex ≃ V)
    (a : Adj V) (h : ∀ u, (neighbors a u).card = 4) :
    DegreeFour (fun x y => a (e x) (e y)) := by
  intro u
  have hp : List.Perm (Vertex.vertices.map e) (universeList V) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact Vertex.vertices_nodup.map e.injective
    · exact Finset.nodup_toList _
    · ext w
      simp [Vertex.mem_vertices, e.surjective w]
  change Vertex.vertices.countP (a (e u) ∘ e) = 4
  rw [← List.countP_map (f := e) (p := a (e u)), hp.countP_eq,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  have he : ((universeList V).filter (a (e u))).toFinset = neighbors a (e u) := by
    ext w
    simp [neighbors]
  rw [he, h]

theorem head_filter {a : Adjacency} (ht : LabelledTree a) (b : Branch) :
    Vertex.vertices.filter (a (.head b)) =
      .root :: (List.finRange 3).map (Vertex.leaf b) := by
  have he : a (.head b) = (fun v => match v with
    | .root => true | .leaf c _ => b == c | _ => false) := funext (ht.2.2.1 b)
  rw [he]
  fin_cases b <;> decide +kernel

theorem leaf_score_head {a : Adjacency} (ht : LabelledTree a)
    (b c : Branch) (i : Slot) :
    score a (.leaf b i) (.head c) = if b = c then 1 else compatible a b i c := by
  unfold score
  rw [ht.1 (.leaf b i) (.head c), ht.2.2.1 c (.leaf b i)]
  rw [← List.countP_filter, head_filter ht]
  simp only [List.countP_cons, List.countP_map]
  rw [ht.1 (.leaf b i) .root, ht.2.1 (.leaf b i)]
  by_cases hbc : b = c
  · subst c
    simp [ht.2.2.2]
  · rw [ite_eq_right hbc]
    have hcb : (c == b) = false := beq_eq_false_iff_ne.mpr (Ne.symm hbc)
    simp [hcb, compatible, Function.comp_def]

theorem score_symmetric {a : Adjacency} (ht : LabelledTree a) (u v : Vertex) :
    score a u v = score a v u := by
  unfold score
  rw [ht.1 u v]
  congr 1
  apply List.countP_congr
  intro w _
  rw [Bool.and_comm]

theorem head_score_root {a : Adjacency} (ht : LabelledTree a) (b : Branch) :
    score a (.head b) .root = 1 := by
  unfold score
  rw [ht.2.2.1 b .root]
  have he : (fun w => a (.head b) w && a .root w) =
      (fun w => a .root w && a (.head b) w) := funext (fun _ => Bool.and_comm ..)
  rw [he, ← List.countP_filter, head_filter ht]
  simp [ht.2.1 .root, ht.2.1 (.leaf _ _)]

theorem head_score_head {a : Adjacency} (ht : LabelledTree a) (b c : Branch) :
    score a (.head b) (.head c) = if b = c then 4 else 1 := by
  unfold score
  rw [ht.2.2.1 b (.head c), ← List.countP_filter, head_filter ht]
  have he : (a (.head b) ∘ Vertex.leaf c) = (fun _ => b == c) :=
    funext (fun i => ht.2.2.1 b (.leaf c i))
  simp only [List.countP_cons, List.countP_map, he, ht.2.2.1 b .root]
  by_cases hn : b = c
  · subst c
    simp
  · have hbc : (b == c) = false := beq_eq_false_iff_ne.mpr hn
    simp [hn, hbc]

theorem compatible_same {a : Adjacency} (ht : LabelledTree a)
    (b : Branch) (i : Slot) : compatible a b i b = 0 := by
  simp [compatible, ht.2.2.2]

theorem degree_eq_margins {a : Adjacency} (ht : LabelledTree a) (b : Branch) (i : Slot) :
    Vertex.vertices.countP (a (.leaf b i)) =
      1 + compatible a b i 0 + compatible a b i 1 +
      compatible a b i 2 + compatible a b i 3 := by
  unfold Vertex.vertices
  simp only [List.countP_cons, List.countP_append, List.countP_map, List.countP_flatMap]
  rw [ht.1 (.leaf b i) .root, ht.2.1 (.leaf b i)]
  have hheads : (a (.leaf b i) ∘ Vertex.head) = (fun c => c == b) := by
    funext c
    change a (.leaf b i) (.head c) = (c == b)
    rw [ht.1 (.leaf b i) (.head c), ht.2.2.1 c (.leaf b i)]
  rw [hheads]
  have hone : (List.finRange 4).countP (fun c => c == b) = 1 := by
    fin_cases b <;> decide +kernel
  rw [hone]
  change (1 + 0) + (compatible a b i 0 +
    (compatible a b i 1 + (compatible a b i 2 + (compatible a b i 3 + 0)))) = _
  omega

abbrev LeafPosition := Branch × Slot

def Missing (m : Margin) (c : Branch) (x : LeafPosition) : Prop :=
  x.1 ≠ c ∧ m x.1 x.2 c = 0

def Doubled (m : Margin) (c : Branch) (x : LeafPosition) : Prop :=
  x.1 ≠ c ∧ m x.1 x.2 c = 2

def LeafProfile (m : Margin) (b : Branch) (i : Slot) : Prop :=
  (∀ c, c ≠ b → m b i c = 1) ∨
    ∃ c d, c ≠ b ∧ d ≠ b ∧ c ≠ d ∧
      ∀ j, j ≠ b → m b i j = if j = c then 0 else if j = d then 2 else 1

def HeadProfile (m : Margin) (c : Branch) : Prop :=
  (∀ x, ¬ Missing m c x ∧ ¬ Doubled m c x) ∨
    ∃ p q, ∀ x, (Missing m c x ↔ x = p) ∧ (Doubled m c x ↔ x = q)

theorem head_profile {a : Adjacency} (ht : LabelledTree a)
    (hrow : ∀ u, ExactRow a u) (c : Branch) : HeadProfile (compatible a) c := by
  have hc (b : Branch) (i : Slot) (h : b ≠ c) :
      score a (.head c) (.leaf b i) = compatible a b i c := by
    rw [score_symmetric ht, leaf_score_head ht, ite_eq_right h]
  have outside {u : Vertex} (hu : u ≠ .head c) (hs : score a (.head c) u ≠ 1) :
      ∃ b i, b ≠ c ∧ u = .leaf b i := by
    cases u with
    | root => exact (hs (head_score_root ht c)).elim
    | head b =>
      by_cases hh : c = b
      · subst b; contradiction
      · exact (hs (by rw [head_score_head ht c b, ite_eq_right hh])).elim
    | leaf b i =>
      by_cases hh : b = c
      · apply False.elim
        apply hs
        rw [score_symmetric ht, leaf_score_head ht, ite_eq_left hh]
      · exact ⟨b, i, hh, rfl⟩
  rcases hrow (.head c) with hall | ⟨o, r, hon, hrn, ho, hr, hrest⟩
  · left
    rintro ⟨b, i⟩
    constructor
    · rintro ⟨hn, hz⟩
      have hh := hall (.leaf b i) (by simp)
      rw [hc b i hn, hz] at hh
      contradiction
    · rintro ⟨hn, hz⟩
      have hh := hall (.leaf b i) (by simp)
      rw [hc b i hn, hz] at hh
      contradiction
  · obtain ⟨b, i, hbc, rfl⟩ := outside hon (by rw [ho]; decide)
    obtain ⟨d, j, hdc, rfl⟩ := outside hrn (by rw [hr]; decide)
    right
    refine ⟨(b,i), (d,j), ?_⟩
    rintro ⟨p, k⟩
    have neq : Vertex.leaf p k ≠ .head c := by simp
    constructor
    · constructor
      · rintro ⟨hpc, hw⟩
        have hs := (hc p k hpc).trans hw
        by_contra hn
        have hv : Vertex.leaf p k ≠ .leaf b i := by
          intro he
          exact hn (Prod.ext (Vertex.leaf.inj he).1 (Vertex.leaf.inj he).2)
        by_cases he : Vertex.leaf p k = .leaf d j
        · rw [he, hr] at hs
          contradiction
        · rw [hrest _ neq hv he] at hs
          contradiction
      · intro he
        cases he
        exact ⟨hbc, (hc b i hbc).symm.trans ho⟩
    · constructor
      · rintro ⟨hpc, hw⟩
        have hs := (hc p k hpc).trans hw
        by_contra hn
        have hv : Vertex.leaf p k ≠ .leaf d j := by
          intro he
          exact hn (Prod.ext (Vertex.leaf.inj he).1 (Vertex.leaf.inj he).2)
        by_cases he : Vertex.leaf p k = .leaf b i
        · rw [he, ho] at hs
          contradiction
        · rw [hrest _ neq he hv] at hs
          contradiction
      · intro he
        cases he
        exact ⟨hdc, (hc d j hdc).symm.trans hr⟩

theorem leaf_profile {a : Adjacency} (ht : LabelledTree a)
    (hrow : ∀ u, ExactRow a u) (hd : DegreeFour a) (b : Branch) (i : Slot) :
    LeafProfile (compatible a) b i := by
  let u := Vertex.leaf b i
  let m := compatible a b i
  have hscore (c : Branch) (hc : c ≠ b) : score a u (.head c) = m c :=
    (leaf_score_head ht b c i).trans (ite_eq_right (Ne.symm hc) ..)
  have hsum : 1 + m 0 + m 1 + m 2 + m 3 = 4 :=
    (degree_eq_margins ht b i).symm.trans (hd u)
  have hself : m b = 0 := compatible_same ht b i
  have hm (c : Branch) (hc : c ≠ b) : m c ≤ 2 := by
    rw [← hscore c hc]
    exact (hrow u).bound.1 _ (by simp [u])
  have uniq2 (c d : Branch) (hc : c ≠ b) (hh : d ≠ b) (v : m c = 2) (w : m d = 2) :
      c = d := by
    have h1 : 2 ≤ score a u (.head c) := by rw [hscore c hc, v]
    have h2 : 2 ≤ score a u (.head d) := by rw [hscore d hh, w]
    exact Vertex.head.inj ((hrow u).bound.2 _ _ (by simp [u]) (by simp [u]) h1 h2)
  have uniq0 (c d : Branch) (hc : c ≠ b) (hh : d ≠ b) (v : m c = 0) (w : m d = 0) :
      c = d := by
    have h1 : score a u (.head c) = 0 := (hscore c hc).trans v
    have h2 : score a u (.head d) = 0 := (hscore d hh).trans w
    rcases hrow u with ha | ⟨o,r,_,_,ho,hr,hrest⟩
    · have h := ha (.head c) (by simp [u])
      omega
    · have eqo (x : Branch) (hx : score a u (.head x) = 0) : Vertex.head x = o := by
        by_contra he
        by_cases her : Vertex.head x = r
        · rw [her, hr] at hx
          contradiction
        · have h := hrest (.head x) (by simp [u]) he her
          omega
      exact Vertex.head.inj ((eqo c h1).trans (eqo d h2).symm)
  have boundVals (j : Branch) : m j ≤ 2 := by
    by_cases hj : j = b
    · subst j; omega
    · exact hm j hj
  have small (x y z : Fin 3) :
      x.val + y.val + z.val = 3 →
       (x.val = 1 ∧ y.val = 1 ∧ z.val = 1) ∨
       (x.val = 0 ∧ y.val = 2) ∨ (x.val = 0 ∧ z.val = 2) ∨
       (y.val = 0 ∧ x.val = 2) ∨ (y.val = 0 ∧ z.val = 2) ∨
       (z.val = 0 ∧ x.val = 2) ∨ (z.val = 0 ∧ y.val = 2) := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  let f (j : Branch) : Fin 3 := ⟨m j, by have h := boundVals j; omega⟩
  have exists_other :
      (∀ c, c ≠ b → m c = 1) ∨
        (∃ c d, c ≠ b ∧ d ≠ b ∧ m c = 0 ∧ m d = 2) := by
    have prep : (∀ x : Branch, (f x).val = m x) := fun _ => rfl
    fin_cases b
    · have hself' : m 0 = 0 := hself
      have hs := small (f 1) (f 2) (f 3)
      simp only [prep] at hs
      rcases hs (by omega) with ⟨hx,hy,hz⟩ | h | h | h | h | h | h
      · left; intro c hc; fin_cases c <;> first | assumption | exact ((by decide : ¬ (_ ≠ _)) hc).elim
      · exact Or.inr ⟨1, 2, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨1, 3, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨2, 1, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨2, 3, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨3, 1, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨3, 2, by decide, by decide, h.1, h.2⟩
    · have hself' : m 1 = 0 := hself
      have hs := small (f 0) (f 2) (f 3)
      simp only [prep] at hs
      rcases hs (by omega) with ⟨hx,hy,hz⟩ | h | h | h | h | h | h
      · left; intro c hc; fin_cases c <;> first | assumption | exact ((by decide : ¬ (_ ≠ _)) hc).elim
      · exact Or.inr ⟨0, 2, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨0, 3, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨2, 0, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨2, 3, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨3, 0, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨3, 2, by decide, by decide, h.1, h.2⟩
    · have hself' : m 2 = 0 := hself
      have hs := small (f 0) (f 1) (f 3)
      simp only [prep] at hs
      rcases hs (by omega) with ⟨hx,hy,hz⟩ | h | h | h | h | h | h
      · left; intro c hc; fin_cases c <;> first | assumption | exact ((by decide : ¬ (_ ≠ _)) hc).elim
      · exact Or.inr ⟨0, 1, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨0, 3, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨1, 0, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨1, 3, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨3, 0, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨3, 1, by decide, by decide, h.1, h.2⟩
    · have hself' : m 3 = 0 := hself
      have hs := small (f 0) (f 1) (f 2)
      simp only [prep] at hs
      rcases hs (by omega) with ⟨hx,hy,hz⟩ | h | h | h | h | h | h
      · left; intro c hc; fin_cases c <;> first | assumption | exact ((by decide : ¬ (_ ≠ _)) hc).elim
      · exact Or.inr ⟨0, 1, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨0, 2, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨1, 0, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨1, 2, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨2, 0, by decide, by decide, h.1, h.2⟩
      · exact Or.inr ⟨2, 1, by decide, by decide, h.1, h.2⟩
  rcases exists_other with hall | ⟨c,d,hc,hdd,h0,h2⟩
  · exact Or.inl hall
  · refine Or.inr ⟨c, d, hc, hdd, by intro h; rw [h] at h0; omega, ?_⟩
    intro j hj
    by_cases hjc : j = c
    · subst j; simpa using h0
    · by_cases hjd : j = d
      · subst j; simpa [hjc] using h2
      · rw [ite_eq_right hjc, ite_eq_right hjd]
        have hb := hm j hj
        have hz : m j ≠ 0 := fun h => hjc (uniq0 j c hj hc h h0)
        have hs : m j ≠ 2 := fun h => hjd (uniq2 j d hj hdd h h2)
        change m j = 1
        omega

end DegreeFour

namespace DegreeFour

def ArcAt (m : Margin) (c d : Branch) (x : LeafPosition) : Prop :=
  Missing m c x ∧ Doubled m d x

theorem missing_unique {m : Margin} (h : ∀ c, HeadProfile m c) {c x y}
    (hx : Missing m c x) (hy : Missing m c y) : x = y := by
  rcases h c with he | ⟨p, q, hq⟩
  · exact ((he x).1 hx).elim
  · exact ((hq x).1.mp hx).trans ((hq y).1.mp hy).symm

theorem doubled_unique {m : Margin} (h : ∀ c, HeadProfile m c) {c x y}
    (hx : Doubled m c x) (hy : Doubled m c y) : x = y := by
  rcases h c with he | ⟨p, q, hq⟩
  · exact ((he x).2 hx).elim
  · exact ((hq x).2.mp hx).trans ((hq y).2.mp hy).symm

theorem arc_ne {m : Margin} {c d x} (h : ArcAt m c d x) : c ≠ d := by
  intro he
  subst d
  have eq := h.1.2.symm.trans h.2.2
  contradiction

theorem leaf_profile_at {m : Margin} {x : LeafPosition} (h : LeafProfile m x.1 x.2)
    {c d} (ha : ArcAt m c d x) :
    ∀ j, j ≠ x.1 → m x.1 x.2 j = if j = c then 0 else if j = d then 2 else 1 := by
  rcases h with he | ⟨p, q, hp, hq, hpq, he⟩
  · have := he c ha.1.1.symm
    rw [ha.1.2] at this
    contradiction
  · have hc : c = p := by
      have h0 := he c ha.1.1.symm
      rw [ha.1.2] at h0
      split at h0
      · assumption
      · split at h0 <;> contradiction
    have hd : d = q := by
      have h2 := he d ha.2.1.symm
      rw [ha.2.2] at h2
      split at h2
      · contradiction
      · split at h2
        · assumption
        · contradiction
    simpa only [hc, hd] using he

theorem exists_successor {m : Margin} (hl : ∀ b i, LeafProfile m b i)
    {c x} (hx : Missing m c x) : ∃ d, ArcAt m c d x := by
  rcases hl x.1 x.2 with hall | ⟨p, q, hp, hq, hpq, hrest⟩
  · have h := hall c hx.1.symm
    rw [hx.2] at h
    contradiction
  · have hc : c = p := by
      have h0 := hrest c hx.1.symm
      rw [hx.2] at h0
      split at h0
      · assumption
      · split at h0 <;> contradiction
    exact ⟨q, hx, hq.symm, by simpa [hpq.symm] using hrest q hq⟩

theorem margin_permutation {m : Margin} (hl : ∀ b i, LeafProfile m b i)
    (hh : ∀ c, HeadProfile m c) :
    ∃ f : Branch → Branch, Function.Injective f ∧
      ∀ c d, (∃ x, ArcAt m c d x) ↔ f c = d ∧ c ≠ d := by
  classical
  let f (c : Branch) :=
    if h : ∃ d x, ArcAt m c d x then h.choose else c
  have of_arc {c d x} (ha : ArcAt m c d x) : f c = d := by
    have he : ∃ d x, ArcAt m c d x := ⟨d,x,ha⟩
    simp only [f, dite_eq_left he]
    obtain ⟨y, hy⟩ := he.choose_spec
    have hxy := missing_unique hh hy.1 ha.1
    subst y
    have hp := leaf_profile_at (hl x.1 x.2) ha he.choose hy.2.1.symm
    rw [hy.2.2] at hp
    split at hp
    · contradiction
    · split at hp
      · assumption
      · contradiction
  have of_move {c} (hc : c ≠ f c) : ∃ x, ArcAt m c (f c) x := by
    by_cases he : ∃ d x, ArcAt m c d x
    · simpa only [f, dite_eq_left he] using he.choose_spec
    · exact (hc (by rw [show f c = c from dite_eq_right he])).elim
  have fixed_no_doubled {c x} (hc : c = f c) (hx : Doubled m c x) : False := by
    rcases hh c with ha | ⟨p,q,hp⟩
    · exact (ha x).2 hx
    · obtain ⟨d, hd⟩ := exists_successor hl ((hp p).1.mpr rfl)
      exact arc_ne hd (hc.trans (of_arc hd))
  refine ⟨f, ?_, ?_⟩
  · intro c d hcd
    by_cases hc : c = f c
    · by_cases hd : d = f d
      · exact hc.trans (hcd.trans hd.symm)
      · obtain ⟨x, hx⟩ := of_move hd
        apply (fixed_no_doubled hc (x := x) ?_).elim
        rw [hc, hcd]
        exact hx.2
    · by_cases hd : d = f d
      · obtain ⟨x, hx⟩ := of_move hc
        apply (fixed_no_doubled hd (x := x) ?_).elim
        rw [hd, ← hcd]
        exact hx.2
      · obtain ⟨x,hx⟩ := of_move hc
        obtain ⟨y,hy⟩ := of_move hd
        obtain rfl := doubled_unique hh hx.2 (hcd.symm ▸ hy.2)
        have hp := leaf_profile_at (hl x.1 x.2) hx d hy.1.1.symm
        rw [hy.1.2] at hp
        split at hp
        · exact (by assumption : d = c).symm
        · split at hp <;> contradiction
  · intro c d
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨of_arc hx, arc_ne hx⟩
    · rintro ⟨rfl, h⟩
      exact of_move h

def quartet (a b c d : Branch) : Branch → Branch
  | 0 => a | 1 => b | 2 => c | 3 => d

theorem quartet_universal (f : Branch → Branch) : quartet (f 0) (f 1) (f 2) (f 3) = f := by
  funext x
  fin_cases x <;> rfl

def CycleLabel (f : Branch → Branch) (s : Fin 5) (p : Branch → Branch) : Prop :=
    Function.Injective p ∧
      ∀ b c, (b,c) ∈ sector s ↔ f (p b) = p c ∧ b ≠ c
private theorem cycle0 : CycleLabel (quartet 0 1 2 3) 0 (quartet 0 1 2 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle1 : CycleLabel (quartet 0 1 3 2) 1 (quartet 2 3 0 1) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle2 : CycleLabel (quartet 0 2 1 3) 1 (quartet 1 2 0 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle3 : CycleLabel (quartet 0 2 3 1) 2 (quartet 1 2 3 0) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle4 : CycleLabel (quartet 0 3 1 2) 2 (quartet 1 3 2 0) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle5 : CycleLabel (quartet 0 3 2 1) 1 (quartet 1 3 0 2) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle6 : CycleLabel (quartet 1 0 2 3) 1 (quartet 0 1 2 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle7 : CycleLabel (quartet 1 0 3 2) 4 (quartet 0 1 2 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle8 : CycleLabel (quartet 1 2 0 3) 2 (quartet 0 1 2 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle9 : CycleLabel (quartet 1 2 3 0) 3 (quartet 0 1 2 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle10 : CycleLabel (quartet 1 3 0 2) 3 (quartet 0 1 3 2) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle11 : CycleLabel (quartet 1 3 2 0) 2 (quartet 0 1 3 2) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle12 : CycleLabel (quartet 2 0 1 3) 2 (quartet 0 2 1 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle13 : CycleLabel (quartet 2 0 3 1) 3 (quartet 0 2 3 1) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle14 : CycleLabel (quartet 2 1 0 3) 1 (quartet 0 2 1 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle15 : CycleLabel (quartet 2 1 3 0) 2 (quartet 0 2 3 1) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle16 : CycleLabel (quartet 2 3 0 1) 4 (quartet 0 2 1 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle17 : CycleLabel (quartet 2 3 1 0) 3 (quartet 0 2 1 3) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle18 : CycleLabel (quartet 3 0 1 2) 3 (quartet 0 3 2 1) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle19 : CycleLabel (quartet 3 0 2 1) 2 (quartet 0 3 1 2) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle20 : CycleLabel (quartet 3 1 0 2) 2 (quartet 0 3 2 1) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle21 : CycleLabel (quartet 3 1 2 0) 1 (quartet 0 3 1 2) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle22 : CycleLabel (quartet 3 2 0 1) 3 (quartet 0 3 1 2) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide
private theorem cycle23 : CycleLabel (quartet 3 2 1 0) 4 (quartet 0 3 1 2) := by
  constructor
  · intro b c; fin_cases b <;> fin_cases c <;> decide
  · intro b c; fin_cases b <;> fin_cases c <;> decide

theorem all_quartets (a b c d : Branch) (h : Function.Injective (quartet a b c d)) :
    ∃ s p, CycleLabel (quartet a b c d) s p := by
  have h01 : a ≠ b := fun e => (by decide : (0 : Branch) ≠ 1) (h e)
  have h02 : a ≠ c := fun e => (by decide : (0 : Branch) ≠ 2) (h e)
  have h03 : a ≠ d := fun e => (by decide : (0 : Branch) ≠ 3) (h e)
  have h12 : b ≠ c := fun e => (by decide : (1 : Branch) ≠ 2) (h e)
  have h13 : b ≠ d := fun e => (by decide : (1 : Branch) ≠ 3) (h e)
  have h23 : c ≠ d := fun e => (by decide : (2 : Branch) ≠ 3) (h e)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact (h01 rfl).elim
    | exact (h02 rfl).elim
    | exact (h03 rfl).elim
    | exact (h12 rfl).elim
    | exact (h13 rfl).elim
    | exact (h23 rfl).elim
    | exact ⟨_, _, cycle0⟩
    | exact ⟨_, _, cycle1⟩
    | exact ⟨_, _, cycle2⟩
    | exact ⟨_, _, cycle3⟩
    | exact ⟨_, _, cycle4⟩
    | exact ⟨_, _, cycle5⟩
    | exact ⟨_, _, cycle6⟩
    | exact ⟨_, _, cycle7⟩
    | exact ⟨_, _, cycle8⟩
    | exact ⟨_, _, cycle9⟩
    | exact ⟨_, _, cycle10⟩
    | exact ⟨_, _, cycle11⟩
    | exact ⟨_, _, cycle12⟩
    | exact ⟨_, _, cycle13⟩
    | exact ⟨_, _, cycle14⟩
    | exact ⟨_, _, cycle15⟩
    | exact ⟨_, _, cycle16⟩
    | exact ⟨_, _, cycle17⟩
    | exact ⟨_, _, cycle18⟩
    | exact ⟨_, _, cycle19⟩
    | exact ⟨_, _, cycle20⟩
    | exact ⟨_, _, cycle21⟩
    | exact ⟨_, _, cycle22⟩
    | exact ⟨_, _, cycle23⟩

theorem cycle_normal_form (f : Branch → Branch) (h : Function.Injective f) :
    ∃ (s : Fin 5) (p : Equiv.Perm Branch),
      ∀ b c, (b,c) ∈ sector s ↔ f (p b) = p c ∧ b ≠ c := by
  obtain ⟨s, q, hq, hs⟩ := all_quartets (f 0) (f 1) (f 2) (f 3)
    (quartet_universal f ▸ h)
  refine ⟨s, Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr ⟨hq,rfl⟩), ?_⟩
  intro b c
  change (b,c) ∈ sector s ↔ f (q b) = q c ∧ b ≠ c
  simpa only [quartet_universal] using hs b c

end DegreeFour

namespace DegreeFour

theorem slot_prefix (xs : List Slot) (hx : xs.Nodup) :
    ∃ e : Equiv.Perm Slot, ∀ i : Slot, ∀ j, xs[i.val]? = some j → e i = j := by
  let ys := (List.finRange 3).filter (fun j => !xs.contains j)
  let zs := xs ++ ys
  have hn : zs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx, (by decide : (List.finRange 3).Nodup).filter _, ?_⟩
    intro a ha b hb hab
    subst b
    simp [ys, ha] at hb
  have hfull (j : Slot) : j ∈ zs := by
    by_cases hj : j ∈ xs
    · exact List.mem_append_left _ hj
    · apply List.mem_append_right
      simp [ys, hj, List.mem_finRange]
  have hp : List.Perm zs (List.finRange 3) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hn (by decide)
    ext j
    simp [hfull]
  have hlen : zs.length = 3 := hp.length_eq.trans List.length_finRange
  let f (i : Slot) := zs[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact (hn.getElem_inj).mp he
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩), ?_⟩
  intro i j hij
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hij
  change f i = j
  have hget : zs[i.val]? = some j := by
    rw [List.getElem?_append_left hi, hij]
  exact (List.getElem?_eq_some_iff.mp hget).choose_spec

theorem placement_map (arcs : List Arc) (host : Arc → Branch)
    (h : ∀ e ∈ arcs, host e ≠ e.1 ∧ host e ≠ e.2) :
    arcs.map (fun e => (e, host e)) ∈ place arcs := by
  induction arcs with
  | nil => exact List.mem_cons_self
  | cons e es ih =>
    rw [List.map_cons, place]
    refine List.mem_flatMap.mpr ⟨host e, ?_, ?_⟩
    · have he := h e (by simp)
      exact List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr he.1, bne_iff_ne.mpr he.2⟩⟩
    · refine List.mem_flatMap.mpr ⟨_, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), ?_⟩
      exact List.mem_cons_self

theorem all_margin_sectors {m : Margin}
    (hl : ∀ b i, LeafProfile m b i) (hh : ∀ c, HeadProfile m c) :
    ∃ (s : Fin 5) (arcs : List PlacedArc) (_ : arcs ∈ place (sector s))
      (q : Equiv.Perm Branch) (r : Branch → Equiv.Perm Slot),
      ∀ b i c, b ≠ c → m (q b) (r b i) (q c) = labelledMargin arcs b i c := by
  classical
  obtain ⟨f, hf, hrel⟩ := margin_permutation hl hh
  obtain ⟨s, q, hcycles⟩ := cycle_normal_form f hf
  have harc (e : Arc) :
      e ∈ sector s ↔ ∃ x, ArcAt m (q e.1) (q e.2) x := by
    rcases e with ⟨b,c⟩
    rw [hcycles, hrel]
    exact and_congr_right (fun _ => ⟨fun h h' => h (q.injective h'), fun h h' => h (congrArg q h')⟩)
  let loc (b : Branch) : LeafPosition :=
    if he : ∃ x, Missing m (q b) x then he.choose else (0,0)
  have hloc (e : Arc) (he : e ∈ sector s) : ArcAt m (q e.1) (q e.2) (loc e.1) := by
    obtain ⟨x, hx⟩ := (harc e).mp he
    have hhx : ∃ x, Missing m (q e.1) x := ⟨x,hx.1⟩
    have hu := missing_unique hh hhx.choose_spec hx.1
    simpa only [loc, dite_eq_left hhx, hu] using hx
  let host (e : Arc) : Branch := q.symm (loc e.1).1
  have host_eq (e : Arc) : q (host e) = (loc e.1).1 := q.apply_symm_apply _
  let placed (e : Arc) : PlacedArc := (e, host e)
  let arcs := (sector s).map placed
  have hplaced : arcs ∈ place (sector s) := by
    apply placement_map
    intro e he
    have h := hloc e he
    exact ⟨fun eq => h.1.1 ((host_eq e).symm.trans (congrArg q eq)),
      fun eq => h.2.1 ((host_eq e).symm.trans (congrArg q eq))⟩
  let inHost (b : Branch) := (sector s).filter (fun e => host e == b)
  have hin {b e} (he : e ∈ inHost b) : e ∈ sector s ∧ host e = b :=
    ⟨(List.mem_filter.mp he).1, beq_iff_eq.mp (List.mem_filter.mp he).2⟩
  have hloc_host {b e} (he : e ∈ inHost b) : (loc e.1).1 = q b :=
    (host_eq e).symm.trans (congrArg q (hin he).2)
  have hfilter (b : Branch) : arcs.filter (fun entry => entry.2 == b) =
      (inHost b).map placed := by
    exact List.filter_map
  let slots (b : Branch) := (inHost b).map (fun e => (loc e.1).2)
  have hnodup (b : Branch) : (slots b).Nodup := by
    apply List.Nodup.map_on
    · intro e he g hg hey
      have hx : loc e.1 = loc g.1 := Prod.ext ((hloc_host he).trans (hloc_host hg).symm) hey
      have ha := hloc e (hin he).1
      have hb := hloc g (hin hg).1
      rw [← hx] at hb
      have heq : e.1 = g.1 := by
        by_contra heq
        have he' := leaf_profile_at (hl _ _) ha (q g.1) hb.1.1.symm
        rw [hb.1.2, ite_eq_right (fun hh' => heq (q.injective hh').symm)] at he'
        split at he' <;> contradiction
      have h₁ := ((hcycles e.1 e.2).mp (hin he).1).1
      have h₂ := ((hcycles g.1 g.2).mp (hin hg).1).1
      rw [← heq] at h₂
      exact Prod.ext heq (q.injective (h₁.symm.trans h₂))
    · apply List.Nodup.filter
      fin_cases s <;> decide
  choose r hr using fun b => slot_prefix (slots b) (hnodup b)
  refine ⟨s, arcs, hplaced, q, r, ?_⟩
  intro b i c hbc
  simp only [labelledMargin, hfilter, List.getElem?_map]
  cases he : (inHost b)[i.val]? with
  | some e =>
    have hem := List.mem_of_getElem? he
    have hol := hloc_host hem
    have hor : r b i = (loc e.1).2 := hr b i _ (by simp [slots, he])
    have ha := hloc e (hin hem).1
    have hx : loc e.1 = (q b, r b i) := Prod.ext hol hor.symm
    rw [hx] at ha
    have out := leaf_profile_at (hl (q b) (r b i)) ha (q c)
      (fun h => hbc (q.injective h).symm)
    change m (q b) (r b i) (q c) =
      (if c == e.1 then 0 else if c == e.2 then 2 else 1)
    simpa only [beq_iff_eq, q.apply_eq_iff_eq] using out
  | none =>
    change m (q b) (r b i) (q c) = 1
    rcases hl (q b) (r b i) with hone | ⟨p,d,hp,hd,hpd,hout⟩
    · exact hone _ (fun h => hbc (q.injective h).symm)
    · have hArc : ArcAt m p d (q b, r b i) := by
        exact ⟨⟨hp.symm, by simpa using hout p hp⟩,
          ⟨hd.symm, by simpa [hpd.symm] using hout d hd⟩⟩
      let e : Arc := (q.symm p, q.symm d)
      have he' : e ∈ sector s := (harc e).mpr ⟨_, by simpa [e] using hArc⟩
      have hx : loc e.1 = (q b, r b i) := by
        apply missing_unique hh (c := p)
        · simpa [e] using (hloc e he').1
        · exact hArc.1
      have heIn : e ∈ inHost b := List.mem_filter.mpr
        ⟨he', beq_iff_eq.mpr (q.injective ((host_eq e).trans (congrArg Prod.fst hx)))⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp heIn
      have hlt : j < (inHost b).length := (List.getElem?_eq_some_iff.mp hj).choose
      have bound : (inHost b).length ≤ 3 := by
        have hh := hnodup b
        have le : (slots b).toFinset.card ≤ Fintype.card Slot := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hh, Fintype.card_fin] at le
        simpa [slots] using le
      let ji : Slot := ⟨j, by omega⟩
      have hk : r b ji = (loc e.1).2 := hr b ji _ (by simp [slots, ji, hj])
      have hji : ji = i := (r b).injective (hk.trans (congrArg Prod.snd hx))
      have heq : j = i.val := congrArg Fin.val hji
      rw [heq, he] at hj
      contradiction

end DegreeFour
