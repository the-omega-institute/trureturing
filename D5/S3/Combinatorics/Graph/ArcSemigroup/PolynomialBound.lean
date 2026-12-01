/- GID: D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Arc-generated transformations admit polynomial word compression given the directed labeled-pebble bound. -/

import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound

open Function Relation
open scoped BigOperators

/-- A walk with its exact number of directed steps. -/
inductive Walk {A : Type} (R : A → A → Prop) : A → A → ℕ → Prop
  | nil (a : A) : Walk R a a 0
  | snoc {a b c : A} {k : ℕ} : Walk R a b k → R b c → Walk R a c (k + 1)

private theorem Walk.append {A : Type} {R : A → A → Prop} {a b c : A} {m n : ℕ}
    (p : Walk R a b m) (q : Walk R b c n) : Walk R a c (m + n) := by
  induction q with
  | nil => simpa using p
  | snoc _ h ih => simpa [Nat.add_assoc] using Walk.snoc ih h

private theorem Walk.map {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (h : ∀ a b, R a b → S (f a) (f b)) {a b : A} {n : ℕ}
    (p : Walk R a b n) : Walk S (f a) (f b) n := by
  induction p with
  | nil => exact .nil _
  | snoc _ hs ih => exact .snoc ih (h _ _ hs)

private theorem Walk.toClosure {A : Type} {R : A → A → Prop} {a b : A} {n : ℕ}
    (p : Walk R a b n) : ReflTransGen R a b := by
  induction p with
  | nil => exact .refl
  | snoc _ h ih => exact ih.tail h

/-- Arc generator, in the source's left-to-right evaluation convention. -/
def arcMap {V : Type} [DecidableEq V] (u v : V) (x : V) : V := if x = u then v else x

/-- One arc applied by postcomposition to a transformation. -/
private def ArcStep {V L : Type} [DecidableEq V] (G : Digraph V) (f g : L → V) : Prop :=
  ∃ u v, G.Adj u v ∧ g = arcMap u v ∘ f

/-- Moving one occupied site to a vacant site. On injections this is labeled pebble motion. -/
def HoleStep {V L : Type} [DecidableEq V] (G : Digraph V) (f g : L → V) : Prop :=
  ∃ u v, G.Adj u v ∧ (∃ x, f x = u) ∧ (∀ x, f x ≠ v) ∧ g = arcMap u v ∘ f

/-- The precise uniform directed labeled-pebble input, expressed without a new axiom. -/
def PebbleBound (C : ℕ) : Prop :=
  ∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq V] (G : Digraph V),
    (∀ v, ¬ G.Adj v v) → (∀ u v, ReflTransGen G.Adj u v) →
    ∀ f g : L → V, Injective f → ReflTransGen (HoleStep G) f g →
      ∃ k, Walk (HoleStep G) f g k ∧ k ≤ C * Fintype.card V ^ 5

private theorem hole_injOn {V : Type} [DecidableEq V] {u v : V} {S : Set V}
    (hv : v ∉ S) : Set.InjOn (arcMap u v) S := by
  intro a ha b hb h
  by_cases hau : a = u <;> by_cases hbu : b = u <;>
    simp_all [arcMap, Ne.symm]

/-- The set of all vertices able to reach a given vertex. Its equality classes are SCCs. -/
private noncomputable def ancestors {V : Type} [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => ReflTransGen G.Adj u v)

private theorem mem_ancestors {V : Type} [Fintype V] (G : Digraph V) {u v : V} :
    u ∈ ancestors G v ↔ ReflTransGen G.Adj u v := by
  classical
  simp [ancestors]

private theorem ancestors_mono {V : Type} [Fintype V] {G : Digraph V} {u v : V}
    (h : ReflTransGen G.Adj u v) : ancestors G u ⊆ ancestors G v := by
  intro x hx
  exact (mem_ancestors G).2 ((mem_ancestors G).1 hx |>.trans h)

private theorem ancestors_eq_iff {V : Type} [Fintype V] {G : Digraph V} {u v : V} :
    ancestors G u = ancestors G v ↔ ReflTransGen G.Adj u v ∧ ReflTransGen G.Adj v u := by
  constructor
  · intro h
    constructor
    · exact (mem_ancestors G).1 (h ▸ (mem_ancestors G).2 (.refl : ReflTransGen G.Adj u u))
    · exact (mem_ancestors G).1 (h.symm ▸ (mem_ancestors G).2 (.refl : ReflTransGen G.Adj v v))
  · rintro ⟨h, h'⟩
    exact Finset.Subset.antisymm (ancestors_mono h) (ancestors_mono h')

private theorem path_inside {V : Type} [Fintype V] {G : Digraph V} {u v : V}
    (p : ReflTransGen G.Adj u v) (k : Finset V)
    (hu : ancestors G u = k) (hv : ancestors G v = k) :
    ReflTransGen (fun (a b : {x : V // ancestors G x = k}) => G.Adj a.1 b.1)
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | refl => exact .refl
  | @tail b c p h ih =>
    have hb : ancestors G b = k := by
      apply Finset.Subset.antisymm
      · rw [← hv]; exact ancestors_mono (.single h)
      · rw [← hu]; exact ancestors_mono p
    exact (ih hb).tail h

private theorem component_connected {V : Type} [Fintype V] (G : Digraph V) (k : Finset V) :
    ∀ a b : {x : V // ancestors G x = k},
      ReflTransGen (fun a b : {x : V // ancestors G x = k} => G.Adj a.1 b.1) a b := by
  intro a b
  exact path_inside (ancestors_eq_iff.1 (a.2.trans b.2.symm)).1 k a.2 b.2

/-- Internal hole steps preserve every label's SCC. -/
private def InternalStep {V L : Type} [Fintype V] [DecidableEq V] (G : Digraph V) (f g : L → V) : Prop :=
  ∃ u v, G.Adj u v ∧ ancestors G u = ancestors G v ∧ (∃ x, f x = u) ∧
    (∀ x, f x ≠ v) ∧ g = arcMap u v ∘ f

private theorem internal_same {V L : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    {f g : L → V} (h : InternalStep G f g) (x : L) : ancestors G (g x) = ancestors G (f x) := by
  obtain ⟨u, v, _, hc, _, _, rfl⟩ := h
  simp only [comp_apply, arcMap]
  split <;> simp_all

private theorem internal_walk_same {V L : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    {f g : L → V} (h : ReflTransGen (InternalStep G) f g) (x : L) :
    ancestors G (g x) = ancestors G (f x) := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (internal_same hs x).trans ih


section Components
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
variable (G : Digraph V) (c : L → Finset V)

private abbrev LocalVertex (k : Finset V) := {v : V // ancestors G v = k}
private abbrev LocalLabel (k : Finset V) := {x : L // c x = k}

private def restrict (k : Finset V) (p : L → V) (hp : ∀ x, ancestors G (p x) = c x) :
    LocalLabel c k → LocalVertex G k := fun x => ⟨p x, (hp x).trans x.2⟩

private def localGraph (k : Finset V) : Digraph (LocalVertex G k) :=
  ⟨fun u v => G.Adj u.1 v.1⟩

omit [Fintype L] in
private theorem restrict_step (k : Finset V) {p q : L → V}
    (hp : ∀ x, ancestors G (p x) = c x) (hq : ∀ x, ancestors G (q x) = c x)
    (h : InternalStep G p q) :
    ReflTransGen (HoleStep (localGraph G k)) (restrict G c k p hp) (restrict G c k q hq) := by
  classical
  obtain ⟨u, v, he, hc, ⟨x, hx⟩, hv, rfl⟩ := h
  by_cases hu : ancestors G u = k
  · let u' : LocalVertex G k := ⟨u, hu⟩
    let v' : LocalVertex G k := ⟨v, hc.symm.trans hu⟩
    apply ReflTransGen.single
    refine ⟨u', v', he, ?_, ?_, ?_⟩
    · refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
      rw [← hp x, hx, hu]
    · intro y hy
      exact hv y (congrArg Subtype.val hy)
    · funext y
      apply Subtype.ext
      simp only [restrict, comp_apply, arcMap]
      by_cases hy : p y = u
      · have h' : (⟨p y, (hp y).trans y.2⟩ : LocalVertex G k) = u' := Subtype.ext hy
        simp [hy, u', v']
      · have h' : (⟨p y, (hp y).trans y.2⟩ : LocalVertex G k) ≠ u' := fun hh => hy (congrArg Subtype.val hh)
        simp [hy, h']
  · suffices hh : restrict G c k (arcMap u v ∘ p) hq = restrict G c k p hp by
      rw [hh]
    funext y
    apply Subtype.ext
    have hy : p y ≠ u := by
      intro e
      exact hu (e ▸ (hp y).trans y.2)
    simp [restrict, arcMap, hy]

omit [Fintype L] in
private theorem restrict_reach (k : Finset V) {p q : L → V}
    (hp : ∀ x, ancestors G (p x) = c x) (hq : ∀ x, ancestors G (q x) = c x)
    (h : ReflTransGen (InternalStep G) p q) :
    ReflTransGen (HoleStep (localGraph G k)) (restrict G c k p hp) (restrict G c k q hq) := by
  induction h with
  | refl => exact .refl
  | @tail b d h hs ih =>
    have hb : ∀ x, ancestors G (b x) = c x := fun x => (internal_walk_same h x).trans (hp x)
    have hh := ih hb
    exact hh.trans (restrict_step G c k hb hq hs)

private noncomputable def patch (k : Finset V) (p : L → V)
    (r : LocalLabel c k → LocalVertex G k) : L → V := by
  classical
  exact fun x => if hx : c x = k then (r ⟨x, hx⟩).1 else p x

omit [Fintype L] in
private theorem patch_restrict (k : Finset V) (p : L → V) (hp : ∀ x, ancestors G (p x) = c x) :
    patch G c k p (restrict G c k p hp) = p := by
  classical
  funext x
  by_cases hx : c x = k <;> simp [patch, restrict, hx]

omit [Fintype L] in
private theorem patch_step (k : Finset V) (p : L → V) (hp : ∀ x, ancestors G (p x) = c x)
    {r s : LocalLabel c k → LocalVertex G k} (h : HoleStep (localGraph G k) r s) :
    InternalStep G (patch G c k p r) (patch G c k p s) := by
  classical
  obtain ⟨u, v, he, ⟨x, hx⟩, hv, rfl⟩ := h
  refine ⟨u.1, v.1, he, u.2.trans v.2.symm, ⟨x.1, ?_⟩, ?_, ?_⟩
  · simp [patch, x.2, hx]
  · intro y hy
    by_cases hcy : c y = k
    · apply hv ⟨y, hcy⟩
      apply Subtype.ext
      simpa [patch, hcy] using hy
    · have hey : p y = v.1 := by simpa [patch, hcy] using hy
      exact hcy ((hp y).symm.trans (hey ▸ v.2))
  · funext y
    by_cases hcy : c y = k
    · simp only [patch, hcy, dite_eq_left, comp_apply, arcMap]
      by_cases h : (r ⟨y, hcy⟩).1 = u.1
      · have h' : r ⟨y, hcy⟩ = u := Subtype.ext h
        simp [h']
      · have h' : r ⟨y, hcy⟩ ≠ u := fun e => h (congrArg Subtype.val e)
        simp [h, h']
    · have hy : p y ≠ u.1 := by
        intro e
        exact hcy ((hp y).symm.trans (e ▸ u.2))
      simp [patch, hcy, comp_apply, arcMap, hy]

omit [Fintype L] in
private theorem patch_walk (k : Finset V) (p : L → V) (hp : ∀ x, ancestors G (p x) = c x)
    {r s : LocalLabel c k → LocalVertex G k} {m : ℕ}
    (h : Walk (HoleStep (localGraph G k)) r s m) :
    Walk (InternalStep G) (patch G c k p r) (patch G c k p s) m :=
  h.map (patch G c k p) (fun _ _ => patch_step G c k p hp)

private noncomputable def blend (f g : L → V) (S : Finset (Finset V)) : L → V := by
  classical
  exact fun x => if c x ∈ S then g x else f x

omit [Fintype L] in
private theorem blend_same (f g : L → V) (S : Finset (Finset V))
    (hf : ∀ x, ancestors G (f x) = c x) (hg : ∀ x, ancestors G (g x) = c x) :
    ∀ x, ancestors G (blend c f g S x) = c x := by
  classical
  intro x
  by_cases hx : c x ∈ S <;> simp [blend, hx, hf, hg]

omit [Fintype L] in
private theorem patch_blend (f g : L → V) (S : Finset (Finset V)) (k : Finset V)
    (hg : ∀ x, ancestors G (g x) = c x) :
    patch G c k (blend c f g S) (restrict G c k g hg) = blend c f g (insert k S) := by
  classical
  funext x
  by_cases hx : c x = k <;> simp [patch, restrict, blend, hx]

omit [Fintype L] in
private theorem restrict_blend (f g : L → V) (S : Finset (Finset V)) (k : Finset V)
    (hf : ∀ x, ancestors G (f x) = c x) (hg : ∀ x, ancestors G (g x) = c x) (hk : k ∉ S) :
    restrict G c k (blend c f g S) (blend_same G c f g S hf hg) = restrict G c k f hf := by
  classical
  funext x
  apply Subtype.ext
  simp [restrict, blend, x.2, hk]

private noncomputable def sites (k : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ancestors G v = k)

private theorem sites_card (k : Finset V) : (sites G k).card = Fintype.card (LocalVertex G k) := by
  classical
  rw [Fintype.card_subtype]
  rfl

private theorem sites_disjoint {k j : Finset V} (h : k ≠ j) : Disjoint (sites G k) (sites G j) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp [sites] at hv hv'
  exact h (hv.symm.trans hv')

private theorem sites_sum_card (S : Finset (Finset V)) :
    ∑ k ∈ S, (sites G k).card ≤ Fintype.card V := by
  classical
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro a _ b _ hab
    exact sites_disjoint G hab

private theorem compress_blend (C : ℕ) (hC : PebbleBound C) (hG : ∀ v, ¬ G.Adj v v)
    (f g : L → V) (hf : ∀ x, ancestors G (f x) = c x) (hg : ∀ x, ancestors G (g x) = c x)
    (hinj : Injective f) (h : ReflTransGen (InternalStep G) f g) (S : Finset (Finset V)) :
    ∃ m, Walk (InternalStep G) f (blend c f g S) m ∧
      m ≤ C * Fintype.card V ^ 4 * ∑ k ∈ S, (sites G k).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : blend c f g ∅ = f := by funext x; simp [blend]
    rw [he]
    exact ⟨0, .nil _, by simp⟩
  | @insert k S hk ih =>
    obtain ⟨m, hm, hb⟩ := ih
    have hloc := restrict_reach G c k hf hg h
    have hi : Injective (restrict G c k f hf) := by
      intro a b hab
      exact Subtype.ext (hinj (congrArg Subtype.val hab))
    obtain ⟨l, hl, hlb⟩ := hC (LocalVertex G k) (LocalLabel c k) (localGraph G k)
      (fun v => hG v.1) (component_connected G k) _ _ hi hloc
    have hpatch := patch_walk G c k (blend c f g S) (blend_same G c f g S hf hg) hl
    have hstart : patch G c k (blend c f g S) (restrict G c k f hf) = blend c f g S := by
      rw [← restrict_blend G c f g S k hf hg hk, patch_restrict]
    rw [hstart, patch_blend G c f g S k hg] at hpatch
    refine ⟨m+l, hm.append hpatch, ?_⟩
    have hcard : Fintype.card (LocalVertex G k) ≤ Fintype.card V := Fintype.card_subtype_le _
    have hpow : Fintype.card (LocalVertex G k) ^ 4 ≤ Fintype.card V ^ 4 := Nat.pow_le_pow_left hcard _
    have hlocbound : l ≤ C * Fintype.card V ^ 4 * (sites G k).card := by
      rw [sites_card]
      apply hlb.trans
      rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    rw [Finset.sum_insert hk, Nat.mul_add]
    omega

private theorem compress_injective_segment (C : ℕ) (hC : PebbleBound C) (hG : ∀ v, ¬ G.Adj v v)
    {f g : L → V} (hinj : Injective f) (h : ReflTransGen (InternalStep G) f g) :
    ∃ m, Walk (InternalStep G) f g m ∧ m ≤ C * Fintype.card V ^ 5 := by
  classical
  let c : L → Finset V := fun x => ancestors G (f x)
  let S : Finset (Finset V) := Finset.univ.image (ancestors G)
  obtain ⟨m, hm, hb⟩ := compress_blend G c C hC hG f g (fun _ => rfl)
    (fun x => internal_walk_same h x) hinj h S
  have he : blend c f g S = g := by
    funext x
    simp [blend, c, S]
  rw [he] at hm
  refine ⟨m, hm, hb.trans ?_⟩
  calc
    C * Fintype.card V ^ 4 * (∑ k ∈ S, (sites G k).card) ≤ C * Fintype.card V ^ 4 * Fintype.card V :=
      Nat.mul_le_mul_left _ (sites_sum_card G S)
    _ = C * Fintype.card V ^ 5 := by simp only [show (5 : ℕ) = 4 + 1 by decide, pow_succ, Nat.mul_assoc]

end Components


section Transformation
variable {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)

private def label (f : V → V) (x : V) : Set.range f := ⟨f x, x, rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem label_surjective (f : V → V) : Surjective (label f) := by
  rintro ⟨v, x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

private theorem factor_reach {f g : V → V} (h : ReflTransGen (InternalStep G) f g) :
    ∃ p : Set.range f → V, g = p ∘ label f ∧
      ReflTransGen (InternalStep G) Subtype.val p := by
  induction h with
  | refl => exact ⟨Subtype.val, rfl, .refl⟩
  | @tail q r h hs ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    obtain ⟨u, v, he, hc, ⟨x, hx⟩, hv, rfl⟩ := hs
    refine ⟨arcMap u v ∘ p, rfl, hp.tail ?_⟩
    refine ⟨u, v, he, hc, ⟨label f x, hx⟩, ?_, rfl⟩
    intro y
    obtain ⟨x, rfl⟩ := label_surjective f y
    exact hv x

private theorem compress_segment (C : ℕ) (hC : PebbleBound C) (hG : ∀ v, ¬ G.Adj v v)
    {f g : V → V} (h : ReflTransGen (InternalStep G) f g) :
    ∃ m, Walk (ArcStep G) f g m ∧ m ≤ C * Fintype.card V ^ 5 := by
  classical
  let : Fintype (Set.range f) := Fintype.ofFinite _
  obtain ⟨p, rfl, hp⟩ := factor_reach G h
  obtain ⟨m, hm, hb⟩ := compress_injective_segment G C hC hG Subtype.val_injective hp
  refine ⟨m, ?_, hb⟩
  exact hm.map (fun q => q ∘ label f) (by
    intro a b hs
    obtain ⟨u, v, he, _, _, _, rfl⟩ := hs
    exact ⟨u, v, he, rfl⟩)

private noncomputable def rank (f : V → V) : ℕ := (Finset.univ.image f).card

private noncomputable def height (f : V → V) : ℕ :=
  ∑ x : V, (ancestors G (f x)).card

private noncomputable def potential (f : V → V) : ℕ :=
  Fintype.card V - rank f + height G f

private theorem rank_le (f : V → V) : rank f ≤ Fintype.card V := Finset.card_le_univ _

private theorem rank_step {f g : V → V} (h : ArcStep G f g) : rank g ≤ rank f := by
  obtain ⟨u, v, _, rfl⟩ := h
  unfold rank
  rw [← Finset.image_image]
  exact Finset.card_image_le

private theorem rank_strict {f : V → V} {u v : V} (hu : ∃ x, f x = u) (hv : ∃ x, f x = v)
    (hne : u ≠ v) : rank (arcMap u v ∘ f) < rank f := by
  classical
  have hum : u ∈ Finset.univ.image f := by simpa using hu
  have hvm : v ∈ Finset.univ.image f := by simpa using hv
  have hsub : Finset.univ.image (arcMap u v ∘ f) ⊆ (Finset.univ.image f).erase u := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    by_cases hx : f x = u
    · simpa [comp_apply, arcMap, hx, hne.symm] using hvm
    · simp [comp_apply, arcMap, hx]
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hum)

private theorem height_pointwise {f : V → V} {u v : V} (he : G.Adj u v) (x : V) :
    (ancestors G (f x)).card ≤ (ancestors G (arcMap u v (f x))).card := by
  by_cases hx : f x = u
  · simpa [arcMap, hx] using Finset.card_le_card (ancestors_mono (ReflTransGen.single he))
  · simp [arcMap, hx]

private theorem height_mono {f g : V → V} (h : ArcStep G f g) : height G f ≤ height G g := by
  obtain ⟨u, v, he, rfl⟩ := h
  exact Finset.sum_le_sum (fun x _ => height_pointwise G he x)

private theorem height_strict {f : V → V} {u v : V} (he : G.Adj u v)
    (hu : ∃ x, f x = u) (hc : ancestors G u ≠ ancestors G v) :
    height G f < height G (arcMap u v ∘ f) := by
  classical
  obtain ⟨x, hx⟩ := hu
  have hs : ancestors G u ⊂ ancestors G v := Finset.ssubset_iff_subset_ne.mpr
    ⟨ancestors_mono (.single he), hc⟩
  apply Finset.sum_lt_sum (fun y _ => height_pointwise G he y)
  refine ⟨x, Finset.mem_univ _, ?_⟩
  simpa [comp_apply, arcMap, hx] using Finset.card_lt_card hs

private theorem step_classify (hG : ∀ v, ¬ G.Adj v v) {f g : V → V} (h : ArcStep G f g) :
    f = g ∨ InternalStep G f g ∨ potential G f < potential G g := by
  classical
  obtain ⟨u, v, he, rfl⟩ := h
  have hstep : ArcStep G f (arcMap u v ∘ f) := ⟨u, v, he, rfl⟩
  have hne : u ≠ v := fun e => hG v (e ▸ he)
  by_cases hu : ∃ x, f x = u
  · by_cases hc : ancestors G u = ancestors G v
    · by_cases hv : ∃ x, f x = v
      · right; right
        have hr := rank_strict hu hv hne
        have hm := height_mono G hstep
        have hb := rank_le f
        unfold potential
        omega
      · exact Or.inr (Or.inl ⟨u, v, he, hc, hu, by simpa using hv, rfl⟩)
    · right; right
      have hr := rank_step G hstep
      have hm := height_strict G he hu hc
      unfold potential
      omega
  · left
    funext x
    have hx : f x ≠ u := fun h => hu ⟨x, h⟩
    simp [comp_apply, arcMap, hx]

private theorem internal_potential {f g : V → V} (h : InternalStep G f g) : potential G f = potential G g := by
  classical
  obtain ⟨u, v, he, hc, hu, hv, rfl⟩ := h
  have hr : rank (arcMap u v ∘ f) = rank f := by
    unfold rank
    rw [← Finset.image_image, Finset.card_image_iff]
    apply hole_injOn
    simpa using hv
  have hh : height G (arcMap u v ∘ f) = height G f := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x = u <;> simp [comp_apply, arcMap, hx, hc]
  simp [potential, hr, hh]

private theorem potential_mono {f g : V → V} (h : ArcStep G f g) : potential G f ≤ potential G g := by
  have hr := rank_step G h
  have hh := height_mono G h
  unfold potential
  omega

omit [DecidableEq V] in
private theorem height_upper (f : V → V) : height G f ≤ Fintype.card V * Fintype.card V := by
  unfold height
  calc
    _ ≤ ∑ _x : V, Fintype.card V := Finset.sum_le_sum (fun _ _ => Finset.card_le_univ _)
    _ = _ := by simp

omit [DecidableEq V] in
private theorem height_lower (f : V → V) : Fintype.card V ≤ height G f := by
  unfold height
  calc
    Fintype.card V = ∑ _x : V, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun x _ => Finset.card_pos.mpr ⟨f x, (mem_ancestors G).2 .refl⟩)

private theorem potential_upper [Nonempty V] (f : V → V) :
    potential G f + 1 ≤ Fintype.card V ^ 2 + Fintype.card V := by
  classical
  have hh := height_upper G f
  have hr := rank_le f
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  have hp : 0 < rank f := by
    apply Finset.card_pos.mpr
    exact ⟨f x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  unfold potential
  rw [pow_two]
  omega

private theorem initial_rank : rank (id : V → V) = Fintype.card V := by simp [rank]

-- Decompose a walk into a compressed prefix and a final uncompressed internal segment.
private theorem walk_potential_mono {f g : V → V} {l : ℕ} (w : Walk (ArcStep G) f g l) :
    potential G f ≤ potential G g := by
  induction w with
  | nil => exact le_rfl
  | snoc _ h ih => exact ih.trans (potential_mono G h)

private theorem compress_prefix (C : ℕ) (hC : PebbleBound C) (hG : ∀ v, ¬ G.Adj v v)
    {f g : V → V} {l : ℕ} (w : Walk (ArcStep G) f g l) :
    ∃ p m, Walk (ArcStep G) f p m ∧ ReflTransGen (InternalStep G) p g ∧
      m ≤ (potential G g - potential G f) * (C * Fintype.card V ^ 5 + 1) := by
  induction w with
  | nil => exact ⟨_, 0, .nil _, .refl, by simp⟩
  | @snoc b d k w h ih =>
    obtain ⟨p, m, hm, hp, hb⟩ := ih
    obtain he | hi | he := step_classify G hG h
    · rw [← he]
      exact ⟨p, m, hm, hp, hb⟩
    · exact ⟨p, m, hm, hp.tail hi, by rwa [← internal_potential G hi]⟩
    · obtain ⟨s, hs, hsb⟩ := compress_segment G C hC hG hp
      have hf : potential G f ≤ potential G b := walk_potential_mono G w
      refine ⟨d, m+s+1, (hm.append hs).snoc h, .refl, ?_⟩
      have hd : potential G b - potential G f + 1 ≤ potential G d - potential G f := by omega
      have hmul := Nat.mul_le_mul_right (C * Fintype.card V ^ 5 + 1) hd
      rw [Nat.add_mul, one_mul] at hmul
      omega

private theorem compress_walk [Nonempty V] (C : ℕ) (hC : PebbleBound C) (hG : ∀ v, ¬ G.Adj v v)
    {g : V → V} {l : ℕ} (w : Walk (ArcStep G) id g l) :
    ∃ m, Walk (ArcStep G) id g m ∧
      m ≤ Fintype.card V ^ 2 * (C * Fintype.card V ^ 5 + 1) := by
  obtain ⟨p, k, hk, hp, hkb⟩ := compress_prefix G C hC hG w
  obtain ⟨s, hs, hsb⟩ := compress_segment G C hC hG hp
  refine ⟨k+s, hk.append hs, ?_⟩
  have hi : Fintype.card V ≤ potential G id := by
    have hh := height_lower G (id : V → V)
    unfold potential
    rw [initial_rank]
    omega
  have hle := potential_upper G g
  have hm := walk_potential_mono G w
  have hdiff : potential G g - potential G id + 1 ≤ Fintype.card V ^ 2 := by omega
  have hmul := Nat.mul_le_mul_right (C * Fintype.card V ^ 5 + 1) hdiff
  rw [Nat.add_mul, one_mul] at hmul
  omega

end Transformation


/-- A legal arc of a simple directed graph, with distinct endpoints. -/
structure Arc {V : Type} (G : Digraph V) where
  src : V
  dst : V
  adj : G.Adj src dst
  ne : src ≠ dst

/-- Evaluate the word from left to right, starting at a given transformation. -/
def evalFrom {V : Type} [DecidableEq V] (G : Digraph V) (f : V → V) (w : List (Arc G)) : V → V :=
  w.foldl (fun p a => arcMap a.src a.dst ∘ p) f

/-- Membership in the arc-generated semigroup requires a positive-length word. -/
def Generated {V : Type} [DecidableEq V] (G : Digraph V) (f : V → V) : Prop :=
  ∃ w : List (Arc G), w ≠ [] ∧ evalFrom G id w = f

private theorem word_walk {V : Type} [DecidableEq V] (G : Digraph V) (f : V → V) (w : List (Arc G)) :
    Walk (ArcStep G) f (evalFrom G f w) w.length := by
  induction w using List.reverseRecOn with
  | nil => exact .nil _
  | append_singleton w a ih =>
    simp only [evalFrom, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] at *
    exact ih.snoc ⟨a.src, a.dst, a.adj, rfl⟩

private theorem walk_word {V : Type} [DecidableEq V] (G : Digraph V) (hG : ∀ v, ¬ G.Adj v v)
    {f g : V → V} {k : ℕ} (h : Walk (ArcStep G) f g k) :
    ∃ w : List (Arc G), evalFrom G f w = g ∧ w.length = k := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @snoc b d n h hs ih =>
    obtain ⟨w, hw, hn⟩ := ih
    obtain ⟨u, v, he, rfl⟩ := hs
    have hne : u ≠ v := fun e => hG v (e ▸ he)
    refine ⟨w ++ [⟨u,v,he,hne⟩], ?_, by rw [List.length_append, hn]; rfl⟩
    unfold evalFrom at hw ⊢
    rw [List.foldl_append, hw]
    rfl

private theorem walk_rank_mono {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    {f g : V → V} {k : ℕ} (h : Walk (ArcStep G) f g k) : rank g ≤ rank f := by
  induction h with
  | nil => exact le_rfl
  | snoc _ hs ih => exact (rank_step G hs).trans ih

private theorem positive_word_rank {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    (w : List (Arc G)) (hw : w ≠ []) : rank (evalFrom G id w) < Fintype.card V := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
    have hs := rank_strict (f := (id : V → V)) ⟨a.src, rfl⟩ ⟨a.dst, rfl⟩ a.ne
    rw [initial_rank] at hs
    exact (walk_rank_mono G (word_walk G (arcMap a.src a.dst ∘ id) w)).trans_lt hs

/-- Every generated transformation of every finite simple digraph admits an equal positive
word of length at most `(C+1)n^7`, conditional on the uniform directed labeled-pebble input. -/
theorem polynomial_word_bound (C : ℕ) (hC : PebbleBound C) {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : ∀ v, ¬ G.Adj v v) (hn : 2 ≤ Fintype.card V)
    (f : V → V) (hf : Generated G f) : ∃ w' : List (Arc G), w' ≠ [] ∧
      evalFrom G id w' = f ∧ w'.length ≤ (C+1) * Fintype.card V ^ 7 := by
  have hpos : 0 < Fintype.card V := by omega
  let : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨w, hw, rfl⟩ := hf
  obtain ⟨m, hm, hb⟩ := compress_walk G C hC hG (word_walk G id w)
  obtain ⟨w', hw', hk⟩ := walk_word G hG hm
  have hne : w' ≠ [] := by
    intro he
    subst w'
    have hr := positive_word_rank G w hw
    rw [← hw', show evalFrom G id [] = id by rfl, initial_rank] at hr
    exact (Nat.lt_irrefl _) hr
  refine ⟨w', hne, hw', ?_⟩
  rw [hk]
  apply hb.trans
  let n := Fintype.card V
  change n^2 * (C*n^5+1) ≤ (C+1)*n^7
  have h2 : n^2 ≤ n^7 := Nat.pow_le_pow_right hpos (by decide)
  calc
    n^2 * (C*n^5+1) = C*n^7 + n^2 := by ring
    _ ≤ C*n^7 + n^7 := Nat.add_le_add_left h2 _
    _ = (C+1)*n^7 := by ring

/-- The original quantified polynomial-length question on all n-vertex simple digraphs. -/
def PolynomialWordLength : Prop :=
  ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (G : Digraph (Fin n)), (∀ v, ¬ G.Adj v v) →
      ∀ f : Fin n → Fin n, Generated G f →
        ∃ w : List (Arc G), w ≠ [] ∧ evalFrom G id w = f ∧ w.length ≤ C * n ^ c

/-- The polynomial word-length question follows from the published form of the pebble bound. -/
theorem result (h : ∃ C : ℕ, PebbleBound C) : PolynomialWordLength := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C+1, 7, by omega, by decide, ?_⟩
  intro n hn G hG f hf
  simpa only [Fintype.card_fin] using polynomial_word_bound C hC G hG (by simpa using hn) f hf

#print axioms polynomial_word_bound
#print axioms result

end D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound
