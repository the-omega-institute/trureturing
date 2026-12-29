/- GID: D5/S3/Observer/Separation/XorSampleTeaching
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/XorSampleTeaching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact teaching criterion and sample budget for two-block XOR targets. -/

import D5.S3.Observer.Separation.FixedBlockTeaching
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Exact teaching of a two-block XOR target in the full realized Boolean class. -/

namespace D5.S3.Observer.Separation.XorSampleTeaching

open FixedBlockBoolean (Realized evaluate)
open FixedBlockTeaching (Teaches)

universe u
variable {X Y : Type u}

/-- The two dependent blocks of the product, indexed by a Boolean. -/
def Blocks (X Y : Type u) : Bool → Type u
  | false => X
  | true => Y

/-- Identify a pair with its dependent product of block values. -/
def wordEquiv (X Y : Type u) : (X × Y) ≃ ((i : Bool) → Blocks X Y i) where
  toFun p
    | false => p.1
    | true => p.2
  invFun w := (w false, w true)
  left_inv _ := rfl
  right_inv w := by funext i; cases i <;> rfl

private def pack (f : X → Bool) (g : Y → Bool) (H : Bool → Bool → Bool) :
    Realized (Blocks X Y) Bool :=
  ⟨fun w => H (f (w false)) (g (w true)),
    ⟨(fun i => match i with | false => f | true => g),
      (fun bits => H (bits false) (bits true)), rfl⟩⟩

/-- The XOR target associated with two Boolean labelings. -/
def target (a : X → Bool) (b : Y → Bool) : Realized (Blocks X Y) Bool :=
  pack a b Bool.xor

/-- The graph on all vertices of the two sides, with one edge for each sample. -/
def sampleGraph (S : Finset (X × Y)) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y => (x, y) ∈ S
    | .inr y, .inl x => (x, y) ∈ S
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by intro v w h; cases v <;> cases w <;> exact h⟩
  loopless := ⟨by intro v; cases v <;> exact id⟩

/-- An edge of the other color whose two endpoints each touch an edge of color `c`. -/
def Witness (a : X → Bool) (b : Y → Bool) (S : Finset (X × Y)) (c : Bool) :
    Prop :=
  ∃ x y x' y', (x, y) ∈ S ∧ (a x ^^ b y) ≠ c ∧
    (x, y') ∈ S ∧ (a x ^^ b y') = c ∧ (x', y) ∈ S ∧ (a x' ^^ b y) = c

private def Forces (a : X → Bool) (b : Y → Bool) (S : Finset (X × Y)) : Prop :=
  ∀ (f : X → Bool) (g : Y → Bool) (H : Bool → Bool → Bool),
    (∀ p ∈ S, H (f p.1) (g p.2) = (a p.1 ^^ b p.2)) →
    ∀ p : X × Y, H (f p.1) (g p.2) = (a p.1 ^^ b p.2)

private theorem teaches_iff_forces (a : X → Bool) (b : Y → Bool)
    (S : Finset (X × Y)) :
    Teaches (fun _ => True) (target a b) (S.map (wordEquiv X Y).toEmbedding) ↔
      Forces a b S := by
  constructor
  · intro h f g H hfit
    have eq : pack f g H = target a b := by
      apply h _ trivial
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
      exact hfit p hp
    intro p
    exact congrArg (fun F : Realized (Blocks X Y) Bool => F.val (wordEquiv X Y p)) eq
  · intro h G _ hfit
    obtain ⟨f, H, hG⟩ := G.property
    let out (v w : Bool) := H (fun i => match i with | false => v | true => w)
    have evalAt (p : X × Y) : G.val (wordEquiv X Y p) =
        out (f false p.1) (f true p.2) := by
      rw [← hG]
      unfold evaluate out
      congr 1
      funext i
      cases i <;> rfl
    have fit (p : X × Y) (hp : p ∈ S) :
        out (f false p.1) (f true p.2) = (a p.1 ^^ b p.2) := by
      rw [← evalAt p]
      exact hfit (wordEquiv X Y p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    apply Subtype.ext
    funext w
    obtain ⟨p, rfl⟩ := (wordEquiv X Y).surjective w
    change G.val (wordEquiv X Y p) = (a p.1 ^^ b p.2)
    rw [evalAt]
    exact h (f false) (f true) out fit p

private theorem compare_xor (a b x y : Bool) : (a ^^ b) = (x ^^ y) ↔
    (a ^^ x) = (b ^^ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

private theorem flip_xor (a b p q : Bool) : ((a ^^ p) ^^ (b ^^ q)) = (a ^^ b) ↔
    p = q := by
  cases a <;> cases b <;> cases p <;> cases q <;> decide

private theorem equal_along_walk {V : Type u} {G : SimpleGraph V} (c : V → Bool)
    (h : ∀ {v w}, G.Adj v w → c v = c w) {v w : V} (p : G.Walk v w) :
    c v = c w := by
  induction p with
  | nil => rfl
  | cons edge _ ih => exact (h edge).trans ih

private theorem parity_unique (a : X → Bool) (b : Y → Bool)
    (S : Finset (X × Y)) (hc : (sampleGraph S).Connected) (f : X → Bool)
    (g : Y → Bool) (hfit : ∀ p ∈ S, (f p.1 ^^ g p.2) = (a p.1 ^^ b p.2)) :
    ∀ p : X × Y, (f p.1 ^^ g p.2) = (a p.1 ^^ b p.2) := by
  let c : X ⊕ Y → Bool := Sum.elim (fun x => f x ^^ a x) (fun y => g y ^^ b y)
  have edge {v w : X ⊕ Y} (h : (sampleGraph S).Adj v w) : c v = c w := by
    cases v with
    | inl x =>
        cases w with
        | inl _ => exact False.elim h
        | inr y => exact (compare_xor _ _ _ _).mp (hfit (x, y) h)
    | inr y =>
        cases w with
        | inl x => exact ((compare_xor _ _ _ _).mp (hfit (x, y) h)).symm
        | inr _ => exact False.elim h
  intro p
  obtain ⟨w⟩ := hc.preconnected (.inl p.1) (.inr p.2)
  exact (compare_xor _ _ _ _).mpr (equal_along_walk c edge w)

private theorem connected_of_forces (a : X → Bool) (b : Y → Bool)
    (S : Finset (X × Y)) (x₀ : X) (y₀ : Y) (h : Forces a b S) :
    (sampleGraph S).Connected := by
  classical
  refine { nonempty := ⟨Sum.inl x₀⟩, preconnected := ?_ }
  intro v w
  by_contra hn
  let c (z : X ⊕ Y) : Bool := decide ((sampleGraph S).Reachable v z)
  have edge (x : X) (y : Y) (hx : (x, y) ∈ S) : c (.inl x) = c (.inr y) := by
    have step : (sampleGraph S).Reachable (.inl x) (.inr y) :=
      SimpleGraph.Adj.reachable (show (sampleGraph S).Adj (.inl x) (.inr y) from hx)
    by_cases hx' : (sampleGraph S).Reachable v (.inl x)
    · have hy := hx'.trans step
      simp [c, hx', hy]
    · have hy : ¬ (sampleGraph S).Reachable v (.inr y) :=
        fun hy => hx' (hy.trans step.symm)
      simp [c, hx', hy]
  have across (x : X) (y : Y) : c (.inl x) = c (.inr y) := by
    apply (flip_xor (a x) (b y) _ _).mp
    exact h (fun x => a x ^^ c (.inl x)) (fun y => b y ^^ c (.inr y)) Bool.xor
      (fun p hp => (flip_xor _ _ _ _).mpr (edge p.1 p.2 hp)) (x, y)
  have constant (z : X ⊕ Y) : c z = c (.inl x₀) := by
    cases z with
    | inl x => exact (across x y₀).trans (across x₀ y₀).symm
    | inr y => exact (across x₀ y).symm
  have same := (constant w).trans (constant v).symm
  have hv : c v = true := by simp [c]
  have hw : c w = false := by simp [c, hn]
  rw [hv, hw] at same
  contradiction

private def Rectangular {A B : Type*} (F : A → B → Bool) (c : Bool) : Prop :=
  ∀ x x' y y', F x y' = c → F x' y = c → F x y = c

private def gate (p q r s : Bool) : Bool → Bool → Bool
  | false, false => p
  | false, true => q
  | true, false => r
  | true, true => s

private theorem gate_split (H : Bool → Bool → Bool) :
    (∀ x y, H x y = (x ^^ y)) ∨ (∀ x y, H x y = (x ^^ !y)) ∨
      ∃ c, Rectangular H c := by
  have cover (p q r s : Bool) :
      (∀ x y, gate p q r s x y = (x ^^ y)) ∨
      (∀ x y, gate p q r s x y = (x ^^ !y)) ∨ ∃ c, Rectangular (gate p q r s) c := by
    cases p <;> cases q <;> cases r <;> cases s <;> unfold Rectangular <;> decide
  have eq : H = gate (H false false) (H false true) (H true false) (H true true) := by
    funext x y
    cases x <;> cases y <;> rfl
  rw [eq]
  exact cover _ _ _ _

private theorem rect_comp {A B C D : Type*} {H : A → B → Bool} {c : Bool}
    (hr : Rectangular H c) (f : C → A) (g : D → B) :
    Rectangular (fun x y => H (f x) (g y)) c :=
  fun x x' y y' => hr (f x) (f x') (g y) (g y')

private theorem xor_not_rectangular (a : X → Bool) (b : Y → Bool)
    (ha : Function.Surjective a) (hb : Function.Surjective b) (c : Bool) :
    ¬ Rectangular (fun x y => a x ^^ b y) c := by
  obtain ⟨x, hx⟩ := ha false
  obtain ⟨x', hx'⟩ := ha true
  obtain ⟨y, hy⟩ := hb (!c)
  obtain ⟨y', hy'⟩ := hb c
  intro rect
  have eq := rect x x' y y' (by simp [hx, hy']) (by cases c <;> simp [hx', hy])
  simp [hx, hy] at eq

private theorem rect_and (c : Bool) :
    Rectangular (fun x y : Bool => if x && y then c else !c) c := by
  cases c <;> unfold Rectangular <;> decide

private theorem witness_of_forces (a : X → Bool) (b : Y → Bool)
    (S : Finset (X × Y)) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : Forces a b S) (c : Bool) : Witness a b S c := by
  classical
  by_contra hn
  let row (x : X) := ∃ y, (x, y) ∈ S ∧ (a x ^^ b y) = c
  let col (y : Y) := ∃ x, (x, y) ∈ S ∧ (a x ^^ b y) = c
  let f (x : X) := decide (row x)
  let g (y : Y) := decide (col y)
  let H (p q : Bool) := if p && q then c else !c
  have fit : ∀ p ∈ S, H (f p.1) (g p.2) = (a p.1 ^^ b p.2) := by
    intro ⟨x, y⟩ hp
    by_cases hc : (a x ^^ b y) = c
    · have hr : row x := ⟨y, hp, hc⟩
      have ht : col y := ⟨x, hp, hc⟩
      simp [H, f, g, hr, ht, hc]
    · have hc' := Bool.eq_not_iff.mpr hc
      by_cases hr : row x
      · have ht : ¬ col y := by
          rintro ⟨x', hx', he⟩
          obtain ⟨y', hy', he'⟩ := hr
          exact hn ⟨x, y, x', y', hp, hc, hy', he', hx', he⟩
        simp [H, f, g, hr, ht, hc']
      · simp [H, f, g, hr, hc']
  have eq : (fun x y => H (f x) (g y)) = (fun x y => a x ^^ b y) := by
    funext x y
    exact h f g H fit (x, y)
  have rect : Rectangular (fun x y => H (f x) (g y)) c :=
    rect_comp (rect_and c) f g
  exact xor_not_rectangular a b ha hb c (eq ▸ rect)

private theorem forces_of_connected_witness (a : X → Bool) (b : Y → Bool)
    (S : Finset (X × Y)) (hc : (sampleGraph S).Connected)
    (hw : ∀ c, Witness a b S c) : Forces a b S := by
  intro f g H hfit
  rcases gate_split H with hxor | hneg | ⟨c, hrect⟩
  · have hf (p : X × Y) (hp : p ∈ S) := (hxor (f p.1) (g p.2)).symm.trans (hfit p hp)
    intro p
    exact (hxor _ _).trans (parity_unique a b S hc f g hf p)
  · let g' (y : Y) := !(g y)
    have hf (p : X × Y) (hp : p ∈ S) : (f p.1 ^^ g' p.2) = (a p.1 ^^ b p.2) :=
      (hneg (f p.1) (g p.2)).symm.trans (hfit p hp)
    intro p
    exact (hneg _ _).trans (parity_unique a b S hc f g' hf p)
  · obtain ⟨x, y, x', y', hp, hne, hxy', he, hx'y, he'⟩ := hw c
    have a' := (hfit (x, y') hxy').trans he
    have b' := (hfit (x', y) hx'y).trans he'
    exact False.elim (hne ((hfit (x, y) hp).symm.trans (hrect _ _ _ _ a' b')))

/-- A sample teaches a two-block XOR target exactly when it is connected and
has the two color witnesses. Competitors range over the whole realized class. -/
theorem teaches_iff (a : X → Bool) (b : Y → Bool) (S : Finset (X × Y))
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    Teaches (fun _ => True) (target a b) (S.map (wordEquiv X Y).toEmbedding) ↔
      (sampleGraph S).Connected ∧ ∀ c, Witness a b S c := by
  rw [teaches_iff_forces]
  constructor
  · intro h
    obtain ⟨x, _⟩ := ha false
    obtain ⟨y, _⟩ := hb false
    exact ⟨connected_of_forces a b S x y h, witness_of_forces a b S ha hb h⟩
  · exact fun ⟨hc, hw⟩ => forces_of_connected_witness a b S hc hw


private theorem edge_count [Fintype X] [Fintype Y] (S : Finset (X × Y))
    (hc : (sampleGraph S).Connected) :
    Fintype.card X + Fintype.card Y ≤ S.card + 1 := by
  let edgeMap (p : S) : (sampleGraph S).edgeSet :=
    ⟨s(Sum.inl p.val.1, Sum.inr p.val.2),
      (SimpleGraph.mem_edgeSet _).mpr (show (sampleGraph S).Adj
        (.inl p.val.1) (.inr p.val.2) from p.property)⟩
  have surj : Function.Surjective edgeMap := by
    intro e
    obtain ⟨q, hq⟩ := e
    induction q using Sym2.inductionOn with
    | _ v w =>
      have hadj := (SimpleGraph.mem_edgeSet _).mp hq
      cases v with
      | inl x =>
        cases w with
        | inl _ => exact False.elim hadj
        | inr y => exact ⟨⟨(x, y), hadj⟩, rfl⟩
      | inr y =>
        cases w with
        | inr _ => exact False.elim hadj
        | inl x =>
          refine ⟨⟨(x, y), hadj⟩, Subtype.ext ?_⟩
          exact Sym2.eq_swap
  have lower := hc.card_vert_le_card_edgeSet_add_one
  have upper := Nat.card_le_card_of_surjective edgeMap surj
  rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at lower
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at upper
  omega

private theorem witness_two (a : X → Bool) (b : Y → Bool)
    (S : Finset (X × Y)) (c : Bool) (hw : Witness a b S c) :
    ∃ p q, p ∈ S ∧ q ∈ S ∧ (a p.1 ^^ b p.2) = c ∧
      (a q.1 ^^ b q.2) = c ∧ p ≠ q := by
  obtain ⟨x, y, x', y', hp, hn, hp', he, hq', he'⟩ := hw
  refine ⟨(x, y'), (x', y), hp', hq', he, he', ?_⟩
  intro eq
  have : y' = y := congrArg Prod.snd eq
  apply hn
  simpa only [this] using he

private theorem witnesses_card (a : X → Bool) (b : Y → Bool)
    (S : Finset (X × Y)) (hw : ∀ c, Witness a b S c) : 4 ≤ S.card := by
  classical
  let P (p : X × Y) : Prop := (a p.1 ^^ b p.2) = false
  obtain ⟨p, q, hp, hq, he, he', hn⟩ := witness_two a b S false (hw false)
  obtain ⟨r, t, hr, ht, hf, hf', hn'⟩ := witness_two a b S true (hw true)
  have h₀ : 1 < (S.filter P).card :=
    Finset.one_lt_card_iff.mpr ⟨p, q, Finset.mem_filter.mpr ⟨hp, he⟩,
      Finset.mem_filter.mpr ⟨hq, he'⟩, hn⟩
  have h₁ : 1 < (S.filter (fun p => ¬ P p)).card :=
    Finset.one_lt_card_iff.mpr ⟨r, t,
      Finset.mem_filter.mpr ⟨hr, by change ¬ (a r.1 ^^ b r.2) = false; rw [hf]; decide⟩,
      Finset.mem_filter.mpr ⟨ht, by change ¬ (a t.1 ^^ b t.2) = false; rw [hf']; decide⟩, hn'⟩
  have eq := Finset.card_filter_add_card_filter_not (s := S) P
  omega

private theorem two_labels_of_three [Fintype X] (a : X → Bool)
    (ha : Function.Surjective a) (h : 2 < Fintype.card X) :
    ∃ x₀ x₁ x₂, x₀ ≠ x₂ ∧ a x₀ = a x₂ ∧ a x₀ ≠ a x₁ := by
  have hn : ¬ Function.Injective a := by
    intro inj
    have := Fintype.card_le_of_injective a inj
    rw [Fintype.card_bool] at this
    omega
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨x₀, x₂, he, hne⟩ := hn
  obtain ⟨x₁, h₁⟩ := ha (!(a x₀))
  exact ⟨x₀, x₁, x₂, hne, he, by rw [h₁]; cases a x₀ <;> decide⟩

private theorem base_witnesses (a : X → Bool) (b : Y → Bool)
    {x₀ x₁ x₂ : X} {y₀ y₁ : Y}
    (ha : a x₀ = a x₂) (ha' : a x₀ ≠ a x₁) (hb : b y₀ ≠ b y₁)
    (S : Finset (X × Y))
    (e₀ : (x₀, y₀) ∈ S) (e₁ : (x₁, y₀) ∈ S)
    (e₂ : (x₁, y₁) ∈ S) (e₃ : (x₂, y₁) ∈ S) : ∀ c, Witness a b S c := by
  have h₁ : (a x₁ ^^ b y₀) = !(a x₀ ^^ b y₀) := by
    revert ha'
    cases a x₀ <;> cases a x₁ <;> cases b y₀ <;> decide
  have h₂ : (a x₁ ^^ b y₁) = (a x₀ ^^ b y₀) := by
    revert ha' hb
    cases a x₀ <;> cases a x₁ <;> cases b y₀ <;> cases b y₁ <;> decide
  have h₃ : (a x₂ ^^ b y₁) = !(a x₀ ^^ b y₀) := by
    rw [← ha]
    revert hb
    cases a x₀ <;> cases b y₀ <;> cases b y₁ <;> decide
  intro c
  by_cases hc : c = (a x₀ ^^ b y₀)
  · subst c
    exact ⟨x₁, y₀, x₀, y₁, e₁, by rw [h₁]; cases (a x₀ ^^ b y₀) <;> decide,
      e₂, h₂, e₀, rfl⟩
  · have hc' : (!(a x₀ ^^ b y₀)) = c := (Bool.eq_not_of_ne hc).symm
    exact ⟨x₁, y₁, x₂, y₀, e₂, by rwa [h₂, ne_comm],
      e₁, h₁.trans hc', e₃, h₃.trans hc'⟩


private theorem upper_of_large_left [Fintype X] [Fintype Y]
    (a : X → Bool) (b : Y → Bool) (ha : Function.Surjective a)
    (hb : Function.Surjective b) (hlarge : 2 < Fintype.card X) :
    ∃ S : Finset (X × Y), S.card ≤ Fintype.card X + Fintype.card Y - 1 ∧ Forces a b S := by
  classical
  obtain ⟨x₀, x₁, x₂, hne, hsame, hdiff⟩ := two_labels_of_three a ha hlarge
  obtain ⟨y₀, hy₀⟩ := hb false
  obtain ⟨y₁, hy₁⟩ := hb true
  have hdiffY : b y₀ ≠ b y₁ := by simp [hy₀, hy₁]
  have hneY : y₁ ≠ y₀ := fun e => hdiffY (congrArg b e.symm)
  have hne₁ : x₁ ≠ x₂ := fun e => hdiff (hsame.trans (congrArg a e).symm)
  let rows := (Finset.univ : Finset X).image (fun x => (x, if x = x₂ then y₁ else y₀))
  let cols := ((Finset.univ : Finset Y).erase y₀).image (fun y => (x₁, y))
  let S := rows ∪ cols
  have rowEdge (x : X) : (x, if x = x₂ then y₁ else y₀) ∈ S :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
  have colEdge (y : Y) (h : y ≠ y₀) : (x₁, y) ∈ S :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨y,
      Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, rfl⟩))
  have e₀ : (x₀, y₀) ∈ S := by simpa only [ite_eq_right hne] using rowEdge x₀
  have e₁ : (x₁, y₀) ∈ S := by simpa only [ite_eq_right hne₁] using rowEdge x₁
  have e₂ : (x₁, y₁) ∈ S := colEdge y₁ hneY
  have e₃ : (x₂, y₁) ∈ S := by simpa using rowEdge x₂
  have budget : S.card ≤ Fintype.card X + Fintype.card Y - 1 := by
    have hr : rows.card ≤ Fintype.card X :=
      Finset.card_image_le.trans (Finset.card_univ (α := X)).le
    have ht : cols.card ≤ Fintype.card Y - 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ]
    have hsum := (Finset.card_union_le rows cols).trans (Nat.add_le_add hr ht)
    have hp : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y₀⟩
    change (rows ∪ cols).card ≤ Fintype.card X + Fintype.card Y - 1
    omega
  have across {x : X} {y : Y} (h : (x, y) ∈ S) :
      (sampleGraph S).Reachable (.inr y) (.inl x) :=
    SimpleGraph.Adj.reachable (show (sampleGraph S).Adj (.inr y) (.inl x) from h)
  have right (y : Y) : (sampleGraph S).Reachable (.inr y₀) (.inr y) := by
    by_cases he : y = y₀
    · subst y
      exact SimpleGraph.Reachable.refl _
    · exact (across e₁).trans (across (colEdge y he)).symm
  have left (x : X) : (sampleGraph S).Reachable (.inr y₀) (.inl x) := by
    by_cases he : x = x₂
    · subst x
      exact (right y₁).trans (across e₃)
    · exact across (by simpa only [ite_eq_right he] using rowEdge x)
  have connected : (sampleGraph S).Connected := by
    have reach (z : X ⊕ Y) : (sampleGraph S).Reachable (.inr y₀) z :=
      Sum.rec left right z
    exact { nonempty := ⟨.inr y₀⟩, preconnected := fun v w => (reach v).symm.trans (reach w) }
  exact ⟨S, budget, forces_of_connected_witness a b S connected
    (base_witnesses a b hsame hdiff hdiffY S e₀ e₁ e₂ e₃)⟩

private theorem swap_forces (a : X → Bool) (b : Y → Bool) (S : Finset (Y × X))
    (h : Forces b a S) : Forces a b (S.map (Equiv.prodComm Y X).toEmbedding) := by
  intro f g H hfit
  have fit (q : Y × X) (hq : q ∈ S) :
      H (f q.2) (g q.1) = (b q.1 ^^ a q.2) :=
    (hfit (q.2, q.1) (Finset.mem_map.mpr ⟨q, hq, rfl⟩)).trans (Bool.xor_comm _ _)
  intro p
  exact (h g f (fun y x => H x y) fit (p.2, p.1)).trans (Bool.xor_comm _ _)

/-- The least sample size is four for two two-point sides and the vertex count
minus one otherwise. This equivalent maximum form includes both cases. -/
theorem teaching_budget_iff [Fintype X] [Fintype Y] (a : X → Bool) (b : Y → Bool)
    (ha : Function.Surjective a) (hb : Function.Surjective b) (k : ℕ) :
    (∃ S : Finset (X × Y), S.card ≤ k ∧
      Teaches (fun _ => True) (target a b) (S.map (wordEquiv X Y).toEmbedding)) ↔
      max 4 (Fintype.card X + Fintype.card Y - 1) ≤ k := by
  classical
  constructor
  · rintro ⟨S, hs, ht⟩
    obtain ⟨hc, hw⟩ := (teaches_iff a b S ha hb).mp ht
    have connectedBound := edge_count S hc
    exact max_le ((witnesses_card a b S hw).trans hs) (by omega)
  · intro hk
    have cardBound := (le_max_right 4 (Fintype.card X + Fintype.card Y - 1)).trans hk
    by_cases hx : 2 < Fintype.card X
    · obtain ⟨S, hS, hf⟩ := upper_of_large_left a b ha hb hx
      exact ⟨S, hS.trans cardBound, (teaches_iff_forces a b S).mpr hf⟩
    by_cases hy : 2 < Fintype.card Y
    · obtain ⟨S, hS, hf⟩ := upper_of_large_left b a hb ha hy
      let T := S.map (Equiv.prodComm Y X).toEmbedding
      refine ⟨T, ?_, (teaches_iff_forces a b T).mpr (swap_forces a b S hf)⟩
      rw [show T.card = S.card from Finset.card_map _]
      exact (by simpa only [Nat.add_comm] using hS : S.card ≤
        Fintype.card X + Fintype.card Y - 1).trans cardBound
    · have ha₂ := Fintype.card_le_of_surjective a ha
      have hb₂ := Fintype.card_le_of_surjective b hb
      rw [Fintype.card_bool] at ha₂ hb₂
      have ha' : Fintype.card X = 2 := by omega
      have hb' : Fintype.card Y = 2 := by omega
      refine ⟨Finset.univ, ?_, (teaches_iff_forces a b Finset.univ).mpr ?_⟩
      · rw [Finset.card_univ, Fintype.card_prod, ha', hb']
        exact (le_max_left 4 _).trans hk
      · intro f g H hfit p
        exact hfit p (Finset.mem_univ _)

end D5.S3.Observer.Separation.XorSampleTeaching
