/- GID: D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/UnorderedTrees/SignedTreeClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Sym.Sym2]
   utility: none
   digest: Recursive unordered child forests classify bounded signed trees and permit an exhaustive count. -/

/-
admission_basis: escape-witness
toClass_eq_iff_moves: proof_shape: content
escape_witness: localEquiv_iff_moves realizes recursive matches through moves in a single child,
within-bin permutations, and swaps of the root bins.
Live consumer: SignedTreeRatioRefutation.realizeOnFin_orbit_iff.
The realization uses the rooted parent data of ParentTree.
-/

import D5.S3.Combinatorics.UnorderedTrees.ParentTree
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Sym.Sym2

/-! Bounded presentations and their finite recursive codes. -/
namespace D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses

/-- A signed tree with a height bound. The two lists give positive and negative children. -/
def SignedTree : ℕ → Type
  | 0 => Empty
  | h + 1 => List (SignedTree h) × List (SignedTree h)

/-- At every vertex the two color forests form an unordered pair of multisets. -/
def TreeClass : ℕ → Type
  | 0 => Empty
  | h + 1 => Sym2 (Multiset (TreeClass h))

/-- Match children up to a sibling permutation and independent subtree equivalences. -/
private def Matches {α : Type} (r : α → α → Prop) (xs ys : List α) : Prop :=
  ∃ zs, List.Forall₂ r xs zs ∧ zs.Perm ys

/-- Match both color forests, allowing a simultaneous sign flip at the root. -/
private def LocalEquiv : (h : ℕ) → SignedTree h → SignedTree h → Prop
  | 0, x, _ => nomatch x
  | h + 1, x, y =>
    (Matches (LocalEquiv h) x.1 y.1 ∧ Matches (LocalEquiv h) x.2 y.2) ∨
    (Matches (LocalEquiv h) x.1 y.2 ∧ Matches (LocalEquiv h) x.2 y.1)

/-- Forget sibling order and color names recursively. -/
def toClass : (h : ℕ) → SignedTree h → TreeClass h
  | 0, t => nomatch t
  | h + 1, t => Sym2.mk ↑(t.1.map (toClass h)) ↑(t.2.map (toClass h))

private theorem multiset_map_eq_iff {α β : Type} (f : α → β) (xs ys : List α) :
    (↑(xs.map f) : Multiset β) = ↑(ys.map f) ↔ Matches (fun a b => f a = f b) xs ys := by
  have composition := congrFun (congrFun (List.eq_map_comp_perm f) (xs.map f)) ys
  rw [Multiset.coe_eq_coe, ← composition]
  simp only [Relation.Comp, Matches, ← List.forall₂_eq_eq_eq,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]

/-- Equality in the unordered representation is precisely local sign-equivalence. -/
private theorem toClass_eq_iff (h : ℕ) (x y : SignedTree h) :
    toClass h x = toClass h y ↔ LocalEquiv h x y := by
  induction h with
  | zero => exact nomatch x
  | succ h ih =>
    change List (SignedTree h) × List (SignedTree h) at x y
    have align := @Sym2.eq_iff (Multiset (TreeClass h))
      ↑(x.1.map (toClass h)) ↑(x.2.map (toClass h))
      ↑(y.1.map (toClass h)) ↑(y.2.map (toClass h))
    have childEq : (fun a b => toClass h a = toClass h b) = LocalEquiv h :=
      funext fun a => funext fun b => propext (ih a b)
    exact align.trans (by simp only [multiset_map_eq_iff, childEq, LocalEquiv])

/-- A generator is a reordering within the colors, a root flip, or a move in a
positive child. A move in a negative child can be surrounded by two root flips. -/
inductive LocalStep : (h : ℕ) → SignedTree h → SignedTree h → Prop
  | reorder {h : ℕ} {xs ys zs ws : List (SignedTree h)}
      (positive : xs.Perm zs) (negative : ys.Perm ws) :
      LocalStep (h + 1) (xs, ys) (zs, ws)
  | flip {h : ℕ} (xs ys : List (SignedTree h)) :
      LocalStep (h + 1) (xs, ys) (ys, xs)
  | inChild {h : ℕ} (before after other : List (SignedTree h))
      {a b : SignedTree h} (step : LocalStep h a b) :
      LocalStep (h + 1) (before ++ a :: after, other) (before ++ b :: after, other)

private theorem step_preserves_class {h : ℕ} {a b : SignedTree h} (step : LocalStep h a b) :
    toClass h a = toClass h b := by
  induction step with
  | @reorder h _ _ _ _ positive negative =>
    exact congrArg₂ (Sym2.mk (α := Multiset (TreeClass h)))
      (Multiset.coe_eq_coe.mpr (positive.map (toClass h)))
      (Multiset.coe_eq_coe.mpr (negative.map (toClass h)))
  | flip => exact Sym2.eq_swap
  | @inChild h before after other a b _ ih =>
    have mapped : (before ++ a :: after).map (toClass h) =
        (before ++ b :: after).map (toClass h) := by
      simp only [List.map_append, List.map_cons, ih]
    exact congrArg (fun xs : List (TreeClass h) => Sym2.mk (↑xs : Multiset (TreeClass h))
      ↑(other.map (toClass h))) mapped

private theorem forall₂_moves {h : ℕ} {xs ys : List (SignedTree h)}
    (matched : List.Forall₂ (Relation.ReflTransGen (LocalStep h)) xs ys)
    (before other : List (SignedTree h)) :
    Relation.ReflTransGen (LocalStep (h + 1)) (before ++ xs, other) (before ++ ys, other) := by
  induction matched generalizing before with
  | nil => exact .refl
  | @cons a b xs ys ab _ ih =>
    let replaceHead : SignedTree h → SignedTree (h + 1) :=
      fun c => (before ++ c :: xs, other)
    have head : Relation.ReflTransGen (LocalStep (h + 1))
        (before ++ a :: xs, other) (before ++ b :: xs, other) :=
      Relation.ReflTransGen.lift replaceHead
        (fun _ _ step => LocalStep.inChild before xs other step) a b ab
    exact head.trans (by
      simpa only [List.append_assoc, List.singleton_append] using ih (before ++ [b]))

private theorem matches_moves {h : ℕ}
    (subtree : ∀ a b, LocalEquiv h a b → Relation.ReflTransGen (LocalStep h) a b)
    {xs ys : List (SignedTree h)} (matched : Matches (LocalEquiv h) xs ys)
    (other : List (SignedTree h)) :
    Relation.ReflTransGen (LocalStep (h + 1)) (xs, other) (ys, other) := by
  obtain ⟨zs, hrel, hperm⟩ := matched
  exact (forall₂_moves (List.Forall₂.imp subtree hrel) [] other).tail
    (.reorder hperm (List.Perm.refl other))

/-- The recursive matching relation is generated by sibling reorderings and vertex flips. -/
private theorem localEquiv_iff_moves (h : ℕ) (x y : SignedTree h) :
    LocalEquiv h x y ↔ Relation.ReflTransGen (LocalStep h) x y := by
  constructor
  · induction h with
    | zero => exact nomatch x
    | succ h ih =>
      change List (SignedTree h) × List (SignedTree h) at x y
      intro rel
      change (Matches (LocalEquiv h) x.1 y.1 ∧ Matches (LocalEquiv h) x.2 y.2) ∨
        (Matches (LocalEquiv h) x.1 y.2 ∧ Matches (LocalEquiv h) x.2 y.1) at rel
      have align {xs ys zs ws : List (SignedTree h)}
          (left : Matches (LocalEquiv h) xs zs) (right : Matches (LocalEquiv h) ys ws) :
          Relation.ReflTransGen (LocalStep (h + 1)) (xs, ys) (zs, ws) :=
        ((matches_moves ih left ys).tail (.flip zs ys)).trans
          ((matches_moves ih right zs).tail (.flip ws zs))
      rcases rel with ⟨left, right⟩ | ⟨left, right⟩
      · exact align left right
      · exact (align left right).tail (.flip y.2 y.1)
  · intro moves
    apply (toClass_eq_iff h x y).mp
    induction moves with
    | refl => rfl
    | tail _ step ih => exact ih.trans (step_preserves_class step)

/-- The unordered-pair code classifies the equivalence generated by the local moves. -/
theorem toClass_eq_iff_moves (h : ℕ) (x y : SignedTree h) :
    toClass h x = toClass h y ↔ Relation.ReflTransGen (LocalStep h) x y :=
  (toClass_eq_iff h x y).trans (localEquiv_iff_moves h x y)

private theorem toClass_surjective (h : ℕ) : Function.Surjective (toClass h) := by
  induction h with
  | zero => exact fun t => nomatch t
  | succ h ih =>
    intro t
    change Sym2 (Multiset (TreeClass h)) at t
    induction t using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨xs, rfl⟩ := Quotient.exists_rep a
      obtain ⟨ys, rfl⟩ := Quotient.exists_rep b
      obtain ⟨x, rfl⟩ := ih.list_map xs
      obtain ⟨y, rfl⟩ := ih.list_map ys
      exact ⟨(x, y), rfl⟩

private def weight {α : Type} (size : α → ℕ) (s : Multiset α) : ℕ :=
  (s.map size).sum

/-- Number of vertices in a tree class. -/
private def size : (h : ℕ) → TreeClass h → ℕ
  | 0, t => nomatch t
  | h + 1, t =>
    Sym2.lift
      ⟨fun a b => 1 + (weight (size h) a + weight (size h) b),
        fun a b => congrArg (1 + ·) (Nat.add_comm (weight (size h) a) (weight (size h) b))⟩ t

private theorem size_pos (h : ℕ) (t : TreeClass h) : 0 < size h t := by
  cases h with
  | zero => exact nomatch t
  | succ h =>
    change Sym2 (Multiset (TreeClass h)) at t
    induction t using Sym2.inductionOn with
    | _ a b => change 0 < 1 + (_ + _); omega

/-- Count vertices before taking local sign-equivalence. -/
def signedSize : (h : ℕ) → SignedTree h → ℕ
  | 0, t => nomatch t
  | h + 1, t => 1 + ((t.1.map (signedSize h)).sum + (t.2.map (signedSize h)).sum)

private theorem size_toClass (h : ℕ) (t : SignedTree h) : size h (toClass h t) = signedSize h t := by
  induction h with
  | zero => exact nomatch t
  | succ h ih =>
    change 1 + (weight (size h) ↑(t.1.map (toClass h)) +
      weight (size h) ↑(t.2.map (toClass h))) = _
    simp [weight, List.map_map, Function.comp_def, ih, signedSize]

private instance classDecEq : (h : ℕ) → DecidableEq (TreeClass h)
  | 0 => fun t => nomatch t
  | h + 1 =>
    letI := classDecEq h
    inferInstanceAs (DecidableEq (Sym2 (Multiset (TreeClass h))))

/-- Enumerate forests from size-indexed child lists. Fuel bounds the number of children. -/
private def forests {α : Type} (children : ℕ → List α) (fuel n : ℕ) :
    List (Multiset α) :=
  match fuel with
  | 0 => if n = 0 then [0] else []
  | fuel + 1 =>
    if n = 0 then [0] else
      (List.range n).flatMap fun k =>
        (children (k + 1)).flatMap fun t =>
          (forests children fuel (n - (k + 1))).map (t ::ₘ ·)

private theorem mem_forests {α : Type} {sz : α → ℕ} {children : ℕ → List α}
    (positive : ∀ t, 0 < sz t) (complete : ∀ t, t ∈ children (sz t))
    (s : Multiset α) (fuel : ℕ) (bound : weight sz s ≤ fuel) :
    s ∈ forests children fuel (weight sz s) := by
  induction s using Multiset.induction_on generalizing fuel with
  | empty => cases fuel <;> simp [forests, weight]
  | cons t rest ih =>
    have hp := positive t
    simp only [weight, Multiset.map_cons, Multiset.sum_cons] at bound ⊢
    change sz t + weight sz rest ≤ fuel at bound
    change t ::ₘ rest ∈ forests children fuel (sz t + weight sz rest)
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hr : weight sz rest ≤ fuel := by omega
      have hk : sz t - 1 + 1 = sz t := by omega
      have hlt : sz t - 1 < sz t + weight sz rest := by omega
      have hsub : sz t + weight sz rest - sz t = weight sz rest := by omega
      simp only [forests, show sz t + weight sz rest ≠ 0 by omega, ite_false,
        List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨sz t - 1, hlt, t, ?_, rest, ?_, rfl⟩
      · rw [hk]
        exact complete t
      · rw [hk, hsub]
        exact ih fuel hr

private def candidates : (h : ℕ) → ℕ → List (TreeClass h)
  | 0, _ => []
  | h + 1, n =>
    (List.range n).flatMap fun left =>
      let right := n - 1 - left
      (forests (candidates h) left left).flatMap fun a =>
        (forests (candidates h) right right).map (Sym2.mk a)

private theorem mem_candidates (h : ℕ) (t : TreeClass h) :
    t ∈ candidates h (size h t) := by
  induction h with
  | zero => exact nomatch t
  | succ h ih =>
    change Sym2 (Multiset (TreeClass h)) at t
    induction t using Sym2.inductionOn with
    | _ a b =>
      let left := weight (size h) a
      let right := weight (size h) b
      change Sym2.mk a b ∈ candidates (h + 1) (1 + (left + right))
      have hb : 1 + (left + right) - 1 - left = right := by omega
      rw [candidates]
      refine List.mem_flatMap.mpr ⟨left, List.mem_range.mpr (by omega), ?_⟩
      rw [hb]
      exact List.mem_flatMap.mpr ⟨a, mem_forests (size_pos h) ih a _ le_rfl,
        List.mem_map.mpr ⟨b, mem_forests (size_pos h) ih b _ le_rfl, rfl⟩⟩

/-- The local sign-equivalence classes on n vertices. -/
abbrev Classes (n : ℕ) := {t : TreeClass n // size n t = n}

abbrev SizedSignedTree (n : ℕ) := {t : SignedTree n // signedSize n t = n}

/-- The quotient on signed presentations of the required vertex count. -/
def sizedLocalSetoid (n : ℕ) : Setoid (SizedSignedTree n) where
  r x y := Relation.ReflTransGen (LocalStep n) x.1 y.1
  iseqv := {
    refl _ := .refl
    symm h := (toClass_eq_iff_moves n _ _).mp ((toClass_eq_iff_moves n _ _).mpr h).symm
    trans h k := h.trans k }

/-- The signed-tree orbit quotient is equivalent to the sized unordered-pair representation. -/
noncomputable def orbitsEquivClasses (n : ℕ) : Quotient (sizedLocalSetoid n) ≃ Classes n := by
  let encode : SizedSignedTree n → Classes n :=
    fun x => ⟨toClass n x.1, (size_toClass n x.1).trans x.2⟩
  let encodeOrbit : Quotient (sizedLocalSetoid n) → Classes n :=
    Quotient.lift encode (fun x y h => Subtype.ext ((toClass_eq_iff_moves n x.1 y.1).mpr h))
  refine Equiv.ofBijective encodeOrbit ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b h => ?_)
    exact Quotient.sound ((toClass_eq_iff_moves n a.1 b.1).mp (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx⟩ := toClass_surjective n y.1
    have hs : signedSize n x = n := (size_toClass n x).symm.trans (hx ▸ y.2)
    exact ⟨Quotient.mk _ ⟨x, hs⟩, Subtype.ext hx⟩

/-- Filter by vertex count and identify repeated representatives by quotient equality. -/
private def classFinset (n : ℕ) : Finset (TreeClass n) :=
  (candidates n n).toFinset.filter (fun t => size n t = n)

private def classesEquivFinset (n : ℕ) : Classes n ≃ ↥(classFinset n) where
  toFun t := by
    have ht := mem_candidates n t.1
    rw [t.2] at ht
    exact ⟨t.1, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, t.2⟩⟩
  invFun t := ⟨t.1, (Finset.mem_filter.mp t.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def classesTwo : Classes 2 ≃ Fin 1 :=
  (classesEquivFinset 2).trans (Finset.equivFinOfCardEq (by decide))

noncomputable def classesThree : Classes 3 ≃ Fin 3 :=
  (classesEquivFinset 3).trans (Finset.equivFinOfCardEq (by decide))

noncomputable def classesFour : Classes 4 ≃ Fin 7 :=
  (classesEquivFinset 4).trans (Finset.equivFinOfCardEq (by decide))

open D5.S3.Combinatorics.UnorderedTrees.ParentTree (Tree)

/-- The sign at a nonroot vertex belongs to its edge to its parent.
The fixed root carries a forced dummy value. -/
structure EdgeSigned (V : Type*) where
  tree : Tree V
  sign : V → Bool
  sign_root : sign tree.root = false

private def graftParent {I : Type*} {V : I → Type*} [∀ i, DecidableEq (V i)]
    (children : ∀ i, EdgeSigned (V i)) : Option (Σ i, V i) → Option (Σ i, V i)
  | none => none
  | some ⟨i, v⟩ =>
    let T := (children i).tree
    if v = T.root then none else some ⟨i, T.parent v⟩

private theorem graft_reaches {I : Type*} {V : I → Type*} [∀ i, DecidableEq (V i)]
    (children : ∀ i, EdgeSigned (V i)) (i : I) (v : V i) (k : ℕ)
    (h : (((children i).tree.parent)^[k]) v = (children i).tree.root) :
    ∃ j, ((graftParent children)^[j]) (some ⟨i, v⟩) = none := by
  classical
  induction k generalizing v with
  | zero =>
    have hv : v = (children i).tree.root := h
    exact ⟨1, by simp [graftParent, hv]⟩
  | succ k ih =>
    by_cases hv : v = (children i).tree.root
    · exact ⟨1, by simp [graftParent, hv]⟩
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j + 1, by simpa [Function.iterate_succ_apply, graftParent, hv] using hj⟩

/-- Attach each indexed child tree to a new root with its given incoming sign. -/
noncomputable def graft {I : Type*} {V : I → Type*}
    (edge : I → Bool) (children : ∀ i, EdgeSigned (V i)) : EdgeSigned (Option (Σ i, V i)) := by
  classical
  exact
    { tree :=
        { parent := graftParent children
          root := none
          fixed_root := rfl
          reaches := fun w =>
            match w with
            | none => ⟨0, rfl⟩
            | some ⟨i, v⟩ =>
              let ⟨k, hk⟩ := (children i).tree.reaches v
              graft_reaches children i v k hk }
      sign := fun w =>
        match w with
        | none => false
        | some ⟨i, v⟩ =>
          if v = (children i).tree.root then edge i else (children i).sign v
      sign_root := rfl }

abbrev ChildIndex {h : ℕ} (t : SignedTree (h + 1)) :=
  Fin t.1.length ⊕ Fin t.2.length

def child {h : ℕ} (t : SignedTree (h + 1)) : ChildIndex t → SignedTree h
  | .inl i => t.1.get i
  | .inr i => t.2.get i

def childSign {h : ℕ} {t : SignedTree (h + 1)} : ChildIndex t → Bool
  | .inl _ => true
  | .inr _ => false

/-- The vertex carrier uses positions, so two equal child subtrees still have distinct vertices. -/
def Vertices : (h : ℕ) → SignedTree h → Type
  | 0, t => nomatch t
  | h + 1, t => Option (Σ i : ChildIndex t, Vertices h (child t i))

/-- Realize a height-bounded presentation as an edge-signed tree on its occurrences. -/
noncomputable def realize : (h : ℕ) → (t : SignedTree h) → EdgeSigned (Vertices h t)
  | 0, t => nomatch t
  | h + 1, t => graft childSign (fun i => realize h (child t i))

end D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses
