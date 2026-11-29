/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedWordCopyGraph
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Word-core copies, clique trees, and inherited gains. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension
import D5.S3.Combinatorics.Graph.Chordal.CliqueTreeGroupSeparator
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.Elimination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel

compile_only_with_mathlib

/-! Omega original.

# Coordinate-line copies of pinned graphs

The old vertices of a template are replaced by a clique of words. Each coordinate
line receives its own fresh vertices. The first differing coordinate determines
the core gain and agrees exactly with the template gain along every line.
The length is written as `n + 1`, covering every positive integer length.
-/

noncomputable section
open Classical
open SimpleGraph.ChordalResidualExtension

namespace SimpleGraph.PinnedWordCopy

variable {A B E : Type*}

abbrev Word (A : Type*) (L : ℕ) := Fin L → A
abbrev Line (A : Type*) (n : ℕ) := Fin (n + 1) × Word A n
abbrev Vertex (A B : Type*) (n : ℕ) := Word A (n + 1) ⊕ (Line A n × B)

/-- A line is specified by its varying coordinate and all remaining letters. -/
def lineWord {n : ℕ} (l : Line A n) (a : A) : Word A (n + 1) :=
  l.1.insertNth a l.2

@[simp] theorem lineWord_coord {n : ℕ} (l : Line A n) (a : A) :
    lineWord l a l.1 = a := by simp [lineWord]

@[simp] theorem lineWord_remove {n : ℕ} (l : Line A n) (a : A) :
    l.1.removeNth (lineWord l a) = l.2 := by simp [lineWord]

theorem lineWord_injective {n : ℕ} (l : Line A n) : Function.Injective (lineWord l) := by
  intro a b h
  simpa using congrFun h l.1

def lineEmbedding {n : ℕ} (l : Line A n) : A ↪ Word A (n + 1) :=
  ⟨lineWord l, lineWord_injective l⟩

def OnLine {n : ℕ} (l : Line A n) (w : Word A (n + 1)) : Prop :=
  l.1.removeNth w = l.2

@[simp] theorem onLine_lineWord {n : ℕ} (l : Line A n) (a : A) :
    OnLine l (lineWord l a) := by simp [OnLine]

/-- First-difference gain, with zero diagonal even for an empty word. -/
def wordGain [Zero E] (g : A → A → E) : (L : ℕ) → Word A L → Word A L → E
  | 0, _, _ => 0
  | L + 1, x, y => if x 0 = y 0 then wordGain g L (Fin.tail x) (Fin.tail y)
      else g (x 0) (y 0)

@[simp] theorem wordGain_diagonal [Zero E] (g : A → A → E) (L : ℕ) (x : Word A L) :
    wordGain g L x x = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simpa only [wordGain, ite_true] using ih (Fin.tail x)

theorem wordGain_single [Zero E] (g : A → A → E) (hg : ∀ a, g a a = 0)
    (L : ℕ) (x y : Word A L) (k : Fin L)
    (h : ∀ j, j ≠ k → x j = y j) : wordGain g L x y = g (x k) (y k) := by
  induction L with
  | zero => exact Fin.elim0 k
  | succ L ih =>
    cases k using Fin.cases with
    | zero =>
      by_cases h0 : x 0 = y 0
      · have ht : Fin.tail x = Fin.tail y := by
          funext j
          exact h j.succ (Fin.succ_ne_zero j)
        simp only [wordGain, if_pos h0, ht, wordGain_diagonal, h0, hg, ite_true]
      · simp only [wordGain, if_neg h0]
    | succ k =>
      have h0 : x 0 = y 0 := h 0 ((Fin.succ_ne_zero k).symm)
      simp only [wordGain, if_pos h0]
      exact ih (Fin.tail x) (Fin.tail y) k (fun j hj => h j.succ (by
        intro he
        exact hj (Fin.succ_injective _ he)))

theorem wordGain_line [Zero E] (g : A → A → E) (hg : ∀ a, g a a = 0)
    {n : ℕ} (l : Line A n) (a b : A) :
    wordGain g (n + 1) (lineWord l a) (lineWord l b) = g a b := by
  have h := wordGain_single g hg (n + 1) (lineWord l a) (lineWord l b) l.1 (by
    intro j hj
    rcases Fin.eq_self_or_eq_succAbove l.1 j with he | ⟨i, rfl⟩
    · exact (hj he).elim
    · simp [lineWord])
  simpa using h

section CoreGain
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wordGain_skew (g : A → A → E) (hg : Skew g) (L : ℕ) :
    Skew (wordGain g L) := by
  induction L with
  | zero => intro x y; simp [wordGain]
  | succ L ih =>
    intro x y
    by_cases h : x 0 = y 0
    · simpa only [wordGain, if_pos h, if_pos h.symm] using ih (Fin.tail x) (Fin.tail y)
    · simpa only [wordGain, if_neg h, if_neg (Ne.symm h)] using hg (x 0) (y 0)

theorem wordGain_bound (g : A → A → E) (hg : ∀ a b, ‖g a b‖ ≤ 1)
    (L : ℕ) (x y : Word A L) : ‖wordGain g L x y‖ ≤ 1 := by
  induction L with
  | zero => simp [wordGain]
  | succ L ih =>
    simp only [wordGain]
    split_ifs
    · exact ih (Fin.tail x) (Fin.tail y)
    · exact hg _ _

theorem wordGain_holonomy (g : A → A → E) (hsk : Skew g)
    (hcap : ∀ a b, ‖g a b‖ ≤ 1)
    (htri : ∀ a b c, ‖holonomy g a b c‖ ≤ 1)
    (L : ℕ) (x y z : Word A L) : ‖holonomy (wordGain g L) x y z‖ ≤ 1 := by
  induction L with
  | zero => simp [holonomy, wordGain]
  | succ L ih =>
    by_cases hab : x 0 = y 0
    · by_cases hbc : y 0 = z 0
      · simpa only [holonomy, wordGain, if_pos hab, if_pos hbc,
          if_pos (hab.trans hbc)] using ih (Fin.tail x) (Fin.tail y) (Fin.tail z)
      · have hac : x 0 ≠ z 0 := by simpa only [hab] using hbc
        simpa only [holonomy, wordGain, if_pos hab, if_neg hbc, if_neg hac,
          hab, ite_true, add_sub_cancel_right] using wordGain_bound g hcap L (Fin.tail x) (Fin.tail y)
    · by_cases hbc : y 0 = z 0
      · have hac : x 0 ≠ z 0 := by simpa only [← hbc] using hab
        simpa only [holonomy, wordGain, if_neg hab, if_pos hbc, if_neg hac,
          ← hbc, ite_true, add_sub_cancel_left] using wordGain_bound g hcap L (Fin.tail y) (Fin.tail z)
      · by_cases hac : x 0 = z 0
        · have he : holonomy (wordGain g (L + 1)) x y z =
              -wordGain g L (Fin.tail x) (Fin.tail z) := by
            simp only [holonomy, wordGain, if_neg hab, if_neg hbc, if_pos hac,
              ← hac, ite_eq_right (Ne.symm hab), ite_true, hsk (x 0) (y 0)]
            abel
          rw [he, norm_neg]
          exact wordGain_bound g hcap L _ _
        · simpa only [holonomy, wordGain, if_neg hab, if_neg hbc, if_neg hac]
            using htri (x 0) (y 0) (z 0)

end CoreGain

section CopiedGraph
variable {n : ℕ}

/-- The full template embeds along a coordinate line. -/
def copy (l : Line A n) : A ⊕ B → Vertex A B n
  | .inl a => .inl (lineWord l a)
  | .inr b => .inr (l, b)

theorem copy_injective (l : Line A n) : Function.Injective (copy (B := B) l) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (lineWord_injective l (Sum.inl.inj h))
    | inr b => cases h
  | inr a =>
    cases y with
    | inl b => cases h
    | inr b => exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj h))

/-- Distinct core words are all adjacent. Fresh edges stay in their own copy. -/
def graph (T : SimpleGraph (A ⊕ B)) : SimpleGraph (Vertex A B n) where
  Adj
    | .inl x, .inl y => x ≠ y
    | .inl x, .inr (l, b) => ∃ a, lineWord l a = x ∧ T.Adj (.inl a) (.inr b)
    | .inr (l, b), .inl x => ∃ a, lineWord l a = x ∧ T.Adj (.inr b) (.inl a)
    | .inr (l, b), .inr (m, c) => l = m ∧ T.Adj (.inr b) (.inr c)
  symm := by
    constructor
    rintro (x | ⟨l, b⟩) (y | ⟨m, c⟩) h
    · exact h.symm
    · obtain ⟨a, ha, he⟩ := h; exact ⟨a, ha, he.symm⟩
    · obtain ⟨a, ha, he⟩ := h; exact ⟨a, ha, he.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (x | ⟨l, b⟩) h
    · exact h rfl
    · exact h.2.ne rfl

variable (T : SimpleGraph (A ⊕ B))

/-- The core is an induced complete graph. -/
def wordEmbedding : (⊤ : SimpleGraph (Word A (n + 1))) ↪g graph (n := n) T where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by intro x y; rfl

theorem copy_adj_iff (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (l : Line A n) (x y : A ⊕ B) :
    (graph T).Adj (copy l x) (copy l y) ↔ T.Adj x y := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      change (lineWord l a ≠ lineWord l b) ↔ T.Adj (.inl a) (.inl b)
      constructor
      · intro h
        exact hS ⟨a, rfl⟩ ⟨b, rfl⟩ (fun he => h (by cases Sum.inl.inj he; rfl))
      · intro h he
        exact h.ne (congrArg Sum.inl (lineWord_injective l he))
    | inr b =>
      change (∃ c, lineWord l c = lineWord l a ∧ T.Adj (.inl c) (.inr b)) ↔ _
      constructor
      · rintro ⟨c, hc, he⟩; cases lineWord_injective l hc; exact he
      · exact fun h => ⟨a, rfl, h⟩
  | inr a =>
    cases y with
    | inl b =>
      change (∃ c, lineWord l c = lineWord l b ∧ T.Adj (.inr a) (.inl c)) ↔ _
      constructor
      · rintro ⟨c, hc, he⟩; cases lineWord_injective l hc; exact he
      · exact fun h => ⟨b, rfl, h⟩
    | inr b => change (l = l ∧ _) ↔ _; simp

/-- Each template is an induced subgraph, including its old edges. -/
def copyEmbedding (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (l : Line A n) : T ↪g graph (n := n) T where
  toFun := copy l
  inj' := copy_injective l
  map_rel_iff' := by intro u v; exact copy_adj_iff T hS l u v

/-- The induced injection on unoriented edge sets. -/
def copyEdgeEmbedding (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (l : Line A n) : T.edgeSet ↪ (graph (n := n) T).edgeSet :=
  (copyEmbedding T hS l).mapEdgeSet

theorem fresh_neighbor {l : Line A n} {b : B} {x : Vertex A B n}
    (h : (graph T).Adj (.inr (l, b)) x) :
    ∃ v : A ⊕ B, copy l v = x ∧ T.Adj (.inr b) v := by
  cases x with
  | inl w => obtain ⟨a, ha, he⟩ := h; exact ⟨.inl a, congrArg Sum.inl ha, he⟩
  | inr x =>
    rcases x with ⟨m, c⟩
    obtain ⟨rfl, he⟩ := h
    exact ⟨.inr c, rfl, he⟩

/-- Every triangle through a fresh vertex lies wholly in that template copy. -/
theorem triangle_through_fresh
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    {l : Line A n} {b : B} {x y : Vertex A B n}
    (h : Triangle (graph T) (.inr (l, b)) x y) :
    ∃ u v : A ⊕ B, copy l u = x ∧ copy l v = y ∧ Triangle T (.inr b) u v := by
  obtain ⟨u, rfl, hu⟩ := fresh_neighbor T h.1
  obtain ⟨v, rfl, hv⟩ := fresh_neighbor T h.2.2
  exact ⟨u, v, rfl, rfl, hu, (copy_adj_iff T hS l u v).mp h.2.1, hv⟩

end CopiedGraph

section Gain
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Template gains off the core and first-difference gains on the core. -/
def gain (g : (A ⊕ B) → (A ⊕ B) → E) : Vertex A B n → Vertex A B n → E
  | .inl x, .inl y => wordGain (fun a b => g (.inl a) (.inl b)) (n + 1) x y
  | .inl x, .inr (l, b) => if OnLine l x then g (.inl (x l.1)) (.inr b) else 0
  | .inr (l, b), .inl x => if OnLine l x then g (.inr b) (.inl (x l.1)) else 0
  | .inr (l, b), .inr (m, c) => if l = m then g (.inr b) (.inr c) else 0

theorem gain_skew (g : (A ⊕ B) → (A ⊕ B) → E) (hg : Skew g) :
    Skew (gain (n := n) g) := by
  rintro (x | ⟨l, b⟩) (y | ⟨m, c⟩)
  · exact wordGain_skew _ (fun a b => hg (.inl a) (.inl b)) _ x y
  · change (if OnLine m x then _ else 0) = -(if OnLine m x then _ else 0)
    split_ifs
    · exact hg (.inl (x m.1)) (.inr c)
    · simp
  · change (if OnLine l y then _ else 0) = -(if OnLine l y then _ else 0)
    split_ifs
    · exact hg (.inr b) (.inl (y l.1))
    · simp
  · by_cases h : l = m
    · subst m; simpa [gain] using hg (.inr b) (.inr c)
    · simp [gain, h, Ne.symm h]

/-- Agreement holds for every pair, including nonedges and repeated endpoints. -/
theorem gain_copy (g : (A ⊕ B) → (A ⊕ B) → E) (hg : Skew g)
    (l : Line A n) (u v : A ⊕ B) : gain g (copy l u) (copy l v) = g u v := by
  cases u with
  | inl a =>
    cases v with
    | inl b => exact wordGain_line _ (fun a => hg.diagonal (.inl a)) l a b
    | inr b => simp [copy, gain]
  | inr a => cases v <;> simp [copy, gain]

theorem holonomy_copy (g : (A ⊕ B) → (A ⊕ B) → E) (hg : Skew g)
    (l : Line A n) (u v w : A ⊕ B) :
    holonomy (gain g) (copy l u) (copy l v) (copy l w) = holonomy g u v w := by
  simp only [holonomy, gain_copy g hg]

theorem residual_copy (g : (A ⊕ B) → (A ⊕ B) → E) (hg : Skew g)
    (p : Vertex A B n → E) (l : Line A n) (u v : A ⊕ B) :
    residual (gain g) p (copy l u) (copy l v) = residual g (p ∘ copy l) u v := by
  simp only [ChordalResidualExtension.residual, gain_copy g hg, Function.comp_apply]

private theorem old_holonomy (T : SimpleGraph (A ⊕ B))
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (g : (A ⊕ B) → (A ⊕ B) → E) (hg : Skew g)
    (ht : ∀ a b c, Triangle T a b c → ‖holonomy g a b c‖ ≤ 1) (a b c : A) :
    ‖holonomy g (.inl a) (.inl b) (.inl c)‖ ≤ 1 := by
  by_cases hab : a = b
  · subst b; simp [holonomy, hg.diagonal]
  by_cases hbc : b = c
  · subst c; simp [holonomy, hg.diagonal]
  by_cases hac : a = c
  · subst c; simp [holonomy, hg.diagonal, hg (.inl a) (.inl b)]
  exact ht _ _ _ ⟨hS ⟨a, rfl⟩ ⟨b, rfl⟩ (by simpa using hab),
    hS ⟨b, rfl⟩ ⟨c, rfl⟩ (by simpa using hbc),
    hS ⟨a, rfl⟩ ⟨c, rfl⟩ (by simpa using hac)⟩

/-- Copying preserves unit triangle normalization and the old core edge cap. -/
theorem normalized_gain (T : SimpleGraph (A ⊕ B))
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (g : (A ⊕ B) → (A ⊕ B) → E) (hg : Skew g)
    (hc : ∀ a b : A, ‖g (.inl a) (.inl b)‖ ≤ 1)
    (ht : ∀ a b c, Triangle T a b c → ‖holonomy g a b c‖ ≤ 1) :
    Skew (gain (n := n) g) ∧
      (∀ x y : Word A (n + 1), ‖gain g (.inl x) (.inl y)‖ ≤ 1) ∧
      (∀ x y z, Triangle (graph (n := n) T) x y z → ‖holonomy (gain g) x y z‖ ≤ 1) := by
  have hsk := gain_skew (n := n) g hg
  have hf {l : Line A n} {b : B} {x y : Vertex A B n}
      (h : Triangle (graph T) (.inr (l, b)) x y) :
      ‖holonomy (gain g) (.inr (l, b)) x y‖ ≤ 1 := by
    obtain ⟨u, v, rfl, rfl, huv⟩ := triangle_through_fresh T hS h
    change ‖holonomy (gain g) (copy l (.inr b)) (copy l u) (copy l v)‖ ≤ 1
    rw [holonomy_copy g hg]
    exact ht _ _ _ huv
  refine ⟨hsk, fun x y => wordGain_bound _ hc _ x y, ?_⟩
  rintro (x | ⟨l, b⟩) (y | ⟨m, c⟩) (z | ⟨k, d⟩) h
  · exact wordGain_holonomy _ (fun a b => hg (.inl a) (.inl b)) hc
      (old_holonomy T hS g hg ht) _ x y z
  · rw [holonomy_rotate _ hsk (.inr (k, d)) (.inl x) (.inl y)]
    exact hf ⟨h.2.2.symm, h.1, h.2.1.symm⟩
  · rw [← holonomy_rotate _ hsk (.inl x) (.inr (m, c)) (.inl z)]
    exact hf ⟨h.2.1, h.2.2.symm, h.1.symm⟩
  · rw [← holonomy_rotate _ hsk (.inl x) (.inr (m, c)) (.inr (k, d))]
    exact hf ⟨h.2.1, h.2.2.symm, h.1.symm⟩
  · exact hf h
  · exact hf h
  · exact hf h
  · exact hf h

end Gain

end SimpleGraph.PinnedWordCopy

namespace SimpleGraph.PinnedWordCopy

section RootedTrees
variable {I C : Type*}

/-- All copies share the root and retain every nonroot bag separately. -/
abbrev BagIndex (C I : Type*) (r : I) := Option (C × {i : I // i ≠ r})

def treeMap (r : I) (c : C) (i : I) : BagIndex C I r :=
  if hi : i = r then none else some (c, ⟨i, hi⟩)

def treeForget (r : I) : BagIndex C I r → I
  | none => r
  | some (_, i) => i.val

@[simp] theorem treeMap_root (r : I) (c : C) : treeMap r c r = none := by simp [treeMap]

@[simp] theorem treeForget_map (r : I) (c : C) (i : I) :
    treeForget r (treeMap r c i) = i := by
  by_cases hi : i = r <;> simp [treeMap, treeForget, hi]

theorem treeMap_injective (r : I) (c : C) : Function.Injective (treeMap r c) := by
  intro i j h
  simpa using congrArg (treeForget r) h

def copiedTree (T : SimpleGraph I) (r : I) : SimpleGraph (BagIndex C I r) where
  Adj
    | none, none => False
    | none, some (_, j) => T.Adj r j.val
    | some (_, i), none => T.Adj i.val r
    | some (c, i), some (d, j) => c = d ∧ T.Adj i.val j.val
  symm := by
    constructor
    rintro (_ | ⟨c, i⟩) (_ | ⟨d, j⟩) h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (_ | ⟨c, i⟩) h
    · exact h
    · exact h.2.ne rfl

def treeEmbedding (T : SimpleGraph I) (r : I) (c : C) : T ↪g copiedTree (C := C) T r where
  toFun := treeMap r c
  inj' := treeMap_injective r c
  map_rel_iff' := by
    intro i j
    by_cases hi : i = r <;> by_cases hj : j = r <;>
      simp [treeMap, copiedTree, hi, hj]

def treeForgetHom (T : SimpleGraph I) (r : I) : copiedTree (C := C) T r →g T where
  toFun := treeForget r
  map_rel' := by
    rintro (_ | ⟨c, i⟩) (_ | ⟨d, j⟩) h
    · exact h.elim
    · exact h
    · exact h
    · exact h.2

private theorem unique_lower_neighbor {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    {a b c : I} (hab : T.Adj a b) (hac : T.Adj a c)
    (hb : (CliqueTreeGroupSeparator.route hT r b).length ≤
      (CliqueTreeGroupSeparator.route hT r a).length)
    (hc : (CliqueTreeGroupSeparator.route hT r c).length ≤
      (CliqueTreeGroupSeparator.route hT r a).length) : b = c := by
  have first {v : I} (hav : T.Adj a v)
      (hv : (CliqueTreeGroupSeparator.route hT r v).length ≤
        (CliqueTreeGroupSeparator.route hT r a).length) :
      v = (CliqueTreeGroupSeparator.route hT r a).penultimate := by
    rcases CliqueTreeGroupSeparator.route_adj hT r hav with he | he
    · have hh := congrArg Walk.length he
      simp only [Walk.length_concat] at hh
      omega
    · rw [he, Walk.penultimate_concat]
  exact (first hab hb).trans (first hac hc).symm

private theorem acyclic_of_unique_lower {J : Type*} (S : SimpleGraph J) (rank : J → ℕ)
    (hu : ∀ a b c, S.Adj a b → S.Adj a c → rank b ≤ rank a → rank c ≤ rank a → b = c) :
    S.IsAcyclic := by
  intro x p hp
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image p.support.toFinset rank ⟨x, by simp⟩
  have ham : a ∈ p.support := by simpa using ha
  let q := p.rotate a ham
  have hq : q.IsCycle := hp.rotate ham
  have hs (v : J) (hv : v ∈ q.support) : v ∈ p.support := by
    rw [← Walk.cons_tail_support] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ham
    · exact List.mem_of_mem_tail ((p.support_rotate a ham).mem_iff.mp hv)
  have h₁ := hs q.snd (q.getVert_mem_support 1)
  have h₂ := hs q.penultimate (q.getVert_mem_support (q.length - 1))
  exact hq.snd_ne_penultimate (hu a q.snd q.penultimate (q.adj_snd hq.not_nil)
    (q.adj_penultimate hq.not_nil).symm (hmax _ (by simpa using h₁))
      (hmax _ (by simpa using h₂)))

/-- Identifying the roots of arbitrarily many copies of a tree gives a tree. -/
theorem copiedTree_isTree {T : SimpleGraph I} (hT : T.IsTree) (r : I) :
    (copiedTree (C := C) T r).IsTree := by
  let S := copiedTree (C := C) T r
  have reach (x : BagIndex C I r) : S.Reachable none x := by
    cases x with
    | none => exact Reachable.refl _
    | some x =>
      rcases x with ⟨c, i⟩
      have h := (hT.connected r i.val).map (treeEmbedding T r c).toHom
      change S.Reachable (treeMap r c r) (treeMap r c i.val) at h
      simpa [treeMap, i.property] using h
  let rank (x : BagIndex C I r) := (CliqueTreeGroupSeparator.route hT r (treeForget r x)).length
  refine ⟨⟨fun x y => (reach x).symm.trans (reach y)⟩, ?_⟩
  apply acyclic_of_unique_lower S rank
  intro a b c hab hac hb hc
  have he : treeForget r b = treeForget r c := unique_lower_neighbor hT r
    ((treeForgetHom T r).map_adj hab) ((treeForgetHom T r).map_adj hac) hb hc
  cases b with
  | none =>
    cases c with
    | none => rfl
    | some c => exact (c.2.property (by simpa [treeForget] using he.symm)).elim
  | some b =>
    cases c with
    | none => exact (b.2.property (by simpa [treeForget] using he)).elim
    | some c =>
      have hval : b.2 = c.2 := Subtype.ext he
      have hlabel : b.1 = c.1 := by
        cases a with
        | none =>
          have hr : CliqueTreeGroupSeparator.route hT r r = (Walk.nil : T.Walk r r) :=
            (hT.existsUnique_path r r).unique
              (CliqueTreeGroupSeparator.route_path hT r r) Walk.IsPath.nil
          have hn : (CliqueTreeGroupSeparator.route hT r b.2.val).length = 0 := by
            apply Nat.eq_zero_of_le_zero
            simpa only [rank, treeForget, hr, Walk.length_nil] using hb
          exact (b.2.property (Walk.eq_of_length_eq_zero hn).symm).elim
        | some a => exact hab.1.symm.trans hac.1
      exact congrArg some (Prod.ext hlabel hval)

end RootedTrees
end SimpleGraph.PinnedWordCopy

namespace SimpleGraph.PinnedWordCopy

section Height
variable {I C : Type*} {T : SimpleGraph I}

/-- Root distances are unchanged by the common-root identification. -/
theorem copiedTree_root_distance (hT : T.IsTree) (r : I) (c : C) (i : I) :
    (copiedTree (C := C) T r).dist none (treeMap r c i) = T.dist r i := by
  let S := copiedTree (C := C) T r
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r i
    have h := S.dist_le (p.map (treeEmbedding T r c).toHom)
    rw [Walk.length_map] at h
    change S.dist (treeMap r c r) (treeMap r c i) ≤ p.length at h
    simpa only [hp, treeMap_root] using h
  · obtain ⟨p, hp⟩ := (copiedTree_isTree (C := C) hT r).connected.exists_walk_length_eq_dist
      none (treeMap r c i)
    have h := T.dist_le (p.map (treeForgetHom T r))
    rw [Walk.length_map, hp] at h
    change T.dist r (treeForget r (treeMap r c i)) ≤ _ at h
    simpa only [treeForget_map] using h

/-- Every finite or infinite family of rooted copies obeys the original height bound. -/
theorem copiedTree_height (hT : T.IsTree) (r : I) {h : ℕ}
    (hh : ∀ i, T.dist r i ≤ h) (x : BagIndex C I r) :
    (copiedTree (C := C) T r).dist none x ≤ h := by
  cases x with
  | none => simp
  | some x =>
    rcases x with ⟨c, i⟩
    have he := copiedTree_root_distance hT r c i.val
    simpa only [treeMap, dif_neg i.property] using he.le.trans (hh i.val)

end Height

section CliqueBags
variable {I : Type*} {n : ℕ}

/-- The central bag contains all words; each other bag is the image of a template bag. -/
def copiedBag (K : I → Set (A ⊕ B)) (r : I) :
    BagIndex (Line A n) I r → Set (Vertex A B n)
  | none => Set.range Sum.inl
  | some (l, i) => copy l '' K i.val

theorem copy_mem_copiedBag (K : I → Set (A ⊕ B)) (r : I)
    (hr : K r = Set.range (Sum.inl : A → A ⊕ B))
    (l : Line A n) (i : I) (v : A ⊕ B) (hv : v ∈ K i) :
    copy l v ∈ copiedBag K r (treeMap r l i) := by
  by_cases hi : i = r
  · subst i
    rw [treeMap_root]
    rw [hr] at hv
    obtain ⟨a, rfl⟩ := hv
    exact ⟨lineWord l a, rfl⟩
  · change copy l v ∈ copiedBag K r (if h : i = r then none else some (l, ⟨i, h⟩))
    rw [dif_neg hi]
    exact ⟨v, hv, rfl⟩

private theorem occurrence_path {T : SimpleGraph (A ⊕ B)} {S : SimpleGraph I}
    {K : I → Set (A ⊕ B)} (hK : IsCliqueTree S T K) (r : I)
    (hr : K r = Set.range (Sum.inl : A → A ⊕ B))
    (l : Line A n) (v : A ⊕ B) {i j : I} (hi : v ∈ K i) (hj : v ∈ K j) :
    ∃ p : (copiedTree S r).Walk (treeMap r l i) (treeMap r l j),
      ∀ c ∈ p.support, copy l v ∈ copiedBag K r c := by
  obtain ⟨p, hp⟩ := (hK.isTree.existsUnique_path i j).exists
  refine ⟨p.map (treeEmbedding S r l).toHom, ?_⟩
  intro c hc
  change c ∈ ((p.map (treeEmbedding S r l).toHom).support) at hc
  rw [Walk.support_map] at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact copy_mem_copiedBag K r hr l d v (hK.running p hp v hi hj d hd)

private theorem word_occurrence_root_path {T : SimpleGraph (A ⊕ B)} {S : SimpleGraph I}
    {K : I → Set (A ⊕ B)} (hK : IsCliqueTree S T K) (r : I)
    (hr : K r = Set.range (Sum.inl : A → A ⊕ B)) (w : Word A (n + 1))
    {i : BagIndex (Line A n) I r} (hi : Sum.inl w ∈ copiedBag K r i) :
    ∃ p : (copiedTree S r).Walk i none,
      ∀ c ∈ p.support, Sum.inl w ∈ copiedBag K r c := by
  cases i with
  | none =>
    refine ⟨Walk.nil, ?_⟩
    intro c hc
    have he : c = none := by simpa using hc
    subst c
    exact hi
  | some i =>
    rcases i with ⟨l, i⟩
    obtain ⟨v, hv, he⟩ := hi
    cases v with
    | inr b => cases he
    | inl a =>
      have hw : lineWord l a = w := Sum.inl.inj he
      have ha : Sum.inl a ∈ K r := by rw [hr]; exact ⟨a, rfl⟩
      obtain ⟨p, hp⟩ := occurrence_path hK r hr l (.inl a) hv ha
      have hi : treeMap r l i.val = some (l, i) := by
        simp only [treeMap, dite_eq_right i.property]
      refine ⟨p.copy hi (treeMap_root r l), ?_⟩
      intro c hc
      rw [Walk.support_copy] at hc
      simpa only [copy, hw] using hp c hc

/-- Coordinate-line copying preserves a rooted clique tree of any height. -/
theorem copied_cliqueTree {T : SimpleGraph (A ⊕ B)} {S : SimpleGraph I}
    {K : I → Set (A ⊕ B)} (hK : IsCliqueTree S T K) (r : I)
    (hr : K r = Set.range (Sum.inl : A → A ⊕ B)) :
    IsCliqueTree (copiedTree S r) (graph (n := n) T) (copiedBag K r) := by
  have hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)) := by
    rw [← hr]; exact hK.clique r
  have htree := copiedTree_isTree (C := Line A n) hK.isTree r
  refine ⟨htree, ?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨l, i⟩)
    · intro x hx y hy hne
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact fun he => hne (congrArg Sum.inl he)
    · rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ hne
      exact (copy_adj_iff T hS l u v).mpr
        (hK.clique i.val hu hv (fun he => hne (congrArg (copy l) he)))
  · rintro (w | ⟨l, b⟩)
    · exact ⟨none, w, rfl⟩
    · obtain ⟨i, hi⟩ := hK.cover (.inr b)
      exact ⟨treeMap r l i, copy_mem_copiedBag K r hr l i (.inr b) hi⟩
  · rintro (x | ⟨l, b⟩) (y | ⟨m, c⟩) h
    · exact ⟨none, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
    · obtain ⟨a, ha, he⟩ := h
      obtain ⟨i, hi, hj⟩ := hK.edge _ _ he
      refine ⟨treeMap r m i, ?_, copy_mem_copiedBag K r hr m i (.inr c) hj⟩
      simpa only [copy, ha] using copy_mem_copiedBag K r hr m i (.inl a) hi
    · obtain ⟨a, ha, he⟩ := h
      obtain ⟨i, hi, hj⟩ := hK.edge _ _ he
      refine ⟨treeMap r l i, copy_mem_copiedBag K r hr l i (.inr b) hi, ?_⟩
      simpa only [copy, ha] using copy_mem_copiedBag K r hr l i (.inl a) hj
    · obtain ⟨rfl, he⟩ := h
      obtain ⟨i, hi, hj⟩ := hK.edge _ _ he
      exact ⟨treeMap r l i, copy_mem_copiedBag K r hr l i (.inr b) hi,
        copy_mem_copiedBag K r hr l i (.inr c) hj⟩
  · intro i j p hp x hi hj
    have settle (q : (copiedTree (C := Line A n) S r).Walk i j)
        (hq : ∀ c ∈ q.support, x ∈ copiedBag K r c) :
        ∀ c ∈ p.support, x ∈ copiedBag K r c := by
      have he : p = (q.toPath : (copiedTree S r).Walk i j) :=
        (htree.existsUnique_path i j).unique hp q.toPath.property
      rw [he]
      exact fun c hc => hq c (q.support_toPath_subset_support hc)
    cases x with
    | inl w =>
      obtain ⟨q, hq⟩ := word_occurrence_root_path hK r hr w hi
      obtain ⟨t, ht⟩ := word_occurrence_root_path hK r hr w hj
      apply settle (q.append t.reverse)
      intro c hc
      rcases (Walk.mem_support_append_iff q t.reverse).mp hc with hc | hc
      · exact hq c hc
      · exact ht c (by simpa only [Walk.support_reverse, List.mem_reverse] using hc)
    | inr x =>
      rcases x with ⟨l, b⟩
      cases i with
      | none => obtain ⟨w, he⟩ := hi; cases he
      | some i =>
        rcases i with ⟨m, i⟩
        obtain ⟨u, hu, heu⟩ := hi
        cases u with
        | inl a => cases heu
        | inr u =>
          have hm : m = l := congrArg Prod.fst (Sum.inr.inj heu)
          have hub : u = b := congrArg Prod.snd (Sum.inr.inj heu)
          subst m; subst u
          cases j with
          | none => obtain ⟨w, he⟩ := hj; cases he
          | some j =>
            rcases j with ⟨m, j⟩
            obtain ⟨v, hv, hev⟩ := hj
            cases v with
            | inl a => cases hev
            | inr v =>
              have hm : m = l := congrArg Prod.fst (Sum.inr.inj hev)
              have hvb : v = b := congrArg Prod.snd (Sum.inr.inj hev)
              subst m; subst v
              obtain ⟨q, hq⟩ : ∃ q : (copiedTree S r).Walk (some (l, i)) (some (l, j)),
                  ∀ c ∈ q.support, Sum.inr (l, b) ∈ copiedBag K r c := by
                obtain ⟨p, hp⟩ := occurrence_path hK r hr l (.inr b) hu hv
                have hi : treeMap r l i.val = some (l, i) := by
                  simp only [treeMap, dite_eq_right i.property]
                have hj : treeMap r l j.val = some (l, j) := by
                  simp only [treeMap, dite_eq_right j.property]
                refine ⟨p.copy hi hj, ?_⟩
                intro c hc
                rw [Walk.support_copy] at hc
                exact hp c hc
              exact settle q hq

end CliqueBags
end SimpleGraph.PinnedWordCopy

namespace SimpleGraph.PinnedWordCopy

section Elimination
variable {A B : Type*} {n : ℕ} {T : SimpleGraph (A ⊕ B)}

private def freshOrder (ord : (A ⊕ B) → ℕ) : Vertex A B n → ℕ
  | .inl _ => 0
  | .inr (_, b) => ord (.inr b)

/-- A template elimination order leaving the old clique last eliminates every
copied fresh part before the word core. -/
theorem copied_simplicial {ord : (A ⊕ B) → ℕ} (hord : T.IsPEO ord)
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (hlast : ∀ a b, ord (.inr b) < ord (.inl a))
    (U : Finset (Vertex A B n)) (hU : U.Nonempty) :
    ∃ z ∈ U, ∀ x ∈ U, ∀ y ∈ U, (graph T).Adj z x → (graph T).Adj z y →
      x ≠ y → (graph T).Adj x y := by
  let F := U.filter fun x => ∃ l b, x = Sum.inr (l, b)
  by_cases hF : F.Nonempty
  · obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image F (freshOrder ord) hF
    obtain ⟨l, b, rfl⟩ := (Finset.mem_filter.mp hz).2
    have hzU : Sum.inr (l, b) ∈ U := (Finset.mem_filter.mp hz).1
    refine ⟨Sum.inr (l, b), hzU, ?_⟩
    have later (u : A ⊕ B) (hu : copy l u ∈ U) (he : T.Adj (.inr b) u) :
        ord (.inr b) < ord u := by
      cases u with
      | inl a => exact hlast a b
      | inr c =>
        have hmem : (Sum.inr (l, c) : Vertex A B n) ∈ F :=
          Finset.mem_filter.mpr ⟨hu, ⟨l, c, rfl⟩⟩
        have hle := hmin _ hmem
        change ord (.inr b) ≤ ord (.inr c) at hle
        exact lt_of_le_of_ne hle (fun h => he.ne (hord.injective h))
    intro x hx y hy hzx hzy hxy
    obtain ⟨u, rfl, hu⟩ := fresh_neighbor T hzx
    obtain ⟨v, rfl, hv⟩ := fresh_neighbor T hzy
    exact (copy_adj_iff T hS l u v).mpr
      (hord.isClique_later (.inr b) ⟨later u hx hu, hu⟩ ⟨later v hy hv, hv⟩
        (fun he => hxy (congrArg (copy l) he)))
  · have core (x : Vertex A B n) (hx : x ∈ U) : ∃ w, x = Sum.inl w := by
      cases x with
      | inl w => exact ⟨w, rfl⟩
      | inr x =>
        rcases x with ⟨l, b⟩
        exact (hF ⟨.inr (l, b), Finset.mem_filter.mpr ⟨hx, l, b, rfl⟩⟩).elim
    obtain ⟨z, hz⟩ := hU
    refine ⟨z, hz, ?_⟩
    intro x hx y hy _ _ hxy
    obtain ⟨u, rfl⟩ := core x hx
    obtain ⟨v, rfl⟩ := core y hy
    exact fun he => hxy (congrArg Sum.inl he)

/-- A finite copied graph has a genuine perfect elimination order. -/
theorem copied_exists_isPEO [Finite A] [Finite B] {ord : (A ⊕ B) → ℕ}
    (hord : T.IsPEO ord) (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (hlast : ∀ a b, ord (.inr b) < ord (.inl a)) :
    ∃ order : Vertex A B n → ℕ, (graph T).IsPEO order :=
  exists_isPEO_of_simplicial_in_finset (copied_simplicial hord hS hlast)

/-- Finite coordinate-line copies of a pinned chordal elimination template are chordal. -/
theorem copied_isChordal [Finite A] [Finite B] {ord : (A ⊕ B) → ℕ}
    (hord : T.IsPEO ord) (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (hlast : ∀ a b, ord (.inr b) < ord (.inl a)) : (graph (n := n) T).IsChordal := by
  obtain ⟨order, horder⟩ := copied_exists_isPEO (n := n) hord hS hlast
  exact PinnedElimination.isChordal_of_isPEO horder

end Elimination
end SimpleGraph.PinnedWordCopy

namespace SimpleGraph

section RelativeSimplicial

variable {V : Type*} [Finite V] {G : SimpleGraph V}

private def SimplicialIn (G : SimpleGraph V) (U : Finset V) (v : V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

private theorem nonadjacent_simplicial_in (hG : G.IsChordal) (U : Finset V)
    (hU : ¬ G.IsClique (U : Set V)) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ¬ G.Adj x y ∧
      SimplicialIn G U x ∧ SimplicialIn G U y := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hn : U.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      subst U
      simp at hU
    obtain ⟨z, hz, hsim⟩ := hG.exists_simplicial_in_finset U hn
    let S := U.erase z
    have hS : S ⊂ U := Finset.erase_ssubset hz
    have hin (v : V) (hv : v ∈ S) : v ∈ U := Finset.mem_of_mem_erase hv
    have hne (v : V) (hv : v ∈ S) : v ≠ z := Finset.ne_of_mem_erase hv
    have lift (v : V) (hva : ¬ G.Adj z v) (hv : SimplicialIn G S v) :
        SimplicialIn G U v := by
      intro a ha b hb hva' hvb' hab
      have hza : a ≠ z := fun he => hva (he ▸ hva'.symm)
      have hzb : b ≠ z := fun he => hva (he ▸ hvb'.symm)
      exact hv a (Finset.mem_erase.mpr ⟨hza, ha⟩) b (Finset.mem_erase.mpr ⟨hzb, hb⟩)
        hva' hvb' hab
    by_cases hcl : G.IsClique (S : Set V)
    · have he : ∃ v ∈ S, ¬ G.Adj z v := by
        by_contra he
        push Not at he
        apply hU
        intro a ha b hb hab
        by_cases hza : a = z
        · subst a
          exact he b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
        by_cases hzb : b = z
        · subst b
          exact (he a (Finset.mem_erase.mpr ⟨hza, ha⟩)).symm
        exact hcl (Finset.mem_erase.mpr ⟨hza, ha⟩) (Finset.mem_erase.mpr ⟨hzb, hb⟩) hab
      obtain ⟨v, hv, hva⟩ := he
      exact ⟨z, hz, v, hin v hv, (hne v hv).symm, hva, hsim,
        lift v hva fun _ ha _ hb _ _ hab => hcl ha hb hab⟩
    · obtain ⟨x, hx, y, hy, hxy, hnd, hsx, hsy⟩ := ih S hS hcl
      by_cases ha : G.Adj z x
      · have hb : ¬ G.Adj z y := fun hb => hnd (hsim x (hin x hx) y (hin y hy) ha hb hxy)
        exact ⟨z, hz, y, hin y hy, (hne y hy).symm, hb, hsim, lift y hb hsy⟩
      · exact ⟨z, hz, x, hin x hx, (hne x hx).symm, ha, hsim, lift x ha hsx⟩

private theorem simplicial_in_outside_clique (hG : G.IsChordal) (U : Finset V)
    (S : Set V) (hS : G.IsClique S) (h : ∃ v ∈ U, v ∉ S) :
    ∃ v ∈ U, v ∉ S ∧ SimplicialIn G U v := by
  by_cases hU : G.IsClique (U : Set V)
  · obtain ⟨v, hv, hvs⟩ := h
    exact ⟨v, hv, hvs, fun _ hx _ hy _ _ hxy => hU hx hy hxy⟩
  · obtain ⟨x, hx, y, hy, hxy, hne, hsx, hsy⟩ := nonadjacent_simplicial_in hG U hU
    by_cases hxs : x ∈ S
    · exact ⟨y, hy, fun hys => hne (hS hxs hys hxy), hsy⟩
    · exact ⟨x, hx, hxs, hsx⟩

end RelativeSimplicial

namespace PinnedWordCopy

variable {A B : Type*} [Finite A] [Finite B] {n : ℕ}
    {T : SimpleGraph (A ⊕ B)}

/-- Every finite chordal template with a pinned clique gives a chordal copied
graph. In any remaining vertex set, one can eliminate a fresh vertex as long
as some copy still contains a fresh vertex. -/
theorem isChordal_graph (hT : T.IsChordal)
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B))) :
    (graph (n := n) T).IsChordal := by
  classical
  suffices ∃ order : Vertex A B n → ℕ, (graph (n := n) T).IsPEO order by
    obtain ⟨_, horder⟩ := this
    exact PinnedElimination.isChordal_of_isPEO horder
  apply exists_isPEO_of_simplicial_in_finset
  intro U hU
  by_cases hnew : ∃ (l : Line A n) (b : B), Sum.inr (l, b) ∈ U
  · obtain ⟨l, b, hb⟩ := hnew
    letI := Fintype.ofFinite (A ⊕ B)
    let V' : Finset (A ⊕ B) := Finset.univ.filter (fun v => copy l v ∈ U)
    have hp (v : A ⊕ B) : v ∈ V' ↔ copy l v ∈ U := by simp [V']
    have hv : ∃ v ∈ V', v ∉ Set.range (Sum.inl : A → A ⊕ B) := by
      exact ⟨Sum.inr b, (hp _).mpr hb, by simp⟩
    obtain ⟨z, hz, hzo, hs⟩ := simplicial_in_outside_clique hT V' _ hS hv
    cases z with
    | inl a => exact (hzo ⟨a, rfl⟩).elim
    | inr c =>
      refine ⟨copy l (Sum.inr c), (hp _).mp hz, ?_⟩
      intro x hx y hy hzx hzy hxy
      obtain ⟨u, rfl, hu⟩ := fresh_neighbor T hzx
      obtain ⟨v, rfl, hval⟩ := fresh_neighbor T hzy
      exact (copy_adj_iff T hS l u v).mpr
        (hs u ((hp u).mpr hx) v ((hp v).mpr hy) hu hval
          (fun e => hxy (congrArg (copy l) e)))
  · have hcore (x : Vertex A B n) (hx : x ∈ U) : ∃ w, x = Sum.inl w := by
      cases x with
      | inl w => exact ⟨w, rfl⟩
      | inr p => exact (hnew ⟨p.1, p.2, hx⟩).elim
    obtain ⟨z, hz⟩ := hU
    refine ⟨z, hz, fun x hx y hy _ _ hxy => ?_⟩
    obtain ⟨u, rfl⟩ := hcore x hx
    obtain ⟨v, rfl⟩ := hcore y hy
    exact fun e => hxy (congrArg Sum.inl e)

end PinnedWordCopy

end SimpleGraph
