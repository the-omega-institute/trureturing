/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/PrefixTree
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/HigherForcing.forces_eleven_of_trees; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Upper.forces_eleven
   digest: Check a tree of normalized extensions using full suffix coverage. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Replay
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.SuffixBitset
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.HostExtension

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

open YoshidaCycleProbe YoshidaTen
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaSeven.ChainWitness YoshidaChainProjection

private theorem append_old {n host s i : Nat} (hi : i < edgeWidth n) :
    (appendMask (edgeWidth n) host s).testBit i = host.testBit i := by
  simp [appendMask, Nat.testBit_or, Nat.not_le_of_lt hi]

private theorem append_new {n host s i : Nat} (hhost : host < 2 ^ edgeWidth n) :
    (appendMask (edgeWidth n) host s).testBit (edgeWidth n + i) = s.testBit i := by
  have h : host.testBit (edgeWidth n + i) = false :=
    Nat.testBit_lt_two_pow (hhost.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [appendMask, Nat.testBit_or, h]

/-- The fit verified at an anchor transfers to its entire incident cube. -/
theorem fits_sibling {p : Pattern} {n host anchor s : Nat}
    (hhost : host < 2 ^ edgeWidth n) (ha : anchor < 2 ^ n)
    (fit : p.fits (appendMask (edgeWidth n) host anchor) = true)
    (inCube : (cube (p.edges >>> edgeWidth n) (p.red >>> edgeWidth n) n).testBit s = true) :
    p.fits (appendMask (edgeWidth n) host s) = true := by
  obtain ⟨hs, hagree⟩ := (cube_bit _ _ _ _).mp inCube
  have fitEq : appendMask (edgeWidth n) host anchor &&& p.edges = p.red :=
    beq_iff_eq.mp fit
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  have fitBit := congrArg (fun k : Nat => k.testBit i) fitEq
  rw [Nat.testBit_and] at fitBit ⊢
  cases occ : p.edges.testBit i with
  | false => simpa only [occ, Bool.and_false] using fitBit
  | true =>
    simp only [occ, Bool.and_true] at fitBit
    rw [Bool.and_true]
    by_cases hi : i < edgeWidth n
    · rw [append_old hi] at fitBit ⊢
      exact fitBit
    · let k := i - edgeWidth n
      have hk : edgeWidth n + k = i := by dsimp [k]; omega
      rw [← hk, append_new hhost]
      by_cases hkn : k < n
      · have hset : (p.edges >>> edgeWidth n).testBit k = true := by simpa [hk] using occ
        simpa only [Nat.testBit_shiftRight] using hagree k hkn hset
      · have hnone : ∀ x < 2 ^ n, x.testBit k = false :=
          fun x hx => Nat.testBit_lt_two_pow
            (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hnone s hs]
        rw [← hk, append_new hhost, hnone anchor ha] at fitBit
        simpa only [hk] using fitBit

/-- Each record must be the least outstanding suffix. A branch donates its
singleton, while a witness donates its incident cube. -/
def checkChildren {α : Type} (n : Nat) (check : Nat → α → Bool)
    (donation : Nat → α → Nat) : Nat → List (Nat × α) → Bool
  | remaining, [] => remaining == 0
  | remaining, (anchor, child) :: rest =>
    (anchor < 2 ^ n : Bool) && remaining.testBit anchor &&
    (remaining % 2 ^ anchor == 0) && check anchor child &&
    (donation anchor child).testBit anchor &&
    checkChildren n check donation (remove remaining (donation anchor child)) rest

theorem checkChildren_sound {α : Type} {n : Nat} {check : Nat → α → Bool}
    {donation : Nat → α → Nat} {children : List (Nat × α)} {remaining : Nat}
    (checked : checkChildren n check donation remaining children = true)
    {s : Nat} (outstanding : remaining.testBit s = true) :
    ∃ anchor child, (anchor, child) ∈ children ∧ anchor < 2 ^ n ∧
      check anchor child = true ∧ (donation anchor child).testBit s = true := by
  induction children generalizing remaining with
  | nil =>
    have hz : remaining = 0 := beq_iff_eq.mp checked
    simp [hz] at outstanding
  | cons record rest ih =>
    obtain ⟨anchor, child⟩ := record
    simp only [checkChildren, Bool.and_eq_true, decide_eq_true_eq] at checked
    by_cases h : (donation anchor child).testBit s = true
    · exact ⟨anchor, child, by simp, checked.1.1.1.1.1, checked.1.1.2, h⟩
    · have still : (remove remaining (donation anchor child)).testBit s = true := by
        simp [remove_bit, outstanding, h]
      obtain ⟨a, c, hmem, ha, hc, hdon⟩ := ih checked.2 still
      exact ⟨a, c, by simp [hmem], ha, hc, hdon⟩

inductive Layer (Child : Type)
  | leaf (patternId : Nat)
  | branch (children : List (Nat × Child))

/-- The depth index allows early witnesses and rules out branching past the horizon. -/
def Tree : Nat → Type
  | 0 => Nat
  | d + 1 => Layer (Tree d)

def leaf {d : Nat} (id : Nat) : Tree d :=
  match d with
  | 0 => id
  | _ + 1 => Layer.leaf id

def branch {d : Nat} (children : List (Nat × Tree d)) : Tree (d + 1) :=
  Layer.branch children

def leafId : (d : Nat) → Tree d → Option Nat
  | 0, id => some id
  | _ + 1, .leaf id => some id
  | _ + 1, .branch _ => none

structure PatternTable where
  count : Nat → Nat
  read : Nat → Nat → Pattern

def checkPatternAt {t : Nat} (E : Edges t) (n : Nat) (p : Pattern) : Bool :=
  if h : n = 0 then false else
    letI : NeZero n := ⟨h⟩
    checkPattern E n p

def PatternsChecked {t : Nat} (E : Edges t) (table : PatternTable) : Prop :=
  ∀ n i, i < table.count n → checkPatternAt E n (table.read n i) = true

def checkLeaf (table : PatternTable) (n host id : Nat) : Bool :=
  (0 < id : Bool) && (id ≤ table.count n : Bool) &&
    (table.read n (id - 1)).fits host

private theorem leaf_sound {t : Nat} {E : Edges t} {table : PatternTable}
    {n host id : Nat} (patterns : PatternsChecked E table)
    (checked : checkLeaf table n host id = true) : HasWitness E n host := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at checked
  have hb : id - 1 < table.count n := by obtain ⟨⟨_, _⟩, _⟩ := checked; omega
  have valid := patterns n (id - 1) hb
  by_cases hn : n = 0
  · simp [checkPatternAt, hn] at valid
  · let : NeZero n := ⟨hn⟩
    simp only [checkPatternAt, dite_eq_right hn, checkPattern, Bool.and_eq_true] at valid
    exact ⟨_, Pattern.sound valid.1.1 checked.2⟩

def donation (table : PatternTable) (n d anchor : Nat) (child : Tree d) : Nat :=
  match leafId d child with
  | none => 2 ^ anchor
  | some id =>
    let p := table.read (n + 1) (id - 1)
    cube (p.edges >>> edgeWidth n) (p.red >>> edgeWidth n) n

def checkTree (table : PatternTable) : (d : Nat) → (n host : Nat) → Tree d → Bool
  | 0, n, host, id => checkLeaf table n host id
  | _ + 1, n, host, .leaf id => checkLeaf table n host id
  | d + 1, n, host, .branch children =>
    checkChildren n (fun s => checkTree table d (n + 1) (appendMask (edgeWidth n) host s))
      (donation table n d) (domain n) children

private theorem checkTree_leaf {table : PatternTable} {d n host id : Nat} {tree : Tree d}
    (hleaf : leafId d tree = some id) :
    checkTree table d n host tree = checkLeaf table n host id := by
  cases d with
  | zero =>
    have h : (tree : Nat) = id := Option.some.inj hleaf
    change checkLeaf table n host tree = _
    rw [h]
  | succ d =>
    change Layer (Tree d) at tree
    cases tree with
    | leaf j =>
      have h : j = id := Option.some.inj hleaf
      change checkLeaf table n host j = _
      rw [h]
    | branch children => cases hleaf

/-- A checked tree covers all normalized extensions at the requested depth. -/
theorem checkTree_sound {t : Nat} {E : Edges t} (hne : ∀ i, (E i).1 ≠ (E i).2)
    {table : PatternTable} (patterns : PatternsChecked E table)
    {d n host : Nat} {tree : Tree d} (hhost : host < 2 ^ edgeWidth n)
    (checked : checkTree table d n host tree = true) :
    AllExtensions (HasWitness E) n host d := by
  induction d generalizing n host with
  | zero => exact leaf_sound patterns checked
  | succ d ih =>
    change Layer (Tree d) at tree
    cases tree with
    | leaf id =>
      exact witness_extensions hne (leaf_sound patterns checked) (d + 1)
    | branch children =>
      intro s hs
      have cover := checkChildren_sound checked ((domain_bit n s).mpr hs)
      obtain ⟨anchor, child, _, ha, hcheck, hd⟩ := cover
      cases kind : leafId d child with
      | none =>
        have eq : anchor = s := by
          simpa [donation, kind, Nat.testBit_two_pow] using hd
        subst anchor
        apply ih _ hcheck
        rw [edgeWidth_succ]
        exact append_width_bound hhost hs
      | some id =>
        have hc := (checkTree_leaf kind).symm.trans hcheck
        simp only [donation, kind] at hd
        simp only [checkLeaf, Bool.and_eq_true] at hc
        exact witness_extensions hne
          (leaf_sound patterns (show checkLeaf table (n + 1)
            (appendMask (edgeWidth n) host s) id = true from
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr hc.1, fits_sibling hhost ha hc.2 hd⟩)) d


set_option linter.style.longLine.maxLineLength 104

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
