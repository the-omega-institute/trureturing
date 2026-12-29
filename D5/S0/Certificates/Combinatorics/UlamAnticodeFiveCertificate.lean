/- GID: D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate
   generality: I
   mirror-B: D5/B/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchored_word_coverage; instance=D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.octets; result=D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.anchored_coverage
   digest: Packed certificate for the anchored search at size eighteen in trureturing #47924. -/

module

public import D5.S0.Certificates.Combinatorics.UlamAnticodeFive
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic

import Lean.Elab.Tactic.Omega

/-!
# trureturing #47924

The search covers every identity-containing clique of size at least 18 that
escapes all cylinders. The representative checks also test escape from each
radius-one ball. `Result` states the full classification on permutations.

The representative codes come from the finite probe for #47924, with orbit
counts checked by an independent ordered-extension replay. The packed tree is
the verifier input. The replay is external evidence and supplies no Lean proof.

    packed tree -> decoder -> include/exclude checker -> anchored coverage
    representative codes -> finite admissibility and separation checks

The tree covers all completions directly. A size or coloring cut uses a strict
bound below 18. A container cut requires one cylinder containing the entire
support R ∪ P, including every surviving candidate.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S0.Certificates.Combinatorics.UlamAnticodeFiveCertificate

open Finset
open UlamAnticodeFive (Word HasCommonSubsequence)

section Search

variable {V : Type} [DecidableEq V]

def Clique (adj : V → V → Bool) (F : Finset V) : Prop :=
  ∀ u ∈ F, ∀ v ∈ F, u ≠ v → adj u v = true

inductive Certificate (V : Type) where
  | split (v : V) (includeBranch excludeBranch : Certificate V)
  | small
  | color
  | container (index : Nat)
  | covered (index : Nat)

def cover : List (List V) → Finset V
  | [] => ∅
  | block :: rest => block.toFinset ∪ cover rest

def independent (adj : V → V → Bool) (block : List V) : Bool :=
  block.all fun u => block.all fun v => decide (u = v) || !(adj u v)

private theorem color_bound (adj : V → V → Bool) (blocks : List (List V))
    {S : Finset V} (hS : Clique adj S) (hCover : S ⊆ cover blocks)
    (hBlocks : blocks.all (independent adj) = true) :
    S.card ≤ blocks.length := by
  induction blocks generalizing S with
  | nil =>
    simpa [cover] using Finset.card_le_card hCover
  | cons block rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, independent] at hBlocks
    have hOne : (S ∩ block.toFinset).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      by_cases hne : u = v
      · exact hne
      · have hu' := Finset.mem_inter.mp hu
        have hv' := Finset.mem_inter.mp hv
        have huCheck := List.all_eq_true.mp hBlocks.1 u (List.mem_toFinset.mp hu'.2)
        have hvCheck := List.all_eq_true.mp huCheck v (List.mem_toFinset.mp hv'.2)
        simp [hne, hS u hu'.1 v hv'.1 hne] at hvCheck
    have hRest : S \ block.toFinset ⊆ cover rest := by
      intro u hu
      have hu' := Finset.mem_sdiff.mp hu
      rcases Finset.mem_union.mp (hCover hu'.1) with h | h
      · exact (hu'.2 h).elim
      · exact h
    have hRestClique : Clique adj (S \ block.toFinset) := by
      intro u hu v hv hne
      exact hS u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hne
    have hRestCard := ih hRestClique hRest hBlocks.2
    have hSplit : S ⊆ (S ∩ block.toFinset) ∪ (S \ block.toFinset) := by
      intro u hu
      by_cases h : u ∈ block.toFinset
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hu, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu, h⟩))
    have hCard := (Finset.card_le_card hSplit).trans (Finset.card_union_le _ _)
    simp only [List.length_cons]
    omega

def atCheck (xs : List (Finset V)) (i : Nat) (test : Finset V → Bool) : Bool :=
  match xs[i]? with
  | none => false
  | some C => test C

omit [DecidableEq V] in
private theorem atCheck_sound {xs : List (Finset V)} {i : Nat} {test : Finset V → Bool}
    (h : atCheck xs i test = true) : ∃ C ∈ xs, test C = true := by
  cases hi : xs[i]? with
  | none => simp [atCheck, hi] at h
  | some C =>
    obtain ⟨bound, hget⟩ := List.getElem?_eq_some_iff.mp hi
    have hmem : C ∈ xs := hget ▸ List.getElem_mem bound
    exact ⟨C, hmem, by simpa [atCheck, hi] using h⟩

def includeCandidates (adj : V → V → Bool) (P : Finset V) (v : V) : Finset V :=
  (P.erase v).filter fun u => adj v u = true

/-- The checker derives both children from the current state. The supplied
painting algorithm can be arbitrary because the color leaf checks its output. -/
def check (adj : V → V → Bool) (paint : Finset V → List (List V))
    (containers targets : List (Finset V)) : Certificate V → Finset V → Finset V → Bool
  | .split v yes no, R, P =>
    decide (v ∈ P) &&
      (check adj paint containers targets yes (insert v R) (includeCandidates adj P v) &&
        check adj paint containers targets no R (P.erase v))
  | .small, R, P => decide (R.card + P.card < 18)
  | .color, R, P =>
    let blocks := paint P
    decide (R.card + blocks.length < 18) &&
      (decide (P ⊆ cover blocks) && blocks.all (independent adj))
  | .container i, R, P => atCheck containers i fun C => decide (R ∪ P ⊆ C)
  | .covered i, R, P => atCheck targets i fun T => decide (T.card = 18 ∧ R ∪ P ⊆ T)

/-- Every relevant completion contains R and lies in its support R ∪ P. -/
theorem check_sound (adj : V → V → Bool) (paint : Finset V → List (List V))
    (containers targets : List (Finset V)) (tree : Certificate V) {R P F : Finset V}
    (h : check adj paint containers targets tree R P = true)
    (hR : R ⊆ F) (hF : F ⊆ R ∪ P) (hClique : Clique adj F)
    (hOutside : ∀ C ∈ containers, ¬ F ⊆ C) (hLarge : 18 ≤ F.card) :
    F.card = 18 ∧ F ∈ targets := by
  induction tree generalizing R P with
  | split v yes no ihYes ihNo =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hv : v ∈ F
    · apply ihYes h.2.1
      · intro u hu
        rcases Finset.mem_insert.mp hu with huv | hu
        · exact huv.symm ▸ hv
        · exact hR hu
      · intro u hu
        by_cases huv : u = v
        · subst u
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
        · rcases Finset.mem_union.mp (hF hu) with huR | huP
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert.mpr (Or.inr huR)))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨huv, huP⟩, hClique v hv u hu (Ne.symm huv)⟩))
    · apply ihNo h.2.2 hR
      intro u hu
      rcases Finset.mem_union.mp (hF hu) with huR | huP
      · exact Finset.mem_union.mpr (Or.inl huR)
      · have huv : u ≠ v := fun e => hv (e ▸ hu)
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨huv, huP⟩))
  | small =>
    have hSmall : R.card + P.card < 18 := by
      simpa only [check, decide_eq_true_eq] using h
    have hCard := (Finset.card_le_card hF).trans (Finset.card_union_le _ _)
    omega
  | color =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    have hExtra : F \ R ⊆ P := by
      intro u hu
      have hu' := Finset.mem_sdiff.mp hu
      exact (Finset.mem_union.mp (hF hu'.1)).resolve_left hu'.2
    have hExtraClique : Clique adj (F \ R) := by
      intro u hu v hv hne
      exact hClique u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hne
    have hExtraCard := color_bound adj (paint P) hExtraClique (hExtra.trans h.2.1) h.2.2
    have hSplit : F ⊆ R ∪ (F \ R) := by
      intro u hu
      by_cases hmem : u ∈ R
      · exact Finset.mem_union.mpr (Or.inl hmem)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu, hmem⟩))
    have hCard := (Finset.card_le_card hSplit).trans (Finset.card_union_le _ _)
    have hSmall := h.1
    omega
  | container i =>
    obtain ⟨C, hC, hCovered⟩ := atCheck_sound (xs := containers) (i := i)
      (test := fun C => decide (R ∪ P ⊆ C)) h
    exact (hOutside C hC (hF.trans (of_decide_eq_true hCovered))).elim
  | covered i =>
    obtain ⟨T, hT, hCovered⟩ := atCheck_sound (xs := targets) (i := i)
      (test := fun T => decide (T.card = 18 ∧ R ∪ P ⊆ T)) h
    have ht : T.card = 18 ∧ R ∪ P ⊆ T := of_decide_eq_true hCovered
    have hSub := hF.trans ht.2
    have hEq : F = T := Finset.eq_of_subset_of_card_le hSub (ht.1.symm ▸ hLarge)
    subst F
    exact ⟨ht.1, hT⟩

end Search

abbrev Symbol := Fin 5
abbrev Vertex := Fin 120
abbrev Permutation := Equiv.Perm Symbol
abbrev Family := Finset Permutation

def word (p : Permutation) : Word := List.ofFn fun i => p i

def common (k : Nat) (a b : Word) : Prop :=
  ∃ s : Word, s.length = k ∧ s.Sublist a ∧ s.Sublist b

theorem common_iff_hasCommonSubsequence (k : Nat) (a b : Word) :
    common k a b ↔ HasCommonSubsequence k a b := by
  simp only [common, HasCommonSubsequence, List.mem_sublistsLen]
  constructor
  · rintro ⟨s, hk, ha, hb⟩
    exact ⟨s, ⟨ha, hk⟩, hb, hk⟩
  · rintro ⟨s, ⟨ha, hk⟩, hb, _⟩
    exact ⟨s, hk, ha, hb⟩

def shared (k : Nat) (a b : Word) : Bool :=
  (a.sublistsLen k).any fun s => (b.sublistsLen k).contains s

theorem shared_iff (k : Nat) (a b : Word) : shared k a b = true ↔ common k a b := by
  rw [common_iff_hasCommonSubsequence]
  simp only [shared, HasCommonSubsequence, List.any_eq_true, List.contains_iff_mem]

/-- A common subsequence of length at least k has one of length k by taking a
prefix. Thus common 3 and common 4 are the exact Ulam thresholds 2 and 1. -/
def Admissible (F : Family) : Prop :=
  (∀ p ∈ F, ∀ q ∈ F, p ≠ q → common 3 (word p) (word q)) ∧
  (∀ t : List Symbol, t.length = 3 → ¬ ∀ p ∈ F, t.Sublist (word p)) ∧
  (∀ c : Permutation, ¬ ∀ p ∈ F, common 4 (word p) (word c))

def code (w : Word) : Nat :=
  w.foldl (fun n x => 10 * n + x.val + 1) 0

-- These are the three lexicographically chosen families in probe-solver.stdout.
def repCodes (i : Fin 3) : List Nat :=
  match i.val with
  | 0 =>
    [12345, 12354, 12435, 12453, 12534, 12543, 13245, 13254, 14235,
     14253, 15234, 15243, 31245, 31254, 41235, 41253, 51234, 51243]
  | 1 =>
    [12345, 12354, 12435, 12453, 12534, 13245, 13254, 13425, 13452,
     14235, 14253, 14325, 21345, 31245, 31425, 34125, 41235, 41325]
  | _ =>
    [12345, 12354, 12435, 12453, 13245, 13254, 13425, 13452, 14235,
     14253, 14325, 14352, 21345, 21435, 31245, 31425, 41235, 41325]

def representative (i : Fin 3) : Family :=
  Finset.univ.filter fun p => (repCodes i).contains (code (word p)) = true

def image (labels : Permutation) (rev : Bool) (F : Family) : Family :=
  F.image fun p => (if rev then Fin.revPerm.trans p else p).trans labels

def SameOrbit (F G : Family) : Prop :=
  ∃ (labels : Permutation) (rev : Bool), image labels rev F = G

/-- The exact target theorem, with a unique representative index for each maximizer. -/
def Result : Prop :=
  (∀ F : Family, Admissible F → F.card ≤ 18) ∧
  (∀ i : Fin 3, Admissible (representative i) ∧ (representative i).card = 18) ∧
  (∀ F : Family, Admissible F → F.card = 18 →
    ∃! i : Fin 3, SameOrbit F (representative i))

def permutationsFrom : Nat → List Symbol → List Word
  | 0, _ => [[]]
  | n + 1, unused =>
    unused.flatMap fun a => (permutationsFrom n (unused.erase a)).map (a :: ·)

def vertices : List Vertex := List.finRange 120

def words : Array Word :=
  (permutationsFrom 5 (List.finRange 5)).toArray

def vertexWord (v : Vertex) : Word :=
  words[v.val]?.getD []

/-- Finite representation obligation for lexicographic ranks and the semantic universe. -/
def WordBinding : Prop :=
  ∃ e : Vertex ≃ Permutation, ∀ v : Vertex, word (e v) = vertexWord v

def edge (u v : Vertex) : Bool :=
  decide (u ≠ v) && shared 3 (vertexWord u) (vertexWord v)

def cylinderCodes : List Nat := [123, 124, 125, 134, 135, 145, 234, 235, 245, 345]

def cylinders : List (Finset Vertex) :=
  cylinderCodes.map fun t =>
    Finset.univ.filter fun v => ((vertexWord v).sublistsLen 3).any (fun s => code s == t) = true

def actedCodes (i : Fin 3) (labels : Vertex) (rev : Bool) : List Nat :=
  (repCodes i).map fun n =>
    let xs := [4, 3, 2, 1, 0].map fun j =>
      let position := n / 10 ^ j % 10 - 1
      (vertexWord labels)[position]?.getD 0
    code (if rev then xs.reverse else xs)

def repVertices (i : Fin 3) : List Vertex :=
  vertices.filter fun v => (repCodes i).contains (code (vertexWord v))

-- Each entry identifies one size-18 family by representative, relabelling
-- (lexicographic rank) and reversal.
def actionsAtLeaves : List (Fin 3 × Vertex × Bool) := [
  (0, 0, false), (0, 6, false), (0, 30, false), (0, 84, true),
  (0, 108, true), (0, 114, true), (1, 0, false), (1, 1, false),
  (1, 2, false), (1, 3, false), (1, 4, false), (1, 6, false),
  (1, 7, false), (1, 8, false), (1, 10, false), (1, 12, false),
  (1, 14, false), (1, 18, false), (1, 24, false), (1, 30, false),
  (1, 32, false), (1, 36, false), (1, 38, false), (1, 60, false),
  (2, 0, false), (2, 1, false), (2, 24, false)
]

def targets : List (Finset Vertex) :=
  actionsAtLeaves.map fun (i, labels, rev) =>
    let codes := actedCodes i labels rev
    Finset.univ.filter fun v => codes.contains (code (vertexWord v)) = true

def greedyColors : Nat → List Vertex → List (List Vertex)
  | 0, _ | _, [] => []
  | n + 1, v :: vs =>
    let remaining := v :: vs
    let block := remaining.foldl (fun xs u =>
      if xs.all (fun a => !(edge a u)) then u :: xs else xs) []
    block :: greedyColors n (remaining.filter fun u => !(block.contains u))

def paint (P : Finset Vertex) : List (List Vertex) :=
  greedyColors 18 (vertices.filter fun v => decide (v ∈ P))

-- Preorder, include child then exclude child. Each page stores 32 octets in
-- little-endian order, with three octets in the final page.
def rawPages : Array Nat := #[
  0x27794b790f790a7910790b7963792879687966795a794c7929792d7915791141,
  0x40797804783d78427840786c5472837850794e79347942792379227969795179,
  0x4b794a7924794e793c7951794279687950792d7923793d797802783c783d6c79,
  0x10794c79407913796c7911297a782879257915790b7966792a79697963796279,
  0x2a7969795182782a791c06793f790479547949790d7905797904687961795a79,
  0x302726252421201e1b1a180278221f792c7923792d791c82782c782d791c0379,
  0x6379157969795a3f82785079227878787878787878787878787878789a503836,
  0x0e790c794e790d7949790779517927794279237922792d792c792a7928790b79,
  0x403e3d3c39383633323130201e0806784a791883784a09794883784821795079,
  0x5a793d79387978057901785a546c787878787878787878787878787878789b54,
  0x637b7822791f0279780264791e79367933793279117979032d7940793c793979,
  0x1413120a070605040301782a157966792c79687b782c786830791f7922796979,
  0x63793d79402d7b782a791c7878787878787878787878787878788e626034311c,
  0x787878788769686662602c2a1c19181514120401782279077828780d783e783c,
  0x792478287839783c78495179780778153e790d79627878787878787878787878,
  0x7878787878787878787878787878866968502c2726232221201f1e191801782a,
  0x267924795079057903793179387914794979783178037849157907793c793978,
  0x793c0b79790c783178077834780b3e7939793d7940238078287925791b792779,
  0x7828781c7869780a7831780778423879790278267850783834793c7979427934,
  0x4278787878787878787878787878787898504e482726252421201f1e1a191802,
  0x782878487802608078257848780212817860781278040c790a79057931790779,
  0x2a795a7942796179137969796879402779817828782548817828792502790480,
  0x7878787897504e36262421201f1e1a19180c0278301b79287839227905792c79,
  0x7901817854511f82784a7854790e785139817836793078787878787878787878,
  0x78787878787878789e504e383626252421201e1b1a19180278487930790c7954,
  0x4e4b4a4826241a19180f0e0c020178547920791e782178285178787878787878,
  0x06027848793082784803794a784b287878787878787878787878787878788850,
  0x79794b787878787878787878787878787878994e383626252421201e1b1a1918,
  0x25791479227962792c792a82782c782a7822784a786278402879697951795a39,
  0x78787878787889383633323021201e1a180908060302783e79267924790e1b79,
  0x2c794251797983214079780978037902347907790a7942787878787878787878,
  0x10795a7928794079647916791f79698178327828786978647840227968792a79,
  0x7925791f04795a794254797921796979647922796140797949790d794c792179,
  0x784c7805347978057849784b7834783d7825784c117c7820791e79117834784c,
  0x787878788c4a4832301a0e0d0c080706030201782478260f7825781f05794c79,
  0x1a0107790f794b7933793d7925791f7c78267924791a78787878787878787878,
  0x7809780d7807784978311c790b7915794c7934796379693e79797c784e782479,
  0x78787878787878787878787896504e383626252421201f1e1b1a191878067808,
  0x784c207950793d792479267938793c69797925794b79497931790d7907787878,
  0x667942792a796279685a797910794c795a79287925791e792180783478287825,
  0x030211790f790979287925794e794b794a79247950793c7963793d7933792179,
  0x7a781b7878787878787878787878787878788d64614c491b161312100d0c0504,
  0x60793c79337942793d2179791a79617910796379327916796479507926794c68,
  0x0f7963793379327964793c793d7938794b427979287904792a7966792c791279,
  0x0706050402010b7922791f7966792a792c7b782c782a0379782a097936791e79,
  0x3379632c7b78197878787878787878787878787878788b62603431191413120a,
  0x790c7904790d4a793379327922793d793c792863797949792679327950796479,
  0x787878787878787878787878787885624b191815140f0e0b0a09080706017811,
  0x287922795064797d7811780f790e627d78167910667d780d2a79647961794b78,
  0x327950793322797a78157809790860790b7932791a7933794e79667962792a79,
  0x03790d791f7936791e791b791a79247920794e7925794979612a792879796279,
  0x7878787878787878787878787878906260311c191514120b0a08070604010579,
  0x9260341c19151413120b0a090706040178187d0878616679367938627d783178,
  0x7903791879111c794b7b7811780f790e61787878787878787878787878787878,
  0x7878787878787878787878789d60343119151413120b0a070605040178097908,
  0x147910790e790a7911790f794c7934791b791a79257926792461796679787878,
  0x78787878787878787878787884604948313013120d0c07060504030201781679,
  0x1916151413120b0a070504017802780c7848783079181f7920791e6078787878,
  0x12790b793d7933791479151f797878787878787878787878787878789534311c,
  0x047916791525797931794c791c791279047934207979047934790a7916791379,
  0x4c791c79345079791e3d79791b79147934791c794c3879794c7934791c267979,
  0x0302784e01793c79247f117904791279197931791c79341e7979197916793179,
  0x4e7948787878787878787878787878787878934832301a18100f0e0d0c090806,
  0x1a180f0e0c0a0908070602017836783c03790579137949791b794c791c247f78,
  0x197934791c367e783c793679307878787878787878787878787878788f4a4830,
  0x78787878944a32301a18110f0e0d0c0908060302780a781407794e793c793179,
  0x781509794e794b794c793379343c7f784a7914790a7878787878787878787878,
  0x78787878787878787878787878788a4a483230180e0d0c08070604030201780b,
  0x0f0e0c0b090807060201781078160d7849791b794c791c4e7c78187915790b78,
  0x7934791c7e783279167910787878787878787878787878787878914a48321a18,
  0x7815790b32793331797f7816781379051a1b797e7816781379051a791b19794c,
  0x78117910790b790a7905790479167915791479137912794b79497933797c7816,
  0x78787878787878787878787878789c4a4832301a180f0e0d0c09080706030201,
  0x787878
]

def octets : List Nat :=
  (List.range 2339).map fun i => ((rawPages[i / 32]?.getD 0) >>> (8 * (i % 32))) % 256

def decode : Nat → List Nat → Option (Certificate Vertex × List Nat)
  | 0, _ | _, [] => none
  | n + 1, tag :: rest =>
    if h : tag < 120 then do
      let (yes, afterYes) ← decode n rest
      let (no, afterNo) ← decode n afterYes
      return (.split ⟨tag, h⟩ yes no, afterNo)
    else if tag = 120 then some (.small, rest)
    else if tag = 121 then some (.color, rest)
    else if tag < 132 then some (.container (tag - 122), rest)
    else if tag < 159 then some (.covered (tag - 132), rest)
    else none

def checkRaw : Bool :=
  match decode 78 octets with
  | some (tree, []) =>
    check edge paint cylinders targets tree {0} (Finset.univ.filter fun v => edge 0 v = true)
  | _ => false

def checkRepresentatives : Bool :=
  (List.finRange 3).all fun i =>
    let F := repVertices i
    let S := F.toFinset
    decide (S.card = 18 ∧ (0 : Vertex) ∈ S) &&
      (F.all (fun u => F.all (fun v => decide (u = v) || edge u v)) &&
        (cylinders.all (fun C => decide (¬ S ⊆ C)) &&
          vertices.all (fun c => !(F.all (fun v => shared 4 (vertexWord v) (vertexWord c))))))

def checkSeparation : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
    if i < j then
      vertices.all fun labels => [false, true].all fun rev =>
        decide ((actedCodes i labels rev).toFinset ≠ (repCodes j).toFinset)
    else true

/-- Acceptance of the payload format, full search, representatives and orbit separation. -/
def accepted : Bool :=
  decide (rawPages.size = 74 ∧ rawPages[73]?.getD (2 ^ 24) < 2 ^ 24) &&
    (rawPages.all (fun p => decide (p < 2 ^ 256)) &&
      (checkRaw && (checkRepresentatives && checkSeparation)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
-- Kernel reduction decodes the packed tree and checks all branches.
private theorem checkRaw_eq_true : checkRaw = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks all pairs, cylinders and ball centers for each representative.
private theorem checkRepresentatives_eq_true : checkRepresentatives = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction compares the representatives across all 240 actions per pair.
private theorem checkSeparation_eq_true : checkSeparation = true := by
  decide +kernel

/-- The fixed packed certificate and all representative checks pass in the kernel. -/
theorem accepted_eq_true : accepted = true := by
  have hFormat : decide (rawPages.size = 74 ∧ rawPages[73]?.getD (2 ^ 24) < 2 ^ 24) = true := by
    decide +kernel
  have hPages : rawPages.all (fun p => decide (p < 2 ^ 256)) = true := by
    rw [← Array.all_toList]
    decide +kernel
  simp only [accepted, hFormat, hPages, checkRaw_eq_true, checkRepresentatives_eq_true,
    checkSeparation_eq_true, Bool.and_self]

theorem anchored_coverage {F : Finset Vertex} (h : accepted = true)
    (hAnchor : (0 : Vertex) ∈ F) (hClique : Clique edge F)
    (hOutside : ∀ C ∈ cylinders, ¬ F ⊆ C) (hLarge : 18 ≤ F.card) :
    F.card = 18 ∧ F ∈ targets := by
  have hRaw : checkRaw = true := by
    simp only [accepted, Bool.and_eq_true] at h
    exact h.2.2.1
  unfold checkRaw at hRaw
  generalize decode 78 octets = decoded at hRaw
  cases decoded with
  | none => contradiction
  | some data =>
    obtain ⟨tree, remainder⟩ := data
    cases remainder with
    | cons b bs => contradiction
    | nil =>
      apply check_sound edge paint cylinders targets tree hRaw
          (Finset.singleton_subset_iff.mpr hAnchor) _ hClique hOutside hLarge
      intro v hv
      by_cases hZero : v = 0
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hZero))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hClique 0 hAnchor v hv (Ne.symm hZero)⟩))

/-!
## Classification interface

`anchored_coverage` gives exact cardinality and membership in `targets` for
any sufficiently large vertex clique containing rank zero and escaping the
ten cylinders. `checkRepresentatives` tests cardinality, the anchor, pair
compatibility, cylinder escape, and all 120 radius-one ball centers.
`checkSeparation` tests each increasing pair of representative indices
against all label permutations and both choices of reversal.

`WordBinding` specifies the rank-to-permutation correspondence needed to
transport these facts to `Result`. The transport must identify the anchor,
interpret the decimal codes and actions, and use relabelling to anchor an
arbitrary admissible family.
-/

end D5.S0.Certificates.Combinatorics.UlamAnticodeFiveCertificate
