/- GID: D5/S3/Observer/Budget/HussainMembershipDepth
   generality: G
   mirror-B: D5/B/S3/Observer/Budget/HussainMembershipDepth
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Observer/Budget/HussainMembershipDepth.claim; result=D5/S3/Observer/Budget/HussainMembershipDepth.result; claim=D5/S3/Observer/Budget/HussainMembershipDepth.claim
   digest: A finite binary subword-closed language separates the two membership depths. -/

/- result
   proof_shape: content
   escape_witness: The subword closure preserves the length-four slice, on which the
   partial-transcript adversary forces four queries and certificates require two.
   admission_basis: open-problem-resolution (#38754)
   Direct frozen dependencies in D5/S3/Observer/Budget/HussainRecognitionDepth:
   Compatible (sha256:89e5624b4e0a0c80fd363cfd6fc82708e9b74ba4b47ba4271d971c07000d5199)
   CompletePath (sha256:4d6b0f2c62e34c14d2af22fc9672d9478be9c41ccdd8fa0b596a76e21a82c6ce)
   DepthLE (sha256:7247f2093ce405ac400967126143e4143c2bf447804f8c6e135c2669905b6bf9)
   SourceTree (sha256:d552a27e595afd5a433be9f4b5f1475c7696540d5fab5cd827930824c8710115)
   SubwordClosed (sha256:6b66d5517e216daaa21db8dba7bec3a311bdfad05b14c7a3fe2ac3294fc2aaf7). -/

import D5.S3.Observer.Budget.HussainRecognitionDepth

/-!
Membership for Hussain, arXiv:2611.27454v1, §2 and §6(4).
The usual distinction between deterministic and certificate complexity is surveyed by
Buhrman and de Wolf, "Complexity measures and decision tree complexity: a survey",
Example 2 (the Boolean dual of this slice).
Here the Boolean example is realized as a slice of a scattered-subword-closed language.
-/

set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Budget.HussainMembershipDepth
open D5.S3.Observer.Budget.HussainRecognitionDepth
open scoped List

universe u v

/-- Definitions 5 and 7 restricted to a set of possible inputs. The labels are Booleans. -/
def SolvesOn {A : Type u} {Q : Type v} (readout : Q → (Q → A) → A)
    (f : (Q → A) → Bool) (possible : Set (Q → A)) (tree : SourceTree A Q Bool) : Prop :=
  (∀ w ∈ possible, ∃ path label, CompletePath tree path label ∧ Compatible readout w path) ∧
  ∀ w ∈ possible, ∀ path label,
    CompletePath tree path label → Compatible readout w path → label = f w

/-- Definition 4's unique unlabelled root edge is implicit, as in the frozen Q3 model. -/
def DeterministicAtDepth {A : Type u} {n : Nat} (f : (Fin n → A) → Bool) (d : Nat) : Prop :=
  ∃ tree : SourceTree A (Fin n) Bool,
    DepthLE tree d ∧ SolvesOn (fun i w => w i) f Set.univ tree

/-- A subtree below an arbitrary root edge. Branches are indexed separately from their
letters, allowing several branches with the same letter. The successor count is nonzero. -/
inductive ArbitraryBranch (A : Type u) (Q : Type v)
  | terminal (label : Bool)
  | query (coordinate : Q) (extra : Nat) (letter : Fin (extra + 1) → A)
      (next : Fin (extra + 1) → ArbitraryBranch A Q)

/-- A complete path below the root edge. -/
inductive ArbitraryPath {A : Type u} {Q : Type v} :
    ArbitraryBranch A Q → List (Q × A) → Bool → Prop
  | terminal (label : Bool) : ArbitraryPath (.terminal label) [] label
  | step {i : Q} {extra : Nat} {letter : Fin (extra + 1) → A}
      {next : Fin (extra + 1) → ArbitraryBranch A Q} {path : List (Q × A)}
      {label : Bool} (branch : Fin (extra + 1)) (tail : ArbitraryPath (next branch) path label) :
      ArbitraryPath (.query i extra letter next) ((i, letter branch) :: path) label

/-- Definitions 3, 5, 7 and 8, with one subtree per unlabelled root edge. -/
def ArbitraryAtDepth {A : Type u} {n : Nat} (f : (Fin n → A) → Bool) (d : Nat) : Prop :=
  ∃ (roots : Nat) (tree : Fin roots → ArbitraryBranch A (Fin n)),
    (∀ root path label, ArbitraryPath (tree root) path label → path.length ≤ d) ∧
    (∀ w : (Fin n → A), ∃ root path label,
      ArbitraryPath (tree root) path label ∧ Compatible (fun i w => w i) w path) ∧
    ∀ (w : (Fin n → A)) root path label, ArbitraryPath (tree root) path label →
      Compatible (fun i w => w i) w path → label = f w

/-- A membership certificate for a word of either label. -/
def Certificate {A : Type u} {n : Nat} (f : (Fin n → A) → Bool)
    (w : (Fin n → A)) (coords : Finset (Fin n)) : Prop :=
  ∀ v : (Fin n → A), (∀ i ∈ coords, v i = w i) → f v = f w

private def pathBranch {A : Type u} {Q : Type v} :
    List (Q × A) → Bool → ArbitraryBranch A Q
  | [], label => .terminal label
  | (i, a) :: tail, label => .query i 0 (fun _ => a) (fun _ => pathBranch tail label)

private theorem pathBranch_paths {A : Type u} {Q : Type v}
    (edges : List (Q × A)) (label : Bool) :
    ArbitraryPath (pathBranch edges label) edges label ∧
    ∀ path output, ArbitraryPath (pathBranch edges label) path output →
      path = edges ∧ output = label := by
  induction edges with
  | nil =>
    refine ⟨.terminal label, ?_⟩
    intro path output complete
    cases complete
    exact ⟨rfl, rfl⟩
  | cons head tail ih =>
    obtain ⟨i, a⟩ := head
    refine ⟨.step 0 ih.1, ?_⟩
    intro path output complete
    cases complete with
    | step branch rest =>
      obtain ⟨rfl, rfl⟩ := ih.2 _ _ rest
      exact ⟨rfl, rfl⟩

/-- Membership case of Hussain's Proposition 1 in its bounded form. -/
private theorem arbitraryAtDepth_iff_certificates {A : Type u} [Finite A] {n d : Nat}
    (f : (Fin n → A) → Bool) :
    ArbitraryAtDepth f d ↔
      ∀ w, ∃ coords : Finset (Fin n), coords.card ≤ d ∧ Certificate f w coords := by
  classical
  constructor
  · rintro ⟨roots, tree, bound, covers, sound⟩ w
    obtain ⟨root, path, label, complete, agrees⟩ := covers w
    let coords := (path.map Prod.fst).toFinset
    refine ⟨coords, ?_, ?_⟩
    · have card := List.toFinset_card_le (path.map Prod.fst)
      rw [List.length_map] at card
      exact card.trans (bound root path label complete)
    · intro v same
      have compatible : Compatible (fun i w => w i) v path := by
        intro edge mem
        exact (same edge.1 (List.mem_toFinset.mpr (List.mem_map_of_mem mem))).trans
          (agrees edge mem)
      exact (sound v root path label complete compatible).symm.trans
        (sound w root path label complete agrees)
  · intro certificates
    choose coords small force using certificates
    let := Fintype.ofFinite A
    let code := Fintype.equivFin (Fin n → A)
    let edges (w : (Fin n → A)) : List (Fin n × A) :=
      (coords w).toList.map fun i => (i, w i)
    refine ⟨Fintype.card (Fin n → A),
      fun r => pathBranch (edges (code.symm r)) (f (code.symm r)), ?_, ?_, ?_⟩
    · intro r path label complete
      rw [((pathBranch_paths _ _).2 _ _ complete).1]
      simpa only [edges, List.length_map, Finset.length_toList] using small (code.symm r)
    · intro w
      refine ⟨code w, edges w, f w, ?_, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using (pathBranch_paths (edges w) (f w)).1
      · intro edge mem
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
        rfl
    · intro w r path label complete compatible
      obtain ⟨rfl, rfl⟩ := (pathBranch_paths _ _).2 _ _ complete
      symm
      apply force (code.symm r)
      intro i mem
      exact compatible (i, code.symm r i) (List.mem_map_of_mem (Finset.mem_toList.mpr mem))

private def readAll {A : Type u} [Nonempty A] {Q : Type v} :
    {m : Nat} → (Fin m → Q) → ((Fin m → A) → Bool) → SourceTree A Q Bool
  | 0, _, output => .terminal (output Fin.elim0)
  | m + 1, queries, output =>
    .query (queries 0) Set.univ (by obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨a, Set.mem_univ _⟩)
      (fun a => readAll (m := m) (fun i => queries i.succ) (fun w => output (Fin.cons a.val w)))

private theorem readAll_correct {A : Type u} [Nonempty A] {Q : Type v}
    {m : Nat} (queries : Fin m → Q) (output : (Fin m → A) → Bool) :
    DepthLE (readAll queries output) m ∧
    SolvesOn (fun i w => w i) (fun w => output (fun i => w (queries i))) Set.univ
      (readAll queries output) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro path label complete
      cases complete
      exact Nat.le_refl 0
    · intro w _
      exact ⟨[], _, .terminal _, by simp [Compatible]⟩
    · intro w _ path label complete _
      cases complete
      congr 1
      funext i
      exact i.elim0
  | succ m ih =>
    have child (a : A) := ih (fun i : Fin m => queries i.succ) (fun w => output (Fin.cons a w))
    refine ⟨?_, ?_, ?_⟩
    · intro path label complete
      cases complete with
      | step a tail => exact Nat.succ_le_succ ((child a.val).1 tail)
    · intro w _
      obtain ⟨path, label, complete, compatible⟩ := (child (w (queries 0))).2.1 w (Set.mem_univ _)
      refine ⟨_, label, .step ⟨w (queries 0), Set.mem_univ _⟩ complete, ?_⟩
      intro edge mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact compatible edge mem
    · intro w _ path label complete compatible
      cases complete with
      | step a tail =>
        have head := compatible _ List.mem_cons_self
        have value := (child a.val).2.2 w (Set.mem_univ _) _ _ tail
          (fun edge mem => compatible edge (List.mem_cons_of_mem _ mem))
        rw [value]
        apply congrArg output
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact head.symm
        · rfl

private theorem deterministicAtDepth_length {A : Type u} {n : Nat}
    (f : (Fin n → A) → Bool) : DeterministicAtDepth f n := by
  cases isEmpty_or_nonempty A with
  | inr nonempty => exact ⟨readAll id f, readAll_correct id f⟩
  | inl empty =>
    cases n with
    | zero =>
      refine ⟨.terminal (f Fin.elim0), ?_, ?_, ?_⟩
      · intro path label complete
        cases complete
        exact Nat.le_refl 0
      · intro w _
        exact ⟨[], _, .terminal _, by simp [Compatible]⟩
      · intro w _ path label complete _
        cases complete
        exact congrArg f (funext fun i => i.elim0)
    | succ n =>
      refine ⟨.terminal false, ?_, ?_, ?_⟩
      · intro path label complete
        cases complete
        exact Nat.zero_le _
      · exact fun w _ => (empty.false (w 0)).elim
      · exact fun w _ => (empty.false (w 0)).elim

/-- The Boolean output required by source Definition 7 at every length-`n` input. -/
noncomputable def membership {A : Type u} {n : Nat} (L : Set (List A)) (w : (Fin n → A)) : Bool :=
  @decide (List.ofFn w ∈ L) (Classical.propDecidable _)

/-- The minimum deterministic-tree depth. The constant false tree gives zero for an empty slice. -/
noncomputable def deterministicMembershipDepth {A : Type u}
    (L : Set (List A)) (n : Nat) : Nat := by
  classical
  exact Nat.find ⟨n, deterministicAtDepth_length (membership L)⟩

private theorem arbitraryAtDepth_length {A : Type u} [Finite A] {n : Nat}
    (f : (Fin n → A) → Bool) : ArbitraryAtDepth f n := by
  apply (arbitraryAtDepth_iff_certificates f).mpr
  intro w
  refine ⟨Finset.univ, by simp, ?_⟩
  intro v same
  exact congrArg f (funext fun i => same i (Finset.mem_univ _))

/-- The minimum arbitrary-tree depth. Empty slices have a depth-zero false certificate. -/
noncomputable def arbitraryMembershipDepth {A : Type u} [Fintype A]
    (L : Set (List A)) (n : Nat) : Nat := by
  classical
  exact Nat.find ⟨n, arbitraryAtDepth_length (membership L)⟩

/-- The preregistered OR of two ANDs. -/
def pairOr (w : (Fin 4 → Bool)) : Bool := (w 0 && w 1) || (w 2 && w 3)

/-- The scattered-subword closure of the accepted length-four words. -/
def language : Set (List Bool) :=
  {s | ∃ w : (Fin 4 → Bool), pairOr w = true ∧ s <+ List.ofFn w}

private theorem language_subwordClosed : SubwordClosed language := by
  rintro small large sub ⟨w, accepted, extendsLarge⟩
  exact ⟨w, accepted, sub.trans extendsLarge⟩

private theorem membership_language (w : (Fin 4 → Bool)) : membership language w = pairOr w := by
  classical
  have iff : List.ofFn w ∈ language ↔ pairOr w = true := by
    constructor
    · rintro ⟨v, accepted, sub⟩
      have eq : List.ofFn w = List.ofFn v := sub.eq_of_length (by simp)
      rwa [List.ofFn_injective eq]
    · exact fun accepted => ⟨w, accepted, List.Sublist.refl _⟩
  change decide (List.ofFn w ∈ language) = pairOr w
  cases value : pairOr w
  · apply decide_eq_false
    intro yes
    have eq := iff.mp yes
    rw [value] at eq
    contradiction
  · exact decide_eq_true (iff.mpr value)

private theorem certificates_pairOr (w : (Fin 4 → Bool)) :
    ∃ coords : Finset (Fin 4), coords.card ≤ 2 ∧ Certificate pairOr w coords := by
  by_cases left : (w 0 && w 1) = true
  · refine ⟨{0, 1}, by decide, ?_⟩
    intro v agree
    rw [pairOr, pairOr, agree 0 (by simp), agree 1 (by simp), left]
    rfl
  by_cases right : (w 2 && w 3) = true
  · refine ⟨{2, 3}, by decide, ?_⟩
    intro v agree
    rw [pairOr, pairOr, agree 2 (by simp), agree 3 (by simp), right]
    simp
  have hasZero (a b : Bool) (no : ¬ (a && b) = true) : a = false ∨ b = false := by
    cases a <;> cases b <;> simp_all
  obtain leftZero | leftZero := hasZero _ _ left <;>
    obtain rightZero | rightZero := hasZero _ _ right
  · refine ⟨{0, 2}, by decide, ?_⟩
    intro v agree
    simp [pairOr, agree 0 (by simp), agree 2 (by simp), leftZero, rightZero]
  · refine ⟨{0, 3}, by decide, ?_⟩
    intro v agree
    simp [pairOr, agree 0 (by simp), agree 3 (by simp), leftZero, rightZero]
  · refine ⟨{1, 2}, by decide, ?_⟩
    intro v agree
    simp [pairOr, agree 1 (by simp), agree 2 (by simp), leftZero, rightZero]
  · refine ⟨{1, 3}, by decide, ?_⟩
    intro v agree
    simp [pairOr, agree 1 (by simp), agree 3 (by simp), leftZero, rightZero]

private theorem allOnes_no_singleton_certificate (coords : Finset (Fin 4))
    (small : coords.card ≤ 1) :
    ¬ Certificate pairOr (fun _ => true) coords := by
  intro force
  obtain ⟨i, subset⟩ := Finset.card_le_one_iff_subset_singleton.mp small
  let w : (Fin 4 → Bool) := fun j => decide (j = i)
  have rejected : pairOr w = false := by
    fin_cases i <;> decide
  have agrees : ∀ j ∈ coords, w j = true := by
    intro j mem
    have eq := Finset.mem_singleton.mp (subset mem)
    simp [w, eq]
  have result := force w agrees
  rw [rejected] at result
  contradiction

/-- Each pair sees 1 on its first new query and 0 on its second new query.
The recorded bits also fix the replies to repeated queries. -/
private inductive PairState
  | unseen | left | right | leftFirst | rightFirst

private def PairState.read (s : PairState) (right : Bool) : Option Bool :=
  match s, right with
  | .unseen, _ => none
  | .left, false | .right, true => some true
  | .left, true | .right, false => none
  | .leftFirst, false | .rightFirst, true => some true
  | .leftFirst, true | .rightFirst, false => some false

private def PairState.mark (s : PairState) (right : Bool) : PairState :=
  match s, right with
  | .unseen, false => .left
  | .unseen, true => .right
  | .left, true => .leftFirst
  | .right, false => .rightFirst
  | _, _ => s

private def PairState.known : PairState → Nat
  | .unseen => 0
  | .left | .right => 1
  | .leftFirst | .rightFirst => 2

private theorem PairState.mark_known (s : PairState) (side : Bool) :
    (s.mark side).known ≤ s.known + 1 := by
  cases s <;> cases side <;> decide

private theorem PairState.read_mark (s : PairState) (side : Bool) :
    (s.mark side).read side = some (((s.mark side).read side).getD false) := by
  cases s <;> cases side <;> decide

private theorem PairState.read_preserved (s : PairState) (side other : Bool) (b : Bool)
    (known : s.read other = some b) : (s.mark side).read other = some b := by
  cases s <;> cases side <;> cases other <;> cases b <;> first | contradiction | rfl

private theorem PairState.read_other_mark (s : PairState) (side : Bool) :
    (s.mark side).read (!side) = s.read (!side) := by
  cases s <;> cases side <;> rfl

private theorem PairState.low (s : PairState) :
    ((s.read false).getD false && (s.read true).getD false) = false := by
  cases s <;> decide

private theorem PairState.high (s : PairState) (h : s.known < 2) :
    ((s.read false).getD true && (s.read true).getD true) = true := by
  cases s <;> first | decide | exact (Nat.lt_irrefl 2 h).elim

private def known (p : PairState × PairState) : Nat := p.1.known + p.2.known

private def read (p : PairState × PairState) (i : Fin 4) : Option Bool :=
  ![p.1.read false, p.1.read true, p.2.read false, p.2.read true] i

private def mark (p : PairState × PairState) (i : Fin 4) : PairState × PairState :=
  ![(p.1.mark false, p.2), (p.1.mark true, p.2),
    (p.1, p.2.mark false), (p.1, p.2.mark true)] i

private def answer (p : PairState × PairState) (i : Fin 4) : Bool := (read (mark p i) i).getD false

private def completions (p : PairState × PairState) : Set ((Fin 4 → Bool)) :=
  {w | ∀ i b, read p i = some b → w i = b}

private theorem mark_known (p : PairState × PairState) (i : Fin 4) :
    known (mark p i) ≤ known p + 1 := by
  have leftFirst := p.1.mark_known false
  have leftSecond := p.1.mark_known true
  have rightFirst := p.2.mark_known false
  have rightSecond := p.2.mark_known true
  fin_cases i <;> simp [known, mark, Matrix.cons_val] <;> omega

private theorem mark_completions (p : PairState × PairState) (i : Fin 4) :
    completions (mark p i) = {w ∈ completions p | w i = answer p i} := by
  have marked : read (mark p i) i = some (answer p i) := by
    fin_cases i <;> exact PairState.read_mark _ _
  have preserved (j : Fin 4) (b : Bool) (h : read p j = some b) :
      read (mark p i) j = some b := by
    fin_cases i <;> fin_cases j <;> first | exact h | exact PairState.read_preserved _ _ _ b h
  have other (j : Fin 4) (neq : j ≠ i) : read (mark p i) j = read p j := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (neq rfl).elim
      | rfl
      | exact p.1.read_other_mark false
      | exact p.1.read_other_mark true
      | exact p.2.read_other_mark false
      | exact p.2.read_other_mark true
  ext w
  constructor
  · intro next
    exact ⟨fun j b h => next j b (preserved j b h), next i _ marked⟩
  · rintro ⟨before, reply⟩ j b obs
    by_cases eq : j = i
    · subst j
      rw [marked, Option.some.injEq] at obs
      exact reply.trans obs
    · exact before j b ((other j eq).symm.trans obs)

private theorem opposite_completions (p : PairState × PairState) (h : known p < 4) :
    ∃ low ∈ completions p, ∃ high ∈ completions p,
      pairOr low = false ∧ pairOr high = true := by
  let fill (b : Bool) : (Fin 4 → Bool) := fun i => (read p i).getD b
  have valid (b : Bool) : fill b ∈ completions p := by
    intro i a obs
    simp [fill, obs]
  refine ⟨fill false, valid false, fill true, valid true, ?_, ?_⟩
  · change (((p.1.read false).getD false && (p.1.read true).getD false) ||
      ((p.2.read false).getD false && (p.2.read true).getD false)) = false
    rw [p.1.low, p.2.low]
    rfl
  · change (((p.1.read false).getD true && (p.1.read true).getD true) ||
      ((p.2.read false).getD true && (p.2.read true).getD true)) = true
    change p.1.known + p.2.known < 4 at h
    by_cases left : p.1.known < 2
    · rw [p.1.high left]
      rfl
    · have right : p.2.known < 2 := by omega
      rw [p.2.high right, Bool.or_true]

private theorem deterministic_adversary (tree : SourceTree Bool (Fin 4) Bool)
    {p : PairState × PairState} {d : Nat} (bound : DepthLE tree d)
    (solves : SolvesOn (fun i w => w i) pairOr (completions p) tree) :
    4 ≤ known p + d := by
  induction tree generalizing p d with
  | terminal label =>
    by_contra! budget
    obtain ⟨low, lowMem, high, highMem, lowLabel, highLabel⟩ :=
      opposite_completions p (by omega)
    have lo := solves.2 low lowMem [] label (.terminal label) (by simp [Compatible])
    have hi := solves.2 high highMem [] label (.terminal label) (by simp [Compatible])
    rw [lowLabel] at lo
    rw [highLabel] at hi
    exact Bool.false_ne_true (lo.symm.trans hi)
  | query i letters present next ih =>
    by_contra! budget
    let new := mark p i
    let a := answer p i
    have stepCost := mark_known p i
    -- The low completion always exists, including when the query completes both pairs.
    let w : (Fin 4 → Bool) := fun j => (read new j).getD false
    have newMem : w ∈ completions new := by
      intro j b obs
      simp [w, obs]
    have splitMem (x : (Fin 4 → Bool)) :
        x ∈ completions new ↔ x ∈ completions p ∧ x i = a := by
      change x ∈ completions (mark p i) ↔ _
      rw [mark_completions]
      rfl
    obtain ⟨wBefore, wReply⟩ := (splitMem w).mp newMem
    obtain ⟨path, label, complete, compatible⟩ := solves.1 w wBefore
    cases complete with
    | step branch tail =>
      have equal : branch.val = a :=
        (compatible _ List.mem_cons_self).symm.trans wReply
      cases d with
      | zero =>
        exact Nat.not_succ_le_zero _ (bound (.step branch tail))
      | succ d =>
        have nextBound : DepthLE (next branch) d := by
          intro path label complete
          exact Nat.le_of_succ_le_succ (bound (.step branch complete))
        have nextSolves : SolvesOn (fun i w => w i) pairOr (completions new) (next branch) := by
          constructor
          · intro x mem
            obtain ⟨before, reply⟩ := (splitMem x).mp mem
            obtain ⟨path, label, complete, compatible⟩ := solves.1 x before
            cases complete with
            | step other tail =>
              have same : other = branch := Subtype.ext
                ((compatible _ List.mem_cons_self).symm.trans (reply.trans equal.symm))
              subst other
              exact ⟨_, label, tail, fun edge mem => compatible edge (List.mem_cons_of_mem _ mem)⟩
          · intro x mem path label complete compatible
            obtain ⟨before, reply⟩ := (splitMem x).mp mem
            apply solves.2 x before _ _ (.step branch complete)
            intro edge mem
            rcases List.mem_cons.mp mem with rfl | mem
            · exact reply.trans equal.symm
            · exact compatible edge mem
        have enough := ih branch nextBound nextSolves
        change known new ≤ known p + 1 at stepCost
        omega

private theorem pairOr_deterministic_lower (d : Nat) (feasible : DeterministicAtDepth pairOr d) :
    4 ≤ d := by
  obtain ⟨tree, bound, solves⟩ := feasible
  let start : PairState × PairState := (.unseen, .unseen)
  have initial : SolvesOn (fun i w => w i) pairOr (completions start) tree :=
    ⟨fun w _ => solves.1 w (Set.mem_univ _), fun w _ => solves.2 w (Set.mem_univ _)⟩
  simpa only [start, known, PairState.known, Nat.zero_add] using
    deterministic_adversary tree bound initial

private theorem pairOr_arbitrary_lower (d : Nat) (feasible : ArbitraryAtDepth pairOr d) :
    2 ≤ d := by
  obtain ⟨coords, small, certificate⟩ :=
    (arbitraryAtDepth_iff_certificates pairOr).mp feasible (fun _ => true)
  by_contra! h
  exact allOnes_no_singleton_certificate coords (by omega) certificate

private theorem deterministic_language_depth : deterministicMembershipDepth language 4 = 4 := by
  classical
  have f : membership language = pairOr := funext membership_language
  unfold deterministicMembershipDepth
  apply Nat.le_antisymm
  · exact Nat.find_min' _ (deterministicAtDepth_length (membership language))
  · apply pairOr_deterministic_lower
    rw [← f]
    exact Nat.find_spec _

private theorem arbitrary_language_depth : arbitraryMembershipDepth language 4 = 2 := by
  classical
  have f : membership language = pairOr := funext membership_language
  unfold arbitraryMembershipDepth
  apply Nat.le_antisymm
  · apply Nat.find_min'
    rw [f]
    exact (arbitraryAtDepth_iff_certificates pairOr).mpr certificates_pairOr
  · apply pairOr_arbitrary_lower
    rw [← f]
    exact Nat.find_spec _

/-- Literal universal equality from Question 4. The source requires `n ≥ 1`. -/
def claim : Prop :=
  ∀ (A : Type) [Fintype A], 2 ≤ Fintype.card A →
    ∀ (L : Set (List A)) (n : Nat), 1 ≤ n → SubwordClosed L →
      deterministicMembershipDepth L n = arbitraryMembershipDepth L n

theorem result : ¬ claim := by
  intro universal
  have equal := universal Bool (by decide) language 4 (by decide) language_subwordClosed
  rw [deterministic_language_depth, arbitrary_language_depth] at equal
  contradiction

end D5.S3.Observer.Budget.HussainMembershipDepth

-- The utility header must occupy one line. The end-of-file lint scans the header.
set_option linter.style.longLine false
