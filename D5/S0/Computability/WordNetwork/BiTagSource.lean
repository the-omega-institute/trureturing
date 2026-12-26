/- GID: D5/S0/Computability/WordNetwork/BiTagSource
   generality: G
   mirror-B: D5/B/S0/Computability/WordNetwork/BiTagSource
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bi-tag source steps preserve the production table and the initial right tape recovers the dataword. -/

import D5.S0.Computability.WordNetwork.Simulation

namespace D5.S0.Computability.WordNetwork.BiTagSource

open BiTagInput

abbrev Dataword (q h : Nat) := List (Fin q) × Fin h × List (Fin q)

def dataword {q h : Nat} (p : Input q h) : Dataword q h :=
  (p.beforeTag, p.tag, p.afterTag)

private theorem positive_letters {q h : Nat} (p : Input q h) : 0 < q := by
  have nonempty : ∀ xs : List (Fin q), xs ≠ [] → 0 < q := by
    intro xs hx
    cases xs with
    | nil => exact (hx rfl).elim
    | cons a _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  exact p.hasLetter.elim (nonempty p.beforeTag) (nonempty p.afterTag)

private def produce {q h : Nat} (p : Input q h) (tail : List (Fin q)) :
    Production q h → Input q h
  | .one a e =>
    { p with
      beforeTag := tail ++ [a]
      tag := e
      afterTag := []
      hasLetter := Or.inl (by simp) }
  | .two a a' e =>
    { p with
      beforeTag := tail ++ [a, a']
      tag := e
      afterTag := []
      hasLetter := Or.inl (by simp) }

/-- A letter rotates. A leading terminal tag halts. A leading nonterminal
tag consumes the first letter and appends exactly its production. -/
def sourceStep {q h : Nat} (p : Input q h) : Dataword q h ⊕ Input q h :=
  match hb : p.beforeTag with
  | a :: xs =>
    .inr { p with
      beforeTag := xs
      afterTag := p.afterTag ++ [a]
      hasLetter := Or.inr (by simp) }
  | [] =>
    if ht : p.tag.val + 1 = h then .inl (dataword p)
    else
      match ha : p.afterTag with
      | [] => (p.hasLetter.elim (fun hne => hne hb) (fun hne => hne ha)).elim
      | a :: xs =>
        .inr (produce p xs (p.productions ⟨p.tag.val, by have := p.tag.isLt; omega⟩ a))

def StepSpec {q h : Nat} (p : Input q h) (result : Dataword q h ⊕ Input q h) : Prop :=
  match result with
  | .inl w => p.beforeTag = [] ∧ p.tag.val + 1 = h ∧ w = dataword p
  | .inr next =>
    (p.beforeTag ≠ [] ∨ p.tag.val + 1 ≠ h) ∧
    next.productions = p.productions ∧ next.spacerBlocks = p.spacerBlocks ∧
    (next.beforeTag ≠ [] ∨ next.afterTag ≠ [])

/-- The halt branch is exact, and every continuation has the same table
and spacer count and still contains a letter. -/
theorem source_step_spec {q h : Nat} (p : Input q h) :
    StepSpec p (sourceStep p) := by
  rcases p with ⟨rules, before, e, after, nonempty, spacer⟩
  cases before with
  | cons a xs => simp [sourceStep, StepSpec]
  | nil =>
    by_cases ht : e.val + 1 = h
    · simp [sourceStep, StepSpec, ht]
    · cases after with
      | nil => exact (nonempty.elim (fun hne => hne rfl) (fun hne => hne rfl)).elim
      | cons a xs =>
        let j : Fin (h - 1) := ⟨e.val, by have := e.isLt; omega⟩
        simp only [sourceStep, dif_neg ht]
        change StepSpec _ (.inr (produce _ xs (rules j a)))
        cases rules j a <;> simp [StepSpec, produce, ht]

/-- Restrict the two-sided loader to a nonempty nonterminal production
segment. The source itself still permits a single terminal tag. -/
def loadInitial {q h : Nat} (p : Input q h) : Option (Complexity.Config biTagReference) :=
  if 2 ≤ h then some (load p) else none

def InitialSpec {q h : Nat} (p : Input q h)
    (result : Option (Complexity.Config biTagReference)) : Prop :=
  match result with
  | none => ¬ Nonempty (Fin (h - 1) × Fin q)
  | some c =>
    Nonempty (Fin (h - 1) × Fin q) ∧
    c.state = biTagReference.start ∧
    c.tape.left = (productionTape p ++ List.replicate (2 * p.spacerBlocks) g).reverse ∧
    c.tape.right = dataTape p ∧ c.tape.read = b

/-- The accepted domain is exactly the one with a nonterminal rule index.
Both explicit lists and the initial head are fixed by the existing loader. -/
theorem initial_spec {q h : Nat} (p : Input q h) : InitialSpec p (loadInitial p) := by
  unfold loadInitial
  split
  · rename_i hh
    exact ⟨⟨⟨⟨0, by omega⟩, ⟨0, positive_letters p⟩⟩⟩, rfl, rfl, rfl, load_scans_data p⟩
  · rename_i hh
    rintro ⟨⟨e, _⟩⟩
    have := e.isLt
    omega

/-- Each separator closes a run of b. At the end, remove exactly the
single trailing b supplied by dataTape. -/
private def scan (count : Nat) : List Complexity.Symbol → Option (List Nat × Nat)
  | [] => if count = 0 then none else some ([], count - 1)
  | .bit false :: xs => scan (count + 1) xs
  | .sep :: xs => (scan 0 xs).map fun (blocks, tail) => (count :: blocks, tail)
  | _ :: _ => none

private theorem scan_run (n k : Nat) (xs : List Complexity.Symbol) :
    scan k (List.replicate n b ++ xs) = scan (k + n) xs := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, scan, ih]
    rw [show k + 1 + n = k + (n + 1) by omega]

private theorem scan_end (k : Nat) : scan k [b] = some ([], k) := by
  simp [scan]

private def letterSize {q : Nat} (a : Fin q) : Nat := 8 * a.val + 3

private theorem scan_letters {q : Nat} (letters : List (Fin q)) (xs : List Complexity.Symbol) :
    scan 0 (letters.flatMap aData ++ xs) =
      (scan 0 xs).map fun (blocks, tail) => (letters.map letterSize ++ blocks, tail) := by
  induction letters with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.map_nil]
    cases scan 0 xs with
    | none => rfl
    | some result => cases result; rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, aData, List.append_assoc]
    rw [scan_run, Nat.zero_add, List.singleton_append, scan, ih]
    cases scan 0 xs with
    | none => rfl
    | some result => cases result; rfl

private def letter (q n : Nat) : Option (Fin q) :=
  if ha : n % 8 = 3 ∧ n / 8 < q then some ⟨n / 8, ha.2⟩ else none

private theorem letter_size {q : Nat} (a : Fin q) :
    letter q (letterSize a) = some a := by
  have ha := a.isLt
  unfold letterSize letter
  rw [dif_pos (by omega)]
  exact congrArg some (Fin.ext (by dsimp; omega))

private def lettersOnly (q : Nat) : List Nat → Option (List (Fin q))
  | [] => some []
  | n :: ns => do
    let a ← letter q n
    let as' ← lettersOnly q ns
    pure (a :: as')

private theorem letters_only {q : Nat} (xs : List (Fin q)) :
    lettersOnly q (xs.map letterSize) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [lettersOnly, letter_size, ih]

private def tagIndex (h j : Nat) : Option (Fin h) :=
  if hj : 0 < j ∧ j < h then some ⟨j - 1, by omega⟩ else none

private theorem tag_index {h : Nat} (e : Fin h) (he : e.val + 1 ≠ h) :
    tagIndex h (e.val + 1) = some e := by
  have := e.isLt
  unfold tagIndex
  simp [show 0 < e.val + 1 ∧ e.val + 1 < h by omega]

private def finish (q h : Nat) (tail : Nat) : Option (Dataword q h) := do
  if tail % 8 ≠ 0 ∨ (tail / 8) % q ≠ 0 then none
  else
    let e ← tagIndex h ((tail / 8) / q)
    pure ([], e, [])

private def remainder (q n : Nat) (hq : 0 < q) : Fin q :=
  ⟨n % q, Nat.mod_lt _ hq⟩

private def taggedBlock (q h n : Nat) (rest : List Nat) (tail : Nat) :
    Option (Dataword q h) := do
  if tail ≠ 0 then none
  else if he : n = 8 * q * (h + 1) + 5 ∧ 0 < h then
    let xs ← lettersOnly q rest
    pure ([], ⟨h - 1, by omega⟩, xs)
  else if n % 8 = 3 then
    if hq : 0 < q then
      let e ← tagIndex h ((n / 8) / q)
      let xs ← lettersOnly q rest
      pure ([], e, remainder q (n / 8) hq :: xs)
    else none
  else none

private def parseBlocks (q h : Nat) (tail : Nat) : List Nat → Option (Dataword q h)
  | [] => finish q h tail
  | n :: ns =>
    match letter q n with
    | none => taggedBlock q h n ns tail
    | some a => (parseBlocks q h tail ns).map fun (before, tag, after) =>
        (a :: before, tag, after)

private theorem parse_prefix {q h : Nat} (xs : List (Fin q)) (rest : List Nat) (tail : Nat) :
    parseBlocks q h tail (xs.map letterSize ++ rest) =
      (parseBlocks q h tail rest).map fun (before, tag, after) => (xs ++ before, tag, after) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    cases parseBlocks q h tail rest with
    | none => rfl
    | some result => rcases result with ⟨_, _, _⟩; rfl
  | cons a xs ih =>
    rw [List.map_cons, List.cons_append, parseBlocks, letter_size, ih]
    cases parseBlocks q h tail rest with
    | none => rfl
    | some result => rcases result with ⟨_, _, _⟩; rfl

private theorem parse_terminal {q h : Nat} (e : Fin h) (he : e.val + 1 = h)
    (xs : List (Fin q)) :
    parseBlocks q h 0 ((8 * q * (h + 1) + 5) :: xs.map letterSize) = some ([], e, xs) := by
  have hb : letter q (8 * q * (h + 1) + 5) = none := by
    unfold letter
    rw [dif_neg (by rw [Nat.mul_assoc]; omega)]
  rw [parseBlocks, hb]
  have hp : 0 < h := by omega
  have hj : h - 1 < h := by omega
  have htag : (⟨h - 1, hj⟩ : Fin h) = e := by
    apply Fin.ext
    change h - 1 = e.val
    omega
  simp only [taggedBlock, ne_self_iff_false, if_false,
    dif_pos (show 8 * q * (h + 1) + 5 = 8 * q * (h + 1) + 5 ∧ 0 < h from ⟨rfl, hp⟩),
    letters_only, Option.bind_some, htag] <;> rfl

private theorem parse_merged {q h : Nat} (hq : 0 < q) (e : Fin h) (he : e.val + 1 ≠ h)
    (a : Fin q) (xs : List (Fin q)) :
    parseBlocks q h 0 ((8 * q * (e.val + 1) + letterSize a) :: xs.map letterSize) =
      some ([], e, a :: xs) := by
  have ha := a.isLt
  have hn : 8 * q * (e.val + 1) + letterSize a = 8 * (a.val + q * (e.val + 1)) + 3 := by
    unfold letterSize
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    omega
  have hd : (a.val + q * (e.val + 1)) / q = e.val + 1 := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hm : (a.val + q * (e.val + 1)) % q = a.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hbound : q ≤ a.val + q * (e.val + 1) := by
    rw [Nat.mul_succ]
    omega
  rw [hn, parseBlocks]
  have hb : letter q (8 * (a.val + q * (e.val + 1)) + 3) = none := by
    unfold letter
    rw [dif_neg (by omega)]
  rw [hb]
  have hdiv : (8 * (a.val + q * (e.val + 1)) + 3) / 8 = a.val + q * (e.val + 1) := by omega
  have hnot : ¬ (8 * (a.val + q * (e.val + 1)) + 3 = 8 * q * (h + 1) + 5 ∧ 0 < h) := by
    rw [Nat.mul_assoc 8 q (h + 1)]
    omega
  have hres : (8 * (a.val + q * (e.val + 1)) + 3) % 8 = 3 := by omega
  have hletter : remainder q (a.val + q * (e.val + 1)) hq = a := Fin.ext hm
  simp only [taggedBlock, ne_self_iff_false, if_false, dif_neg hnot, if_pos hres, dif_pos hq,
    hdiv, hd, tag_index e he, letters_only, Option.bind_some, hletter] <;> rfl

private theorem parse_last {q h : Nat} (hq : 0 < q) (e : Fin h) (he : e.val + 1 ≠ h) :
    parseBlocks q h (8 * q * (e.val + 1)) [] = some ([], e, []) := by
  have hdiv : (8 * q * (e.val + 1)) / 8 = q * (e.val + 1) := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have hmod : (8 * q * (e.val + 1)) % 8 = 0 := by rw [Nat.mul_assoc]; simp
  have hd : (q * (e.val + 1)) / q = e.val + 1 := Nat.mul_div_cancel_left _ hq
  simp [parseBlocks, finish, hdiv, hmod, hd, tag_index e he]

private theorem decode_tail {q h : Nat} (hq : 0 < q) (e : Fin h) (xs : List (Fin q)) :
    ∃ blocks tail,
      scan 0 (eData q e ++ xs.flatMap aData ++ [b]) = some (blocks, tail) ∧
      parseBlocks q h tail blocks = some ([], e, xs) := by
  unfold eData
  split
  · rename_i he
    refine ⟨(8 * q * (h + 1) + 5) :: xs.map letterSize, 0, ?_, parse_terminal e he xs⟩
    simp only [List.append_assoc]
    rw [scan_run, Nat.zero_add, List.singleton_append, scan, scan_letters]
    simp only [scan_end, Option.map_some, List.append_nil]
  · rename_i he
    cases xs with
    | nil =>
      refine ⟨[], 8 * q * (e.val + 1), ?_, parse_last hq e he⟩
      rw [List.flatMap_nil, List.append_nil, scan_run, Nat.zero_add]
      exact scan_end _
    | cons a rest =>
      refine ⟨(8 * q * (e.val + 1) + letterSize a) :: rest.map letterSize,
        0, ?_, parse_merged hq e he a rest⟩
      simp only [List.flatMap_cons, aData, List.append_assoc]
      rw [← List.append_assoc (List.replicate (8 * q * (e.val + 1)) b),
        List.replicate_append_replicate, scan_run, Nat.zero_add, List.singleton_append, scan, scan_letters]
      simp only [scan_end, Option.map_some, List.append_nil, letterSize]

/-- Parse only the payload, using the alphabet sizes and the actual right
list. A parsed tag alone is not a valid dataword. -/
def decodeRight (q h : Nat) (right : List Complexity.Symbol) : Option (Dataword q h) := do
  let (blocks, tail) ← scan 0 right
  let (xs, e, ys) ← parseBlocks q h tail blocks
  if xs.isEmpty && ys.isEmpty then none else some (xs, e, ys)

/-- Every initial right tape recovers the original letters and tag. This
also holds on the one-tag input excluded by loadInitial. -/
theorem decode_loaded {q h : Nat} (p : Input q h) :
    decodeRight q h (load p).tape.right = some (dataword p) := by
  obtain ⟨blocks, tail, hs, hp⟩ := decode_tail (positive_letters p) p.tag p.afterTag
  change decodeRight q h (p.beforeTag.flatMap aData ++ eData q p.tag ++
    p.afterTag.flatMap aData ++ [b]) = _
  simp only [List.append_assoc] at hs ⊢
  unfold decodeRight
  rw [scan_letters, hs]
  change (parseBlocks q h tail (p.beforeTag.map letterSize ++ blocks)).bind
    (fun (xs, e, ys) => if xs.isEmpty && ys.isEmpty then none else some (xs, e, ys)) = _
  rw [parse_prefix, hp]
  simp only [Option.map_some, List.append_nil]
  change (if p.beforeTag.isEmpty && p.afterTag.isEmpty then none
    else some (p.beforeTag, p.tag, p.afterTag)) = _
  cases hb : p.beforeTag with
  | nil =>
    have ha : p.afterTag ≠ [] := by simpa [hb] using p.hasLetter
    simp [dataword, hb, ha]
  | cons a xs => simp [dataword, hb]

end D5.S0.Computability.WordNetwork.BiTagSource
