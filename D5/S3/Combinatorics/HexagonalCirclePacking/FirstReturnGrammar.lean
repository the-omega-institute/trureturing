/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/FirstReturnGrammar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/FirstReturnGrammar
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Packing first returns encode into four-coloured peakless Motzkin paths. -/

import D5.S3.Combinatorics.HexagonalCirclePacking.PeaklessMotzkin

/-! Packing first returns encode into four-coloured peakless Motzkin paths. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

/-- Syntax for (7) and (8). The first index indicates the auxiliary class B.
    The second indicates nonemptiness. -/
inductive Grammar : Bool → Bool → Type where
  | empty : Grammar false false
  | block {b : Bool} (body : Grammar true true) (rest : Grammar false b) : Grammar false true
  | flat : Grammar true true
  | flatNext (rest : Grammar true true) : Grammar true true
  | wrap {b : Bool} (inside : Grammar false b) : Grammar true true
  | wrapNext {b : Bool} (inside : Grammar false b) (rest : Grammar true true) : Grammar true true

abbrev GrammarA := Σ b, Grammar false b
abbrev GrammarB := Grammar true true
abbrev NonemptyGrammar := Grammar false true

private def flatColor (wrapped bit : Bool) : Fin 4 :=
  if wrapped then (if bit then 3 else 2) else (if bit then 1 else 0)

private def encodeWrap {b c : Bool} (bit : Bool) (inside : Motzkin b) (tail : Motzkin c) :
    Motzkin true :=
  match b with
  | false => .flat (flatColor true bit) tail
  | true => .arch inside tail

/-- The bit marks the first item. A later mark is true for a barred F
    and false for a block boundary (D followed by U). -/
def Grammar.encode {aux b : Bool} : Grammar aux b → Bool → ColoredMotzkin → Motzkin b
  | .empty, _, _ => .empty
  | .block body rest, bit, _ => body.encode bit ⟨_, rest.encode false ColoredMotzkin.empty⟩
  | .flat, bit, tail => .flat (flatColor false bit) tail.2
  | .flatNext rest, bit, tail => .flat (flatColor false bit) (rest.encode true tail)
  | .wrap inside, bit, tail => encodeWrap bit (inside.encode bit ColoredMotzkin.empty) tail.2
  | .wrapNext inside rest, bit, tail =>
      encodeWrap bit (inside.encode bit ColoredMotzkin.empty) (rest.encode true tail)

def Grammar.grade {aux b : Bool} : Grammar aux b → Nat
  | .empty => 0
  | .block body rest => body.grade + rest.grade
  | .flat => 1
  | .flatNext rest => 1 + rest.grade
  | .wrap (b := b) inside => if b then 2 + inside.grade else 1
  | .wrapNext (b := b) inside rest => (if b then 2 + inside.grade else 1) + rest.grade

private theorem encodeWrap_grade {b c : Bool} (bit : Bool) (i : Motzkin b) (t : Motzkin c) :
    (encodeWrap bit i t).grade = (if b then 2 + i.grade else 1) + t.grade := by
  cases i <;> rfl

theorem Grammar.encode_grade {aux b : Bool} (p : Grammar aux b)
    (bit : Bool) (suffix : ColoredMotzkin) :
    (p.encode bit suffix).grade = p.grade + if aux then suffix.grade else 0 := by
  induction p generalizing bit suffix with
  | empty => rfl
  | block body rest ihBody ihRest =>
    simp [encode, grade, ihBody, ihRest, ColoredMotzkin.grade]
  | flat => rfl
  | flatNext rest ih =>
    simp [encode, grade, Motzkin.grade, ih, Nat.add_assoc]
  | wrap i ih =>
    simp [encode, grade, encodeWrap_grade, ih]
  | wrapNext i rest ihi ihr =>
    simp [encode, grade, encodeWrap_grade, ihi, ihr, Nat.add_assoc]

abbrev GrammarA.empty : GrammarA := ⟨false, .empty⟩

private structure FirstBlock where
  bit : Bool
  body : GrammarB
  rest : GrammarA

private def FirstBlock.path (x : FirstBlock) : NonemptyGrammar := .block x.body x.rest.2

private def FirstBlock.encode (x : FirstBlock) : Motzkin true :=
  x.path.encode x.bit ColoredMotzkin.empty

private abbrev Decoded (b : Bool) : Type := if b then FirstBlock else Unit

private def prependItem {b : Bool} (bit : Bool) (last : GrammarB)
    (more : GrammarB → GrammarB) (tail : Decoded b) : FirstBlock :=
  match b with
  | false => ⟨bit, last, GrammarA.empty⟩
  | true => if tail.bit then ⟨bit, more tail.body, tail.rest⟩ else ⟨bit, last, ⟨true, tail.path⟩⟩

private def decodeGrammar {b : Bool} : Motzkin b → Decoded b
  | .empty => ()
  | .flat c t =>
    if c = 0 then prependItem false .flat .flatNext (decodeGrammar t)
    else if c = 1 then prependItem true .flat .flatNext (decodeGrammar t)
    else if c = 2 then prependItem false (.wrap .empty) (.wrapNext .empty) (decodeGrammar t)
    else prependItem true (.wrap .empty) (.wrapNext .empty) (decodeGrammar t)
  | .arch i t =>
    let d := decodeGrammar i
    prependItem d.bit (.wrap d.path) (.wrapNext d.path) (decodeGrammar t)

private def SuffixMatches (suffix : ColoredMotzkin) (a : GrammarA) : Prop :=
  match suffix with
  | ⟨false, .empty⟩ => a = GrammarA.empty
  | ⟨true, t⟩ =>
    let d := decodeGrammar t
    d.bit = false ∧ a = ⟨true, d.path⟩

private theorem decode_prepend_of_suffix {m : ColoredMotzkin} {a : GrammarA}
    (h : SuffixMatches m a) (bit : Bool) (last : GrammarB) (more : GrammarB → GrammarB) :
    prependItem (b := m.1) bit last more (decodeGrammar m.2) = ⟨bit, last, a⟩ := by
  rcases m with ⟨b, m⟩
  cases b
  · cases m
    change a = GrammarA.empty at h
    subst a
    rfl
  · obtain ⟨hb, ha⟩ := h
    subst a
    simp [prependItem, hb]

private def GrammarRoundtrip {aux b : Bool} (p : Grammar aux b) : Prop :=
  match aux, b with
  | true, true =>
      ∀ bit suffix a, SuffixMatches suffix a →
        decodeGrammar (p.encode bit suffix) = ⟨bit, p, a⟩
  | false, true =>
      match p with
      | .block body rest => ∀ bit,
          decodeGrammar (p.encode bit ColoredMotzkin.empty) = ⟨bit, body, ⟨_, rest⟩⟩
  | _, _ => True

private theorem Grammar.roundtrip {aux b : Bool} (p : Grammar aux b) : GrammarRoundtrip p := by
  induction p with
  | empty => trivial
  | block body rest ihBody ihRest =>
    intro bit
    change decodeGrammar (body.encode bit ⟨_, rest.encode false ColoredMotzkin.empty⟩) = _
    apply ihBody
    cases rest with
    | empty => rfl
    | block r next =>
      have ih := ihRest false
      change (decodeGrammar ((Grammar.block r next).encode false ColoredMotzkin.empty)).bit =
        false ∧ _ = _
      rw [ih]
      exact ⟨rfl, rfl⟩
  | flat =>
    intro bit suffix a hs
    cases bit <;> simpa [Grammar.encode, flatColor, decodeGrammar] using
      decode_prepend_of_suffix hs _ .flat .flatNext
  | flatNext rest ih =>
    intro bit suffix a hs
    have hr := ih true suffix a hs
    cases bit <;> simp [Grammar.encode, flatColor, decodeGrammar, hr, prependItem]
  | wrap i ih =>
    intro bit suffix a hs
    cases i with
    | empty =>
      cases bit <;> simpa [Grammar.encode, encodeWrap, flatColor, decodeGrammar] using
        decode_prepend_of_suffix hs _ (.wrap .empty) (.wrapNext .empty)
    | block body rest =>
      have hr := ih bit
      change decodeGrammar (.arch ((Grammar.block body rest).encode bit ColoredMotzkin.empty)
        suffix.2) = _
      rw [decodeGrammar, hr]
      exact decode_prepend_of_suffix hs bit _ _
  | wrapNext i rest ihi ihr =>
    intro bit suffix a hs
    have ht := ihr true suffix a hs
    cases i with
    | empty =>
      cases bit <;> simp [Grammar.encode, encodeWrap, flatColor, decodeGrammar, ht, prependItem]
    | block body next =>
      have hi := ihi bit
      change decodeGrammar (.arch ((Grammar.block body next).encode bit ColoredMotzkin.empty)
        (rest.encode true suffix)) = _
      rw [decodeGrammar, hi, ht]
      rfl

private def decodedEncode {b : Bool} (x : Decoded b) : Motzkin b :=
  match b with
  | false => .empty
  | true => x.encode

private theorem encode_prependItem {b : Bool} (x : Decoded b)
    (bit : Bool) (last : GrammarB) (more : GrammarB → GrammarB)
    (item : ColoredMotzkin → Motzkin true)
    (hlast : ∀ s, last.encode bit s = item s)
    (hmore : ∀ r s, (more r).encode bit s = item ⟨true, r.encode true s⟩) :
    (prependItem bit last more x).encode = item ⟨b, decodedEncode x⟩ := by
  cases b
  · exact hlast ColoredMotzkin.empty
  · by_cases hx : x.bit = true
    · rw [prependItem, ite_eq_left hx]
      change (more x.body).encode bit ⟨_, x.rest.2.encode false ColoredMotzkin.empty⟩ = _
      rw [hmore]
      congr 1
      change _ = (⟨true, x.path.encode x.bit ColoredMotzkin.empty⟩ : ColoredMotzkin)
      rw [hx]
      rfl
    · have hb : x.bit = false := Bool.eq_false_iff.mpr hx
      rw [prependItem, ite_eq_right hx]
      change last.encode bit ⟨true, x.path.encode false ColoredMotzkin.empty⟩ = _
      rw [hlast]
      change _ = item ⟨true, x.path.encode x.bit ColoredMotzkin.empty⟩
      rw [hb]

private theorem decodeGrammar_encode {b : Bool} (m : Motzkin b) :
    decodedEncode (decodeGrammar m) = m := by
  induction m with
  | empty => rfl
  | @flat b c t ih =>
    have hFlat (bit : Bool) :
        (prependItem bit .flat .flatNext (decodeGrammar t)).encode =
          .flat (flatColor false bit) t :=
      (encode_prependItem (decodeGrammar t) bit .flat .flatNext
        (fun s => .flat (flatColor false bit) s.2) (fun _ => rfl) (fun _ _ => rfl)).trans
          (by rw [ih])
    have hWrap (bit : Bool) :
        (prependItem bit (.wrap .empty) (.wrapNext .empty) (decodeGrammar t)).encode =
          .flat (flatColor true bit) t :=
      (encode_prependItem (decodeGrammar t) bit (.wrap .empty) (.wrapNext .empty)
        (fun s => .flat (flatColor true bit) s.2) (fun _ => rfl) (fun _ _ => rfl)).trans
          (by rw [ih])
    change (decodeGrammar (.flat c t)).encode = .flat c t
    fin_cases c
    · simpa [decodeGrammar, flatColor] using hFlat false
    · simpa [decodeGrammar, flatColor] using hFlat true
    · simpa [decodeGrammar, flatColor] using hWrap false
    · simpa [decodeGrammar, flatColor] using hWrap true
  | @arch b i t ihi iht =>
    let d := decodeGrammar i
    have hd : d.path.encode d.bit ColoredMotzkin.empty = i := ihi
    change (prependItem d.bit (.wrap d.path) (.wrapNext d.path) (decodeGrammar t)).encode = _
    apply (encode_prependItem (decodeGrammar t) d.bit (.wrap d.path) (.wrapNext d.path)
      (fun s => .arch i s.2) ?_ ?_).trans
    · rw [iht]
    · intro s
      change Motzkin.arch (d.path.encode d.bit ColoredMotzkin.empty) s.2 = _
      rw [hd]
    · intro r s
      change Motzkin.arch (d.path.encode d.bit ColoredMotzkin.empty) (r.encode true s) = _
      rw [hd]

def grammarMotzkinEquiv : (Bool × NonemptyGrammar) ≃ Motzkin true where
  toFun x := x.2.encode x.1 ColoredMotzkin.empty
  invFun m := let x := decodeGrammar m; (x.bit, x.path)
  left_inv := by
    rintro ⟨bit, p⟩
    cases p with
    | block body rest =>
      have h := (Grammar.roundtrip (.block body rest)) bit
      let f (d : FirstBlock) : Bool × NonemptyGrammar := (d.bit, d.path)
      exact congrArg f h
  right_inv m := decodeGrammar_encode m

theorem grammarMotzkinEquiv_grade (p : Bool × NonemptyGrammar) :
    (grammarMotzkinEquiv p).grade = p.2.grade := by
  change (p.2.encode p.1 ColoredMotzkin.empty).grade = p.2.grade
  exact p.2.encode_grade p.1 ColoredMotzkin.empty



private def nonemptyMotzkinFiberEquiv (n : Nat) (hn : 0 < n) :
    {m : Motzkin true // m.grade = n} ≃ {m : ColoredMotzkin // m.grade = n} where
  toFun m := ⟨⟨true, m.1⟩, m.2⟩
  invFun m := ⟨m.1.interior (by rw [m.2]; exact hn), by rw [ColoredMotzkin.interior_grade, m.2]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b, m⟩, h⟩
    cases b
    · cases m
      change 0 = n at h
      omega
    · rfl

def grammarPathsEquiv (n : Nat) (hn : 0 < n) :
    {p : Bool × NonemptyGrammar // p.2.grade = n} ≃
      (Σ i : Fin (n + 1), Paths i.val × Paths (n - i.val)) :=
  (gradeFiberCongr grammarMotzkinEquiv (fun p => p.2.grade) Motzkin.grade
    grammarMotzkinEquiv_grade n).trans
      ((nonemptyMotzkinFiberEquiv n hn).trans (motzkinPathsEquiv n))

end D5.S3.Combinatorics.HexagonalCirclePacking
