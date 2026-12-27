/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisRecoding
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisRecoding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A same-axis word encoding permits a fixed two-output ROM circuit without axis exchange. -/

import Init.Data.Vector.OfFn
import D5.S0.Computability.WordNetwork.Simulation
import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding

open D5.S0.Computability.WordNetwork
open FiniteAffine

/-- Move the second base-four digit of a four-bit code to the high half of
axis zero. The input type is the complete interface domain. -/
def encode (n : Fin 16) : Word :=
  ⟨n.val % 4 + 64 * (n.val / 4), by have := n.isLt; omega⟩

/-- Recognize and invert the words with only the two positions of axis
zero occupied. -/
def decode (w : Word) : Option (Fin 16) :=
  if h : w.val % 64 < 4 ∧ w.val / 64 < 4 then
    some ⟨w.val % 64 + 4 * (w.val / 64), by omega⟩
  else none

/-- Inversion includes rejection of words outside the encoder image. -/
theorem decode_eq_some_iff (w : Word) (n : Fin 16) :
    decode w = some n ↔ encode n = w := by
  constructor
  · intro h
    unfold decode at h
    split at h
    next hw =>
      have hn := congrArg Fin.val (Option.some.inj h)
      change w.val % 64 + 4 * (w.val / 64) = n.val at hn
      have hw' := Nat.mod_add_div w.val 64
      apply Fin.ext
      change n.val % 4 + 64 * (n.val / 4) = w.val
      rw [← hn]
      omega
    next => cases h
  · rintro rfl
    have hlow : n.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hhigh : n.val / 4 < 4 := by have := n.isLt; omega
    have hsplit := Nat.mod_add_div n.val 4
    unfold decode
    have hvalid : (encode n).val % 64 < 4 ∧ (encode n).val / 64 < 4 := by
      change (n.val % 4 + 64 * (n.val / 4)) % 64 < 4 ∧
        (n.val % 4 + 64 * (n.val / 4)) / 64 < 4
      omega
    rw [dif_pos hvalid]
    apply congrArg some
    apply Fin.ext
    change (n.val % 4 + 64 * (n.val / 4)) % 64 +
      4 * ((n.val % 4 + 64 * (n.val / 4)) / 64) = n.val
    omega

/-- The core circuit accesses only these two gates and literal sources. -/
private structure Gates (m : Type → Type) (α : Type) where
  literal : Affine → α
  comp : α → α → m α
  swap : α → m α

private def affineGates : Gates Id Affine where
  literal := id
  comp left right := pure (FiniteAffine.comp left right)
  swap word := pure (HalfwordControl.swap word)

private def digit (a : Fin 4) : Affine := constant (a, 0, 0)
private def translate (a : Fin 4) : Affine := ⟨(1, 0, 0), (a, 0, 0)⟩

private def lower [Monad m] (g : Gates m α) (x : α) : m α :=
  g.comp x (g.literal (digit 0))

private def liftShift [Monad m] (g : Gates m α) (translation : Affine) (x : α) : m α := do
  let high ← g.swap x
  let translated ← g.comp (g.literal translation) high
  g.swap translated

private def pack [Monad m] (g : Gates m α) (lo hi : α) : m α := do
  let upper ← liftShift g (translate 1) lo
  let lower ← g.swap hi
  g.comp upper lower

private def addDigit [Monad m] (g : Gates m α) (x y : α) : m α := do
  let upper ← liftShift g (translate 1) x
  g.comp upper y

/-- The output is a lower digit, by the identity 1 + (x + a)^3. -/
private def indicator [Monad m] (g : Gates m α) (x : α) (a : Fin 4) : m α := do
  let difference ← g.comp (g.literal (translate a)) x
  let high ← g.swap difference
  let square ← g.comp high difference
  let cube ← g.comp high square
  g.comp (g.literal (translate 1)) cube

private def encodeWith [Monad m] (g : Gates m α) (exchange : α → m α) (x : α) : m α := do
  let mask := g.literal ⟨(1, 0, 0), (0, 0, 0)⟩
  let lo ← g.comp mask x
  let exchanged ← exchange x
  let hi ← g.comp mask exchanged
  pack g lo hi

private def decodeWith [Monad m] (g : Gates m α) (exchange : α → m α) (x : α) : m α := do
  let lo ← lower g x
  let high ← g.swap x
  let hi ← lower g high
  let routed ← exchange hi
  let loUnit ← liftShift g ⟨(1, 1, 1), (1, 1, 1)⟩ lo
  g.comp loUnit routed

def encodeCircuit (x : Affine) : Affine :=
  encodeWith affineGates (fun word => pure (AxisTermLocality.exchangeFirstTwo word)) x

def decodeCircuit (x : Affine) : Affine :=
  decodeWith affineGates (fun word => pure (AxisTermLocality.exchangeFirstTwo word)) x

/-- The original packed-word representation of a four-bit code. -/
def raw (n : Fin 16) : Word := Fin.castLE (by decide) n

/-- Both standalone converters agree with the interface maps on all 16 codes. -/
theorem codec_circuits (n : Fin 16) :
    affineCode (encodeCircuit (affineCode.symm (raw n))) = encode n ∧
    affineCode (decodeCircuit (affineCode.symm (encode n))) = raw n := by
  revert n
  decide +kernel

/-- Axis locality rules out a standalone encoder and decoder in the
uncrossed language, even if XOR is made available. -/
theorem codec_requires_exchange (t : AxisTermLocality.WordTerm Unit) :
    (¬ ∀ n : Fin 16,
      t.eval (fun _ => affineCode.symm (raw n)) = affineCode.symm (encode n)) ∧
    (¬ ∀ n : Fin 16,
      t.eval (fun _ => affineCode.symm (encode n)) = affineCode.symm (raw n)) := by
  constructor
  · intro h
    have same := t.eval_axis_congr 0
      (fun _ => affineCode.symm (raw 0)) (fun _ => affineCode.symm (raw 4))
      (fun _ => rfl)
    rw [h 0, h 4] at same
    have impossible : (0 : Fin 4) = 1 := congrArg Prod.fst same
    exact (by decide : (0 : Fin 4) ≠ 1) impossible
  · intro h
    have same := t.eval_axis_congr 1
      (fun _ => affineCode.symm (encode 0)) (fun _ => affineCode.symm (encode 4))
      (fun _ => rfl)
    rw [h 0, h 4] at same
    have impossible : (0 : Fin 4) = 1 := congrArg Prod.snd same
    exact (by decide : (0 : Fin 4) ≠ 1) impossible

/-- ROM entries fixed at wiring time, listed in state and symbol order. -/
private def coefficients : Vector (Vector (Fin 16 × Fin 16) 4) 6 :=
  #v[#v[(0, 7), (0, 6), (0, 5), (1, 8)],
     #v[(4, 10), (1, 10), (0, 10), (1, 8)],
     #v[(2, 7), (4, 5), (2, 5), (4, 7)],
     #v[(4, 8), (3, 10), (1, 9), (3, 8)],
     #v[(2, 5), (5, 10), (5, 5), (4, 11)],
     #v[(0, 13), (4, 10), (3, 5), (0, 10)]]

private def lowDigit (n : Fin 16) : Fin 4 := ⟨n.val % 4, Nat.mod_lt _ (by decide)⟩
private def highDigit (n : Fin 16) : Fin 4 := ⟨n.val / 4, by have := n.isLt; omega⟩

private def accumulate [Monad m] (g : Gates m α) (flag acc : α) (c : Fin 4) : m α := do
  let weighted ← g.comp flag (g.literal (digit c))
  addDigit g weighted acc

/-- The induction indices of the folds are wiring indices. No branch or
literal address depends on either input word. -/
private def coreWith [Monad m] (g : Gates m α) (state symbol : α) : m (α × α) := do
  let stateLo ← lower g state
  let swapped ← g.swap state
  let stateHi ← lower g swapped
  let lows ← Vector.ofFnM (indicator g stateLo)
  let highIndicator (i : Fin 2) : m α := do
    let flag ← indicator g stateHi (Fin.castLE (by decide) i)
    g.swap flag
  let highs ← Vector.ofFnM highIndicator
  let symbols ← Vector.ofFnM (indicator g symbol)
  let z := g.literal (digit 0)
  let rowStep (acc : α × α × α × α) (q : Fin 6) : m (α × α × α × α) := do
    let q4 : Fin 16 := Fin.castLE (by decide) q
    let h : Fin 2 := ⟨q.val / 4, by have := q.isLt; omega⟩
    let flag ← g.comp (highs.get h) (lows.get (lowDigit q4))
    let stateFlag ← g.swap flag
    let cellStep : (α × α × α × α) → Fin 4 → m (α × α × α × α) :=
      fun (nl, nh, ol, oh) s => do
        let bit ← g.comp stateFlag (symbols.get s)
        let mask ← g.swap bit
        let (n, o) := (coefficients.get q).get s
        let nl' ← accumulate g mask nl (lowDigit n)
        let nh' ← accumulate g mask nh (highDigit n)
        let ol' ← accumulate g mask ol (lowDigit o)
        let oh' ← accumulate g mask oh (highDigit o)
        pure (nl', nh', ol', oh')
    List.foldlM cellStep acc (List.finRange 4)
  let (nextLo, nextHi, opLo, opHi) ← List.foldlM rowStep (z, z, z, z) (List.finRange 6)
  let next ← pack g nextLo nextHi
  let opcode ← pack g opLo opHi
  pure (next, opcode)

/-- Fixed two-output circuit with no cross-axis gate. -/
def selectWords (state symbol : Affine) : Affine × Affine :=
  coreWith affineGates state symbol

/-- The typed boundary supplies a recoded state and an ordinary symbol. -/
def lookup (q : Fin 6) (s : Fin 4) : Word × Word :=
  let (next, opcode) := selectWords
    (affineCode.symm (encode (Fin.castLE (by decide) q)))
    (affineCode.symm (Fin.castLE (by decide) s))
  (affineCode next, affineCode opcode)

def referenceWords (q : Fin 6) (s : Fin 4) : Word × Word :=
  let program := compile biTagReference (by decide)
  (program.wordTable.get q).get s

def recodeWords (p : Word × Word) : Option (Word × Word) :=
  if h : p.1.val < 16 ∧ p.2.val < 16 then
    some (encode ⟨p.1.val, h.1⟩, encode ⟨p.2.val, h.2⟩)
  else none

/-- Every real ROM entry fits the recoded domain, and both emitted words
agree with its encoding. The reference table is outside the circuit. -/
theorem lookup_correct (q : Fin 6) (s : Fin 4) :
    some (lookup q s) = recodeWords (referenceWords q s) := by
  fin_cases q <;> fin_cases s <;> decide +kernel

end D5.S3.Quantum.Algebra.AffineWalsh.AxisRecoding
