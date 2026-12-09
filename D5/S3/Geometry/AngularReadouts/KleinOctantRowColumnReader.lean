/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRowColumnReader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRowColumnReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed bounded-index query reads a three-numerator column and its denominator bit from a raw paired tape, including the two initial padding columns. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRowWindows

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRowColumnReader
set_option autoImplicit false

open Complexity StackTableauEmitter NumExpr
open KleinOctantRowWindows KleinOctantPinQueries KleinOctantFrameProbe KleinOctantHeaderTags
open KleinOctantBinaryGrid KleinOctantCertificateReadback KleinOctantPermissionReader KleinOctantSynchronousRows
open TernaryCarryWindow TernarySupportTransfer
variable {n : ℕ}

def readDigit (address : NumExpr n) (next : Digit → ClauseProgram n) : ClauseProgram n :=
  .ifInput address .skip (next 0) (next 1)

private theorem read_at (address : NumExpr n) (next : Digit → ClauseProgram n)
    (xs : Word) (env : Env n) (d : Digit) (found : xs[address.eval env]?=some (finTwoEquiv d)) :
    (readDigit address next).emit xs env=(next d).emit xs env := by
  rw [readDigit,ClauseProgram.emit,found]
  fin_cases d <;> rfl

def numeratorAddress (m b cell digit : NumExpr n) :=
  track (add (add (mul (const 2) (fileSize m b)) (const 1)) (add digit (mul b cell))) 0

def denominatorAddress (m b digit : NumExpr n) :=
  let start := add (add (add (fileSize m b) (const 1)) (add (add m (const 1)) b)) (const 1)
  track (add start digit) 0

def readColumn (m b : NumExpr n) (cells : Fin 3 → NumExpr n) (digit : NumExpr n)
    (next : Col → ClauseProgram n) :=
  readDigit (numeratorAddress m b (cells 0) digit) fun x =>
  readDigit (numeratorAddress m b (cells 1) digit) fun y =>
  readDigit (numeratorAddress m b (cells 2) digit) fun z =>
  readDigit (denominatorAddress m b digit) fun d => next ⟨![x,y,z],d⟩

theorem read_column (m b : NumExpr n) (cells : Fin 3 → NumExpr n) (digit : NumExpr n)
    (next : Col → ClauseProgram n) (a : File) (w : Witness a) (r : Row a.first)
    (h : Fin a.second) (env : Env n) (hm : m.eval env=a.first) (hb : b.eval env=a.second)
    (hc : ∀ j, (cells j).eval env=(cellIndex (lines r j)).val) (hh : digit.eval env=h.val) :
    (readColumn m b cells digit next).emit (tags 3 (packet a w)) env=
      (next (columns a w r h)).emit (tags 3 (packet a w)) env := by
  have cell (j) : (tags 3 (packet a w))[(numeratorAddress m b (cells j) digit).eval env]?=
      some (finTwoEquiv (w h (lines r j))) := by
    simp only [numeratorAddress,track,fileSize,NumExpr.eval,hm,hb,hc,hh,Nat.add_zero,data_at]
    exact packet_bit a w (lines r j) h
  have target : (tags 3 (packet a w))[(denominatorAddress m b digit).eval env]?=
      some (finTwoEquiv (den a h)) := by
    simp only [denominatorAddress,track,fileSize,NumExpr.eval,hm,hb,hh,Nat.add_zero,data_at]
    exact body_den a (certificate w) h
  rw [readColumn,read_at _ _ _ _ _ (cell 0),read_at _ _ _ _ _ (cell 1),
    read_at _ _ _ _ _ (cell 2),read_at _ _ _ _ _ target]
  have eq : (![w h (lines r 0),w h (lines r 1),w h (lines r 2)] : Fin 3 → Digit)=
      fun j => w h (lines r j) := by funext j; fin_cases j <;> rfl
  rw [eq]
  rfl

/-- Addresses zero and one supply the two virtual incoming columns. -/
def readPadded (m b : NumExpr n) (cells : Fin 3 → NumExpr n) (k : NumExpr n)
    (next : Col → ClauseProgram n) : ClauseProgram n :=
  .ifLe k (const 1) (next empty) (readColumn m b cells (sub k (const 2)) next)

theorem read_padded (m b : NumExpr n) (cells : Fin 3 → NumExpr n) (k : NumExpr n)
    (next : Col → ClauseProgram n) (a : File) (w : Witness a) (r : Row a.first)
    (env : Env n) (hm : m.eval env=a.first) (hb : b.eval env=a.second)
    (hc : ∀ j, (cells j).eval env=(cellIndex (lines r j)).val) (hk : k.eval env<a.second+2) :
    (readPadded m b cells k next).emit (tags 3 (packet a w)) env=
      (next (padded (columns a w r) (k.eval env))).emit (tags 3 (packet a w)) env := by
  rw [readPadded,ClauseProgram.emit]
  cases eq : k.eval env with
  | zero => rfl
  | succ v =>
    cases v with
    | zero => rfl
    | succ h =>
      have bound : h<a.second := by omega
      simp only [NumExpr.eval,padded,dite_eq_left bound]
      apply read_column _ _ _ _ _ _ _ _ ⟨h,bound⟩ _ hm hb hc
      simp [NumExpr.eval,eq]


end D5.S3.Geometry.AngularReadouts.KleinOctantRowColumnReader
