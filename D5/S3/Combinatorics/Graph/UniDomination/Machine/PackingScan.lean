/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PackingScan
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Packing Scan for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixParser
import Mathlib.Data.List.OfFn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram
open Complexity.StackMachine (Registers branch)

/-- Combine one row of the matrix with the covered-vertex mask. A selected
    adjacency bit may claim a vertex only if its mask bit is still false. -/
def mergeRow (selected : Bool) : Word → Word → Option Word
  | [], [] => some []
  | covered :: mask, edge :: row =>
    let hit := selected && edge
    if covered && hit then none
    else (mergeRow selected mask row).map (fun tail => (covered || hit) :: tail)
  | _, _ => none

def rowScan (selected : Bool) : Program 6 (Fin 7) where
  start := 0
  code q :=
    if q = 0 then .pop 4 5 1 2
    else if q = 1 then .pop 0 6 3 (if selected then 4 else 3)
    else if q = 2 then .pop 0 6 4 (if selected then 6 else 4)
    else if q = 3 then .push 5 false 0
    else if q = 4 then .push 5 true 0
    else .halt (q = 5)

private theorem exec_rowScan (selected : Bool) (mask row rest : Word)
    (hsize : mask.length = row.length) (r : R) (hmask : r 4 = mask)
    (hmatrix : r 0 = row ++ rest) :
    ∃ t out, t ≤ 3 * mask.length + 2 ∧
      Exec (rowScan selected) 0 r t ((mergeRow selected mask row).isSome, out) ∧
      ∀ bits, mergeRow selected mask row = some bits →
        out = StackMachine.set (StackMachine.set (StackMachine.set r 4 []) 0 rest) 5 (bits.reverse ++ r 5) := by
  induction mask generalizing row r with
  | nil =>
    have hrow : row = [] := by simpa using hsize.symm
    subst row
    have hput : StackMachine.set r 4 [] = r := by
      rw [← hmask, StackWords.set_unchanged]
    have h : Exec (rowScan selected) 0 r 2 (true, r) := by
      apply Exec.next (q' := 5) (r' := r)
      · simp [StackProgram.step, rowScan, hmask, branch, hput]
      · exact .halt rfl
    refine ⟨2, r, by simp, h, ?_⟩
    intro bits hb
    have hbits : bits = [] := by simpa [mergeRow] using hb.symm
    subst bits
    have hr : r 0 = rest := by simpa using hmatrix
    simp [hput, ← hr]
  | cons covered mask ih =>
    cases row with
    | nil => simp at hsize
    | cons edge row =>
      let s := StackMachine.set r 4 mask
      let u := StackMachine.set s 0 (row ++ rest)
      let hit := selected && edge
      have hs : StackProgram.step (rowScan selected) 0 r =
          .inr ((if covered then 2 else 1), s) := by
        cases covered <;> simp [StackProgram.step, rowScan, hmask, branch, s, StackMachine.set]
      have hread : s 0 = edge :: (row ++ rest) := by simpa [s, StackMachine.set] using hmatrix
      have hu : StackProgram.step (rowScan selected) (if covered then 2 else 1) s =
          .inr ((if covered && hit then 6 else if covered || hit then 4 else 3), u) := by
        cases covered <;> cases edge <;> cases selected <;>
          simp [StackProgram.step, rowScan, hread, branch, u, hit, StackMachine.set]
      have hmerge : mergeRow selected (covered :: mask) (edge :: row) =
          (if (covered && hit) = true then none
          else (mergeRow selected mask row).map (fun tail => (covered || hit) :: tail)) := rfl
      by_cases hc : (covered && hit) = true
      · have h : Exec (rowScan selected) 0 r 3 (false, u) :=
          .next hs (.next (by simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hu) (.halt (by rfl)))
        refine ⟨3, u, by simp; omega, ?_, ?_⟩
        · simpa only [hmerge, hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_map] using h
        · intro bits hb
          simp [hmerge, hc] at hb
      · let v := StackMachine.set u 5 ((covered || hit) :: u 5)
        have hv : StackProgram.step (rowScan selected) (if covered || hit then 4 else 3) u =
            .inr (0, v) := by
          cases hb : covered || hit <;> simp [StackProgram.step, rowScan, v, StackMachine.set, hb]
        obtain ⟨t, out, ht, hnext, hout⟩ := ih row (by simpa using hsize) v
          (by simp [v, u, s, StackMachine.set]) (by simp [v, u, StackMachine.set])
        have h : Exec (rowScan selected) 0 r (t + 3)
            ((mergeRow selected mask row).isSome, out) :=
          .next hs (.next (by simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hu) (.next hv hnext))
        refine ⟨t + 3, out, by simp; omega, ?_, ?_⟩
        · simpa only [hmerge, hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_map] using h
        · intro bits hb
          cases hm : mergeRow selected mask row with
          | none => simp only [hmerge, hc, Bool.false_eq_true, ↓reduceIte, hm, Option.map_none] at hb
                    cases hb
          | some tail =>
            have hbits : (covered || hit) :: tail = bits := by
              simpa only [hmerge, hc, Bool.false_eq_true, ↓reduceIte, hm, Option.map_some, Option.some.injEq] using hb
            subst bits
            rw [hout tail hm]
            funext j
            by_cases h₀ : j = 0
            · subst j; simp [StackMachine.set]
            · by_cases h₄ : j = 4
              · subst j; simp [StackMachine.set]
              · by_cases h₅ : j = 5
                · subst j; simp [v, u, s, StackMachine.set, List.reverse_cons, List.append_assoc]
                · simp [v, u, s, StackMachine.set, h₀, h₄, h₅]

def scanRow (selected : Bool) := seq (rowScan selected) (StackWords.transfer (k := 6) 5 4)
def scanRowEncoding := (Encoding.fin 6).sum (Encoding.fin 3)

private theorem mergeRow_length (selected : Bool) (mask row bits : Word)
    (h : mergeRow selected mask row = some bits) : bits.length = mask.length := by
  induction mask generalizing row bits with
  | nil =>
    cases row <;> simp_all [mergeRow]
  | cons b mask ih =>
    cases row with
    | nil => simp [mergeRow] at h
    | cons e row =>
      simp only [mergeRow] at h
      split at h
      · simp at h
      · cases htail : mergeRow selected mask row with
        | none => simp [htail] at h
        | some tail =>
          simp only [htail, Option.map_some, Option.some.injEq] at h
          subst bits
          simp [ih _ _ htail]

theorem exec_scanRow (selected : Bool) (mask row rest : Word)
    (hsize : mask.length = row.length) (r : R) (hmask : r 4 = mask)
    (hmatrix : r 0 = row ++ rest) (hwork : r 5 = []) :
    ∃ t out, t ≤ 5 * mask.length + 4 ∧
      Exec (scanRow selected) (scanRow selected).start r t
        ((mergeRow selected mask row).isSome, out) ∧
      ∀ bits, mergeRow selected mask row = some bits →
        out = StackMachine.set (StackMachine.set r 0 rest) 4 bits := by
  obtain ⟨t, out, ht, he, hout⟩ := exec_rowScan selected mask row rest hsize r hmask hmatrix
  cases hm : mergeRow selected mask row with
  | none =>
    have hf := exec_seq_failure (rowScan selected) (StackWords.transfer (k := 6) 5 4)
      (by simpa [hm] using he)
    exact ⟨t, out, by omega, hf, by simp⟩
  | some bits =>
    rw [hm, hout bits hm] at he
    let s := StackMachine.set (StackMachine.set (StackMachine.set r 4 []) 0 rest) 5 (bits.reverse ++ r 5)
    have h₅ : s 5 = bits.reverse := by simp [s, StackMachine.set, hwork]
    have h₄ : s 4 = [] := by simp [s, StackMachine.set]
    have htransfer := StackWords.exec_transfer (k := 6) 5 4 (by decide) s
    have hh := exec_seq (rowScan selected) (StackWords.transfer (k := 6) 5 4) he htransfer
    have ho : StackMachine.set (StackMachine.set s 5 []) 4 ((s 5).reverse ++ s 4) =
        StackMachine.set (StackMachine.set r 0 rest) 4 bits := by
      rw [h₅, h₄, List.reverse_reverse, List.append_nil]
      funext j
      by_cases h₀ : j = 0
      · subst j; simp [s, StackMachine.set]
      · by_cases h₄ : j = 4
        · subst j; simp [StackMachine.set]
        · by_cases h₅ : j = 5
          · subst j; simp [StackMachine.set, hwork]
          · simp [s, StackMachine.set, h₀, h₄, h₅]
    rw [ho] at hh
    have hlen := mergeRow_length _ _ _ _ hm
    refine ⟨_, _, ?_, hh, ?_⟩
    · simp [h₅, hlen]; omega
    · intro outBits hb
      cases Option.some.inj hb
      rfl

def mergeRows (mask : Word) : List (Bool × Word) → Option Word
  | [] => some mask
  | (selected, row) :: rows => (mergeRow selected mask row).bind fun bits => mergeRows bits rows

def scanSelected (selected : Bool) := seq (pop (k := 6) 1) (scanRow selected)

def scanBody := peekCase (k := 6) 1 (stop 6 false) (scanSelected false) (scanSelected true)
def scanBodyEncoding := Encoding.unit.sum
  (Encoding.unit.sum ((Encoding.bool.sum scanRowEncoding).sum (Encoding.bool.sum scanRowEncoding)))

def scanRows := whileCounter (k := 6) 3 scanBody
def scanRowsEncoding := Encoding.bool.sum scanBodyEncoding

private theorem exec_scanBody (selected : Bool) (mask row rest sels : Word)
    (hsize : mask.length = row.length) (r : R) (hmask : r 4 = mask)
    (hmatrix : r 0 = row ++ rest) (hwork : r 5 = []) (hsel : r 1 = selected :: sels) :
    ∃ t out, t ≤ 5 * mask.length + 7 ∧
      Exec scanBody scanBody.start r t ((mergeRow selected mask row).isSome, out) ∧
      ∀ bits, mergeRow selected mask row = some bits →
        out = StackMachine.set (StackMachine.set (StackMachine.set r 1 sels) 0 rest) 4 bits := by
  let s := StackMachine.set r 1 sels
  have hp : Exec (pop (k := 6) 1) (pop (k := 6) 1).start r 2 (true, s) := by
    simpa [pop, hsel, s] using exec_pop (k := 6) 1 r
  obtain ⟨t, out, ht, he, ho⟩ := exec_scanRow selected mask row rest hsize s
    (by simpa [s] using hmask) (by simpa [s] using hmatrix) (by simpa [s] using hwork)
  have h := exec_seq (pop (k := 6) 1) (scanRow selected) hp he
  refine ⟨2 + t + 1, out, by omega, ?_, ho⟩
  cases selected with
  | false => exact exec_peekCase_zero _ _ _ _ hsel h
  | true => exact exec_peekCase_one _ _ _ _ hsel h

theorem exec_scanRows (n : Nat) (rows : List (Bool × Word)) (mask rest : Word) (r : R)
    (hsize : mask.length = n) (hrows : ∀ x ∈ rows, x.2.length = n)
    (hmask : r 4 = mask) (hmatrix : r 0 = (rows.map Prod.snd).flatten ++ rest)
    (hwork : r 5 = []) (hsel : r 1 = rows.map Prod.fst)
    (hcnt : r 3 = List.replicate rows.length true) :
    ∃ t out, t ≤ rows.length * (5 * n + 8) + 2 ∧
      Exec scanRows scanRows.start r t ((mergeRows mask rows).isSome, out) ∧
      ∀ bits, mergeRows mask rows = some bits →
        out = StackMachine.set (StackMachine.set (StackMachine.set (StackMachine.set r 0 rest)
          1 []) 3 []) 4 bits := by
  induction rows generalizing mask r with
  | nil =>
    have h₃ : r 3 = [] := by simpa using hcnt
    have h₀ : r 0 = rest := by simpa using hmatrix
    have h₁ : r 1 = [] := by simpa using hsel
    refine ⟨2, r, by simp, exec_whileCounter_done 3 scanBody r h₃, ?_⟩
    intro bits hbits
    have he : mask = bits := Option.some.inj hbits
    subst bits
    have h0 : StackMachine.set r 0 rest = r := by rw [← h₀, StackWords.set_unchanged]
    have h1 : StackMachine.set r 1 [] = r := by rw [← h₁, StackWords.set_unchanged]
    have h3 : StackMachine.set r 3 [] = r := by rw [← h₃, StackWords.set_unchanged]
    rw [h0, h1, h3, ← hmask, StackWords.set_unchanged]
  | cons x rows ih =>
    obtain ⟨selected, row⟩ := x
    let s := StackMachine.set r 3 (List.replicate rows.length true)
    have h₃ : r 3 = true :: List.replicate rows.length true := by simpa [List.replicate_succ] using hcnt
    have hs₁ : s 1 = selected :: rows.map Prod.fst := by simpa [s] using hsel
    have hs₀ : s 0 = row ++ ((rows.map Prod.snd).flatten ++ rest) := by
      simpa [s, List.append_assoc] using hmatrix
    have hs₅ : s 5 = [] := by simpa [s] using hwork
    obtain ⟨t, mid, ht, he, ho⟩ := exec_scanBody selected mask row
      ((rows.map Prod.snd).flatten ++ rest) (rows.map Prod.fst)
      (hsize.trans (hrows _ List.mem_cons_self).symm) s
      (by simpa [s] using hmask) hs₀ hs₅ hs₁
    rw [hsize] at ht
    cases hmerge : mergeRow selected mask row with
    | none =>
      have he' : Exec scanBody scanBody.start s t (false, mid) := by simpa [hmerge] using he
      have hf := exec_whileCounter_failure 3 scanBody h₃ he'
      refine ⟨t + 1, mid, ?_, ?_, ?_⟩
      · rw [List.length_cons, Nat.succ_mul]; omega
      · simpa [scanRows, whileCounter, mergeRows, hmerge] using hf
      · simp [mergeRows, hmerge]
    | some next =>
      let u := StackMachine.set (StackMachine.set (StackMachine.set s 1 (rows.map Prod.fst)) 0
        ((rows.map Prod.snd).flatten ++ rest)) 4 next
      have hu : mid = u := ho next hmerge
      have he' : Exec scanBody scanBody.start s t (true, u) := by simpa [hmerge, hu] using he
      have hnext : next.length = n := (mergeRow_length _ _ _ _ hmerge).trans hsize
      obtain ⟨v, out, hv, hr, hout⟩ := ih next u hnext
        (by intro y hy; exact hrows y (List.mem_cons_of_mem _ hy))
        (by simp [u]) (by simp [u]) (by simpa [u, s] using hwork)
        (by simp [u]) (by simp [u, s])
      have h := exec_whileCounter_next 3 scanBody h₃ he' hr
      refine ⟨t + v + 1, out, ?_, ?_, ?_⟩
      · rw [List.length_cons, Nat.succ_mul]; omega
      · simpa [scanRows, whileCounter, mergeRows, hmerge] using h
      · intro bits hb
        rw [hout bits (by simpa [mergeRows, hmerge] using hb)]
        funext j
        fin_cases j <;> simp [u, s]

def prepareCoverage := seq copyOrder (StackWords.copy (k := 6) 1 4 6)
def prepareCoverageEncoding := StackWords.copyMapEncoding.sum StackWords.copyMapEncoding
def packingProgram := seq prepareCoverage scanRows
def packingEncoding := prepareCoverageEncoding.sum scanRowsEncoding

theorem exec_packingProgram (n : Nat) (rows : List (Bool × Word)) (cert : Word)
    (hcnt : rows.length = n) (hsel : rows.map Prod.fst = cert)
    (hrows : ∀ x ∈ rows, x.2.length = n) :
    ∃ t out, t ≤ n * (5 * n + 8) + 10 * n + 14 ∧
      Exec packingProgram packingProgram.start (parsed n (rows.map Prod.snd).flatten cert) t
        ((mergeRows cert rows).isSome, out) ∧
      ∀ bits, mergeRows cert rows = some bits →
        out = StackMachine.set (parsed n [] []) 4 bits := by
  let r := parsed n (rows.map Prod.snd).flatten cert
  let s := StackMachine.set r 3 (List.replicate n true)
  let u := StackMachine.set s 4 cert
  have hcert : cert.length = n := by rw [← hsel, List.length_map, hcnt]
  have h₃ : r 3 = [] := rfl
  have h₆ : r 6 = [] := rfl
  have hs₄ : s 4 = [] := rfl
  have hs₁ : s 1 = cert := rfl
  have hs₆ : s 6 = [] := rfl
  have hc : Exec copyOrder copyOrder.start r (5 * n + 6) (true, s) := by
    simpa [copyOrder, StackWords.copy, StackWords.copyMap, StackWords.clear, seq, h₃, r, s] using
      StackWords.exec_copy (k := 6) 2 3 6 (by decide) (by decide) (by decide) r h₆
  have hd : Exec (StackWords.copy (k := 6) 1 4 6) (StackWords.copy (k := 6) 1 4 6).start
      s (5 * n + 6) (true, u) := by
    simpa [StackWords.copy, StackWords.copyMap, StackWords.clear, seq, hs₄, hs₁, hcert, u] using
      StackWords.exec_copy (k := 6) 1 4 6 (by decide) (by decide) (by decide) s hs₆
  have he := exec_seq copyOrder (StackWords.copy (k := 6) 1 4 6) hc hd
  have hu₀ : u 0 = (rows.map Prod.snd).flatten := rfl
  have hu₁ : u 1 = cert := rfl
  have hu₃ : u 3 = List.replicate n true := rfl
  obtain ⟨t, out, ht, hr, ho⟩ := exec_scanRows n rows cert [] u hcert hrows (by rfl)
    (by simpa using hu₀) (by rfl) (hu₁.trans hsel.symm) (by rw [hu₃, hcnt])
  rw [hcnt] at ht
  refine ⟨_, out, by omega, exec_seq prepareCoverage scanRows he hr, ?_⟩
  intro bits hb
  rw [ho bits hb]
  funext j
  fin_cases j <;> rfl

end GraphDomination45946.MachineVerifier
