/- GID: D5/S3/Geometry/AngularReadouts/SingleWindowRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SingleWindowRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual single-window states have rational compatibility ranks 25, 14 and 14; integer row identities provide matching separated factorizations. -/
import D5.S3.Geometry.AngularReadouts.SingleWindowStates
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Geometry.AngularReadouts.SingleWindowRank
open SingleWindowStates
set_option autoImplicit false

def hit (t : Fin 9) (s u : State) := decide (∃ x : Fin 9, contains s x=true ∧ contains u (t-x)=true)
def table (t : Fin 9) : Matrix State State ℚ := fun s u => if hit t s u then 1 else 0

/-- A sparse integer linear combination; indices refer to the selected rows. -/
private abbrev Recipe (n : ℕ) := List (ℤ × Fin n)

private def linear {n : ℕ} (ls : Recipe n) (v : Fin n → ℤ) : ℤ :=
  (ls.map (fun e => e.1 * v e.2)).sum

private def coefficient {n : ℕ} (ls : Recipe n) (i : Fin n) : ℚ :=
  ((ls.map (fun e => if e.2=i then e.1 else 0)).sum : ℤ)

private theorem cast_linear {n : ℕ} (ls : Recipe n) (v : Fin n → ℤ) :
    (linear ls v : ℚ) = ∑ i, coefficient ls i * (v i : ℚ) := by
  induction ls with
  | nil => simp [linear,coefficient]
  | cons e es ih =>
    simpa [linear,coefficient,add_mul,Finset.sum_add_distrib,apply_ite] using
      congrArg (fun z : ℚ => (e.1 : ℚ)*(v e.2 : ℚ)+z) ih

/-- The stored bit rows are checked against semantic residue compatibility below. -/

private def bits0 (i : State) := (#[86594197, 105749286, 124640183, 126753848, 128933565, 131047230, 133177280, 133783509, 134062054, 134078455, 134094840, 134193150, 134209535, 134209536, 134214293, 134216486, 134216631, 134216760, 134217534, 134217663, 134217664, 134217685, 134217702, 134217720, 134217725, 134217726, 134217727] : Array ℕ)[i.val]!
private def pick0 (i : Fin 25) := (#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26] : Array State)[i.val]!

private def expand0 (i : State) : Recipe 25 :=
  (#[
    [(1, 0)],
    [(1, 1)],
    [(1, 2)],
    [(1, 3)],
    [(1, 4)],
    [(1, 5)],
    [(1, 6)],
    [(1, 7)],
    [(1, 8)],
    [(1, 9)],
    [(1, 10)],
    [(1, 11)],
    [(1, 12)],
    [(1, 13)],
    [(1, 14)],
    [(1, 15)],
    [(1, 16)],
    [(1, 17)],
    [(1, 18)],
    [(1, 8), (-1, 9), (-1, 11), (1, 12), (-1, 15), (1, 16), (1, 18)],
    [(1, 19)],
    [(1, 20)],
    [(1, 21)],
    [(1, 22)],
    [(1, 8), (-1, 9), (-1, 11), (1, 12), (-1, 19), (1, 20), (1, 22)],
    [(1, 23)],
    [(1, 24)]] : Array (Recipe 25))[i.val]!

private def invert0 (i : Fin 25) : Recipe 25 :=
  (#[
    [(-1, 23), (1, 24)],
    [(-1, 8), (1, 9), (1, 11), (-1, 12), (1, 19), (-1, 20), (-1, 22), (1, 24)],
    [(1, 8), (-1, 9), (-1, 11), (1, 12), (-1, 19), (1, 20), (1, 23), (-1, 24)],
    [(1, 8), (-1, 9), (-1, 11), (1, 12), (-1, 21), (1, 23)],
    [(-1, 8), (1, 9), (1, 11), (-1, 12)],
    [(-1, 19), (1, 21), (1, 22), (-1, 23)],
    [(-1, 8), (1, 9), (1, 11), (-1, 12), (1, 15), (-1, 16), (-1, 18), (1, 24)],
    [(1, 8), (-1, 9), (-1, 11), (1, 12), (-1, 15), (1, 16), (1, 23), (-1, 24)],
    [(-1, 1), (1, 2), (1, 3), (-1, 4), (-1, 6), (1, 7), (2, 8), (-2, 9), (-1, 11), (1, 12), (-1, 17), (1, 18), (1, 22), (-1, 23)],
    [(1, 1), (-1, 2), (-1, 3), (1, 4), (1, 6), (-1, 7), (-2, 8), (2, 9), (1, 11), (-1, 12)],
    [(-1, 15), (1, 18), (1, 21), (-1, 23)],
    [(1, 1), (-1, 2), (-1, 3), (1, 4), (1, 6), (-1, 7), (-1, 8), (1, 9), (-1, 14), (1, 16), (1, 17), (-1, 18), (1, 20), (-1, 21), (-1, 22), (2, 23), (-1, 24)],
    [(-1, 1), (1, 2), (1, 3), (-1, 4), (-1, 6), (1, 7), (1, 8), (-1, 9), (-1, 13), (1, 14), (1, 15), (-1, 16), (1, 19), (-1, 20), (-1, 23), (1, 24)],
    [(-1, 12), (1, 24)],
    [(-1, 11), (1, 12), (1, 23), (-1, 24)],
    [(1, 6), (-1, 7), (-1, 10), (1, 12), (-1, 19), (1, 20), (1, 22), (-1, 24)],
    [(-1, 6), (1, 7), (1, 11), (-1, 12), (1, 19), (-1, 20), (-1, 23), (1, 24)],
    [(-1, 8), (1, 11), (1, 21), (-1, 23)],
    [(-1, 6), (1, 8), (1, 10), (-1, 11), (1, 19), (-1, 21), (-1, 22), (1, 23)],
    [(1, 1), (-1, 2), (-1, 5), (1, 12), (-1, 15), (1, 16), (1, 18), (-1, 24)],
    [(-1, 1), (1, 2), (1, 11), (-1, 12), (1, 15), (-1, 16), (-1, 23), (1, 24)],
    [(-1, 3), (1, 5), (1, 10), (-1, 11), (1, 17), (-1, 18), (-1, 22), (1, 23)],
    [(-1, 1), (1, 5), (1, 8), (-1, 11), (1, 15), (-1, 18), (-1, 21), (1, 23)],
    [(-1, 0), (1, 2), (1, 3), (-1, 5), (1, 7), (-1, 8), (-1, 10), (2, 11), (-1, 12), (1, 14), (-1, 16), (-1, 17), (1, 18), (-1, 20), (1, 21), (1, 22), (-2, 23), (1, 24)],
    [(1, 0), (1, 1), (-1, 2), (1, 6), (-1, 7), (-1, 11), (1, 12), (1, 13), (-1, 14), (-1, 15), (1, 16), (-1, 19), (1, 20), (1, 23), (-1, 24)]] : Array (Recipe 25))[i.val]!

private def bits3 (i : State) := (#[126753848, 134217664, 134217720, 128933565, 128933565, 134217725, 134216486, 134217534, 134217702, 134217726, 134217663, 134217727, 134217727, 134062054, 134193150, 134217702, 134217726, 134209535, 134217727, 134217727, 134217702, 134217726, 134217702, 134217727, 134217727, 134217727, 134217727] : Array ℕ)[i.val]!
private def pick3 (i : Fin 14) := (#[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17] : Array State)[i.val]!

private def expand3 (i : State) : Recipe 14 :=
  (#[
    [(1, 0)],
    [(1, 1)],
    [(1, 2)],
    [(1, 3)],
    [(1, 3)],
    [(1, 4)],
    [(1, 5)],
    [(1, 6)],
    [(1, 7)],
    [(1, 8)],
    [(1, 9)],
    [(1, 10)],
    [(1, 10)],
    [(1, 11)],
    [(1, 12)],
    [(1, 7)],
    [(1, 8)],
    [(1, 13)],
    [(1, 10)],
    [(1, 10)],
    [(1, 7)],
    [(1, 8)],
    [(1, 7)],
    [(1, 10)],
    [(1, 10)],
    [(1, 10)],
    [(1, 10)]] : Array (Recipe 14))[i.val]!

private def invert3 (i : Fin 14) : Recipe 14 :=
  (#[
    [(-1, 8), (1, 10)],
    [(-1, 4), (1, 10)],
    [(-1, 2), (1, 4), (1, 8), (-1, 10)],
    [(-1, 7), (1, 8)],
    [(-1, 1), (1, 2), (1, 7), (-1, 8)],
    [(-1, 9), (1, 10)],
    [(-1, 6), (1, 8), (1, 9), (-1, 10)],
    [(-1, 3), (1, 4), (1, 9), (-2, 10), (1, 13)],
    [(-1, 0), (1, 2), (1, 3), (-1, 4), (1, 6), (-2, 8), (-1, 9), (2, 10), (1, 12), (-1, 13)],
    [(-1, 5), (1, 6), (1, 7), (-1, 8)],
    [(1, 0), (1, 1), (-1, 2), (1, 5), (-1, 6), (-2, 7), (2, 8), (1, 11), (-1, 12)],
    [(1, 10), (-1, 13)],
    [(1, 8), (-1, 10), (-1, 12), (1, 13)],
    [(1, 7), (-1, 8), (-1, 11), (1, 12)]] : Array (Recipe 14))[i.val]!

private def entry (bits : State → ℕ) (i j : State) : ℤ := if (bits i).testBit j.val then 1 else 0

private structure Certificate (t : Fin 9) (n : ℕ) where
  bits : State → ℕ
  pick : Fin n → State
  expand : State → Recipe n
  invert : Fin n → Recipe n
  faithful : ∀ i j, (bits i).testBit j.val = hit t i j
  spans : ∀ i j, linear (expand i) (fun k => entry bits (pick k) j) = entry bits i j
  inverse : ∀ i j, linear (invert i) (fun k => entry bits (pick k) (pick j)) = if i=j then 1 else 0

private def zeroCert : Certificate 0 25 := ⟨bits0,pick0,expand0,invert0,by decide,by decide,by decide⟩
private def threeCert : Certificate 3 14 := ⟨bits3,pick3,expand3,invert3,by decide,by decide,by decide⟩

private theorem as_rat {n t} (c : Certificate t n) (i j : State) :
    (entry c.bits i j : ℚ)=table t i j := by simp [entry,table,c.faithful,apply_ite]

private theorem factor {n t} (c : Certificate t n) :
    table t = (Matrix.of fun i k => coefficient (c.expand i) k) *
      ((table t).submatrix c.pick id) := by
  ext i j
  have eq := congrArg (fun z : ℤ => (z : ℚ)) (c.spans i j)
  simpa only [cast_linear,as_rat,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.of_apply,id_eq] using eq.symm

private theorem inverse_minor {n t} (c : Certificate t n) : (Matrix.of fun i k => coefficient (c.invert i) k) *
      ((table t).submatrix c.pick c.pick) = 1 := by
  ext i j
  have eq := congrArg (fun z : ℤ => (z : ℚ)) (c.inverse i j)
  simpa [cast_linear,as_rat,Matrix.mul_apply,Matrix.one_apply,apply_ite] using eq

private theorem certified_rank {n t} (c : Certificate t n) : (table t).rank=n := by
  apply Nat.le_antisymm
  · nth_rw 1 [factor c]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (Matrix.of fun i k => coefficient (c.expand i) k))
  · have le := (Matrix.rank_mul_le_right (Matrix.of fun i k => coefficient (c.invert i) k) _).trans ((table t).rank_submatrix_le c.pick c.pick)
    simpa only [inverse_minor,Matrix.rank_one,Fintype.card_fin] using le

private theorem conjugate : table 6 = table 3 := by
  have same : ∀ i j, hit 6 i j=hit 3 i j := by decide
  ext i j; simp [table,same]

theorem ranks : (table 0).rank=25 ∧ (table 3).rank=14 ∧ (table 6).rank=14 :=
  ⟨certified_rank zeroCert,certified_rank threeCert,conjugate ▸ certified_rank threeCert⟩

/-- The number of separated products for the native modular target. -/
def width (color : Fin 3) := if color=0 then 25 else 14

private def certificate (color : Fin 3) : Certificate (if color=0 then 0 else 3) (width color) :=
  if h : color=0 then by simpa [h,width] using zeroCert else by simpa [h,width] using threeCert

def leftFactor (color : Fin 3) (s : State) (k : Fin (width color)) :=
  coefficient ((certificate color).expand s) k

def rightFactor (color : Fin 3) (k : Fin (width color)) (u : State) :=
  table (if color=0 then 0 else 3) ((certificate color).pick k) u

private theorem native_table (color : Fin 3) :
    table (IntervalRayColoring.obs color-1)=table (if color=0 then 0 else 3) := by
  fin_cases color <;> first | rfl | exact conjugate

/-- Native profile used for the corresponding row of the rational basis. -/
def basisState (color : Fin 3) := (certificate color).pick

theorem basisRow (c : Fin 3) (k : Fin (width c)) (u : State) :
    rightFactor c k u=table (IntervalRayColoring.obs c-1) (basisState c k) u := by
  rw [native_table]; rfl

theorem native_minor (color : Fin 3) :
    ∃ (p : Fin (width color) → State) (m : Matrix (Fin (width color)) (Fin (width color)) ℚ),
      m*((table (IntervalRayColoring.obs color-1)).submatrix p p)=1 := by
  rw [native_table]
  exact ⟨(certificate color).pick,_,inverse_minor (certificate color)⟩

theorem separated (color : Fin 3) (s u : State) :
    table (IntervalRayColoring.obs color-1) s u = ∑ k, leftFactor color s k * rightFactor color k u := by
  rw [native_table]
  exact congrArg (fun m : Matrix State State ℚ => m s u) (factor (certificate color))

end D5.S3.Geometry.AngularReadouts.SingleWindowRank
