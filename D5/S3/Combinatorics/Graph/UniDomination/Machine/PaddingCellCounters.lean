/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingCellCounters
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Cell Counters for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingEmitMachine

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace GraphDomination45946.MachinePadding

def pointDotAt (q i j : Nat) : Nat :=
  pointCoordsAt q i 0 * pointCoordsAt q j 0 +
    pointCoordsAt q i 1 * pointCoordsAt q j 1 +
    pointCoordsAt q i 2 * pointCoordsAt q j 2

/-- A cell calculation using only the input bit stream and natural counters. -/
def cellFromCounters (m q : Nat) (data : List Bool) (i j : Nat) : Bool :=
  if i < m ∧ j < m then data[m*i+j]?.getD false
  else if m ≤ i ∧ i < m+polarityOrder q ∧ m ≤ j ∧ j < m+polarityOrder q then
    decide (i ≠ j) && decide (pointDotAt q (i-m) (j-m) % q = 0)
  else false

def flatCellFromCounters (m q t : Nat) (data : List Bool) (k : Nat) : Bool :=
  let n := paddedOrder m q t
  if k < n*n then cellFromCounters m q data (k/n) (k%n) else false

theorem cellFromCounters_eq {m : Nat} (A : AdjacencyMatrix m) (q t : Nat)
    (i j : Fin (paddedOrder m q t)) :
    cellFromCounters m q (List.ofFn A.bits) i.val j.val = paddedCell A q t i j := by
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · let x : Fin m := ⟨i.val,hi⟩
    let y : Fin m := ⟨j.val,hj⟩
    let k := finProdFinEquiv (x,y)
    have hk : k.val = m*i.val+j.val := by change j.val + m*i.val = _; omega
    have hlookup : (List.ofFn A.bits)[m*i.val+j.val]? = some (A.bits k) := by
      rw [← hk, List.getElem?_ofFn]
      simp [k.isLt]
    simp [cellFromCounters, paddedCell, blockAt, hi, hj, hlookup, AdjacencyMatrix.edge, k,x,y]
  · have hni : ¬m ≤ i.val := Nat.not_le_of_gt hi
    by_cases hjq : j.val < m+polarityOrder q <;>
      simp [cellFromCounters, paddedCell, blockAt, hi, hj, hni, hjq]
  · have hnj : ¬m ≤ j.val := Nat.not_le_of_gt hj
    by_cases hiq : i.val < m+polarityOrder q <;>
      simp [cellFromCounters, paddedCell, blockAt, hi, hj, hnj, hiq]
  · have hni : m ≤ i.val := Nat.le_of_not_gt hi
    have hnj : m ≤ j.val := Nat.le_of_not_gt hj
    by_cases hiq : i.val < m+polarityOrder q <;> by_cases hjq : j.val < m+polarityOrder q
    · let x : Fin (polarityOrder q) := ⟨i.val-m, by omega⟩
      let y : Fin (polarityOrder q) := ⟨j.val-m, by omega⟩
      let e := (normalizedPointEquivFin q).symm
      have hd : e x ≠ e y ↔ i.val ≠ j.val := by
        rw [e.injective.ne_iff]
        constructor
        · intro h he
          exact h (Fin.ext (congrArg (fun v : Nat => v-m) he))
        · intro h he
          have he' : i.val-m = j.val-m := congrArg Fin.val he
          exact h (by omega)
      have hx : pointCoordsAt q (i.val-m) = integerCoords q (e x) := pointCoordsAt_eq q x
      have hy : pointCoordsAt q (j.val-m) = integerCoords q (e y) := pointCoordsAt_eq q y
      have hdot : pointDotAt q (i.val-m) (j.val-m) = integerDot q (e x) (e y) := by
        simp only [pointDotAt, integerDot, hx, hy]
      simp [cellFromCounters, hi, hj, hni, hnj, hiq, hjq, hdot, paddedCell, blockAt, polarityCell, ← hd, x, y, e]
    · simp [cellFromCounters, paddedCell, blockAt, hi, hj, hni, hnj, hiq, hjq]
    · simp [cellFromCounters, paddedCell, blockAt, hi, hj, hni, hnj, hiq, hjq]
    · simp [cellFromCounters, paddedCell, blockAt, hi, hj, hni, hnj, hiq, hjq]

theorem flatCellFromCounters_eq {m : Nat} (A : AdjacencyMatrix m) (q t k : Nat) :
    flatCellFromCounters m q t (List.ofFn A.bits) k = paddedBitAt A q t k := by
  let n := paddedOrder m q t
  by_cases hk : k < n*n
  · let p : Fin n × Fin n := finProdFinEquiv.symm ⟨k,hk⟩
    have hi : p.1.val = k/n := rfl
    have hj : p.2.val = k%n := rfl
    unfold flatCellFromCounters paddedBitAt
    dsimp only
    have h := cellFromCounters_eq A q t p.1 p.2
    rw [hi,hj] at h
    simp only [show k < paddedOrder m q t * paddedOrder m q t from hk, dite_true, ite_true]
    rcases hp : p with ⟨i,j⟩
    change _ = (match p with | (x,y) => paddedCell A q t x y)
    simpa only [hp] using h
  · unfold flatCellFromCounters paddedBitAt
    simp only [show ¬k < paddedOrder m q t * paddedOrder m q t from hk, dite_false, ite_false]

theorem pointCoordsAt_le (q i : Nat) (k : Fin 3) :
    pointCoordsAt q i k ≤ q+1 := by
  by_cases h : i < q*q
  · have hq : 0 < q := by cases q <;> simp_all
    have hd : i/q < q := (Nat.div_lt_iff_lt_mul hq).mpr h
    have hm := Nat.mod_lt i hq
    fin_cases k <;> simp [pointCoordsAt,h] <;> omega
  · by_cases hz : i < q*q+q
    · have hlo : q*q ≤ i := Nat.le_of_not_gt h
      fin_cases k
      · simp [pointCoordsAt,h,hz]
      · simp [pointCoordsAt,h,hz]
      · simp [pointCoordsAt,h,hz]
        omega
    · fin_cases k <;> simp [pointCoordsAt,h,hz]

theorem pointDotAt_le (q i j : Nat) : pointDotAt q i j ≤ 3*(q+1)^2 := by
  have h (k : Fin 3) := Nat.mul_le_mul (pointCoordsAt_le q i k) (pointCoordsAt_le q j k)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  unfold pointDotAt
  simp only [pow_two]
  omega

end GraphDomination45946.MachinePadding
