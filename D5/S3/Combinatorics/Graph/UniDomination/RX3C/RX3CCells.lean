/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CCells
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Cells for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CEncoding
import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingEmitMachine

set_option autoImplicit false

namespace Foucaud45946
open GraphDomination45946 MachinePadding

/-- Row of the incidence matrix attached to a gadget vertex, given its
position after the ground-set clique. -/
def gadgetRow (p t : ℕ) : ℕ :=
  if t < gadgetBoundary p then t / (gadgetBase p + 1)
  else gadgetBonusCount p + (t - gadgetBoundary p) / gadgetBase p

theorem gadgetRow_lt (p t : ℕ) (hp : 8 ≤ p) (ht : t < p * p - 3 * p) :
    gadgetRow p t < 3 * p := by
  unfold gadgetRow
  split
  next h =>
    exact ((Nat.div_lt_iff_lt_mul (by omega)).2 h).trans_le (gadgetBonusCount_le p)
  next h =>
    have hpos : 0 < gadgetBase p := by unfold gadgetBase; omega
    have hb := gadgetBonusCount_le p
    have hd := sourceOrder_arithmetic p hp
    have hh : t - gadgetBoundary p < (3 * p - gadgetBonusCount p) * gadgetBase p := by omega
    have hq := (Nat.div_lt_iff_lt_mul hpos).2 hh
    omega

/-- A cell of the construction, using only counters and an incidence lookup. -/
def rxCell (p : ℕ) (data : Complexity.Word) (u v : ℕ) : Bool :=
  if u < 3 * p then
    if v < 3 * p then decide (u ≠ v)
    else data[3 * p * gadgetRow p (v - 3 * p) + u]?.getD false
  else
    if v < 3 * p then data[3 * p * gadgetRow p (u - 3 * p) + v]?.getD false
    else false

def rxFlatCell (p : ℕ) (data : Complexity.Word) (i : ℕ) : Bool :=
  rxCell p data (i / (p * p)) (i % (p * p))

private theorem decide_sourceAdj_eq {p : ℕ} (bits : Incidence p)
    (v w : Vertex p (Fin (3 * p))) :
    decide ((sourceGraph (triples bits)).Adj v w) =
      match v, w with
      | .inl x, .inl y => decide (x.val ≠ y.val)
      | .inl x, .inr g => bits g.1 x
      | .inr g, .inl x => bits g.1 x
      | .inr _, .inr _ => false := by
  cases v <;> cases w
  · rename_i x y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    exact not_congr (@Fin.val_inj _ x y).symm
  · rename_i x g
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_triples bits g.1 x))
  · rename_i g x
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (mem_triples bits g.1 x))
  · rfl

theorem rxCell_eq {p : ℕ} (hp : 8 ≤ p) (data : Complexity.Word)
    (u v : Fin (p * p)) :
    rxCell p data u.val v.val = (sourceMatrix (payloadBits p data) hp).edge u v := by
  have hbit : (sourceMatrix (payloadBits p data) hp).edge u v =
      decide ((sourceGraph (triples (payloadBits p data))).Adj (vertexAt p hp u) (vertexAt p hp v)) := by
    let G := (sourceGraph (triples (payloadBits p data))).comap (vertexAt p hp)
    change decide (G.Adj (finProdFinEquiv.symm (finProdFinEquiv (u,v))).1
      (finProdFinEquiv.symm (finProdFinEquiv (u,v))).2) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hbit, decide_sourceAdj_eq]
  unfold rxCell
  by_cases hu : u.val < 3 * p <;> by_cases hv : v.val < 3 * p <;>
    simp only [vertexAt, hu, hv, ite_true, ite_false, dite_true, dite_false]
  · by_cases h : v.val - 3 * p < gadgetBoundary p <;>
      simp [h, gadgetRow, payloadBits, finProdFinEquiv, Nat.add_comm]
  · by_cases h : u.val - 3 * p < gadgetBoundary p <;>
      simp [h, gadgetRow, payloadBits, finProdFinEquiv, Nat.add_comm]
  · by_cases h₁ : u.val - 3 * p < gadgetBoundary p <;>
      by_cases h₂ : v.val - 3 * p < gadgetBoundary p <;> simp [h₁, h₂]

theorem rxFlatCell_eq {p : ℕ} (hp : 8 ≤ p) (data : Complexity.Word)
    (k : Fin ((p * p) * (p * p))) :
    rxFlatCell p data k.val = (sourceMatrix (payloadBits p data) hp).bits k := by
  let q := finProdFinEquiv.symm k
  change rxCell p data q.1.val q.2.val = _
  rw [rxCell_eq hp, AdjacencyMatrix.edge, Equiv.apply_symm_apply]

theorem rxCells_encode {p : ℕ} (hp : 8 ≤ p) (data : Complexity.Word) :
    List.replicate (p * p) true ++ false :: cellsFrom (rxFlatCell p data) 0 ((p * p) * (p * p)) =
      (sourceMatrix (payloadBits p data) hp).encode := by
  unfold cellsFrom AdjacencyMatrix.encode
  simp only [Nat.zero_add, rxFlatCell_eq hp data]

theorem Instance.decode_payload {word : Complexity.Word} {p : ℕ} {I : Instance p}
    (h : Instance.decode word = some ⟨p,I⟩) :
    ∃ data, readOrder word = some (p,data) ∧ data.length = (3 * p) * (3 * p) ∧
      I.bits = payloadBits p data := by
  unfold Instance.decode at h
  cases hp : readOrder word with
  | none => simp [hp] at h
  | some pair =>
    obtain ⟨q, data⟩ := pair
    rw [hp] at h
    change (if data.length = (3 * q) * (3 * q) then
      if v : IncidenceValid (payloadBits q data) then
        some (⟨q, ⟨payloadBits q data, v⟩⟩ : Σ r, Instance r)
      else none else none) = _ at h
    split at h
    next hlen =>
      split at h
      · cases Option.some.inj h
        exact ⟨data, rfl, hlen, rfl⟩
      · simp at h
    next => simp at h

end Foucaud45946
