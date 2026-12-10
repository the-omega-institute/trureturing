/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full Hall family over the rationals belongs to VNP. Its witness polynomial uses 2n Boolean variables, quadratic arithmetic circuit size and quadratic total degree. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWitness
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallVNP
set_option autoImplicit false

open Finset MvPolynomial Nc KleinOctantSATBalancedCellPacking KleinOctantSATHallWitness
open KleinOctantSATHallThreshold

private theorem mass_size (n : ℕ) : CSize (mass n) (4*n+3) 1 := by
  have row := CSize.sum univ (fun (i : Fin n) _ => CSize.var (F:=ℚ) (Sum.inr (α:=Cell n) (Fin.castAdd n i)))
  have col := CSize.sum univ (fun (j : Fin n) _ => CSize.var (F:=ℚ) (Sum.inr (α:=Cell n) (Fin.natAdd n j)))
  apply (row.add col).mono _ le_rfl
  simp
  omega

private theorem select_size (n : ℕ) : CSize (select n) ((2*n+1)*(4*n+8)+1) (2*n+1) := by
  have each (k : ℕ) : CSize ((mass n + C (-(k:ℚ))) * C (((n:ℚ)+1-k)⁻¹)) (4*n+7) 1 := by
    have h := (mass_size n).add ((CSize.const (X:=Names n) (-(k:ℚ))).mono (s':=1) (d':=1) le_rfl (by decide))
    exact (h.mul (CSize.const _)).mono (by omega) le_rfl
  have bound : (nodes n).card≤2*n+1 := (card_le_card (erase_subset ..)).trans_eq (card_range _)
  apply (CSize.prod (nodes n) (fun k _ => each k)).mono
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) 1
  · simpa using bound

private theorem edge_size {n : ℕ} (p : Cell n) : CSize (edge p) 9 3 := by
  have h := ((CSize.var (F:=ℚ) (Sum.inr (α:=Cell n) (Fin.castAdd n p.1))).mul
    (CSize.var (Sum.inr (Fin.natAdd n p.2)))).mul (CSize.var (Sum.inl p))
  have neg := (CSize.const (X:=Names n) (-1:ℚ)).mul h
  have one := (CSize.const (X:=Names n) (1:ℚ)).mono (s':=1) (d':=3) le_rfl (by decide)
  simpa [edge,sub_eq_add_neg] using one.add neg

theorem size (n : ℕ) :
    CSize (summand n) (18*n^2+20*n+15) (3*n^2+2*n+1) := by
  have edges := CSize.prod univ (fun (p : Cell n) _ => edge_size p)
  simp only [card_univ,Cell,Fintype.card_prod,Fintype.card_fin] at edges
  have term := (select_size n).mul edges
  have neg := (CSize.const (X:=Names n) (-1:ℚ)).mul term
  have one := (CSize.const (X:=Names n) ((2:ℚ)^(n+n))⁻¹).mono
    (s':=1) (d':=3*n^2+2*n+1) le_rfl (Nat.zero_le _)
  have d : 0+(2*n+1+n*n*3)=3*n^2+2*n+1 := by ring
  rw [d] at neg
  apply (show CSize (summand n) _ _ from by simpa [summand,sub_eq_add_neg] using one.add neg).mono
  · ring_nf; omega
  · rfl

noncomputable def family : Statement.Family ℚ where
  vars n := Cell n
  poly n := polynomial (bank n n)

theorem member : family ∈ Statement.VNP ℚ := by
  let K := max (4*(1+5)) ((1+5)^4)
  refine ⟨fun n => n+n, summand, ⟨K, fun n => ?_⟩, exact_sum⟩
  have env : (n+4)^4≤n^K+K := SharedSlotBoxVP.power_envelope 4 1 n (n+4) (by simp)
  obtain ⟨gates,deg⟩ := size n
  have h : 18*n^2+20*n+15 ≤ (n+4)^4 := by ring_nf; omega
  have d : 3*n^2+2*n+1 ≤ 18*n^2+20*n+15 := by omega
  refine ⟨?_,deg.trans (d.trans (h.trans env)),gates.mono (h.trans env)⟩
  change Fintype.card (Cell n ⊕ Fin (n+n))≤_
  simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  calc
    n*n+(n+n) ≤ 18*n^2+20*n+15 := by rw [sq]; omega
    _ ≤ _ := h.trans env


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallVNP
