/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignatureSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignatureSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At a balanced cell cut every permutation with a fixed row and column signature lies in a single board occupying at most three quarters of the square for n at least two. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingCutSignature

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignatureSupport
set_option autoImplicit false

open Finset Equiv KleinOctantSATCutReassignment KleinOctantSATBalancedCellPacking KleinOctantSATMatchingCutSignature
variable {n : ℕ}

def allowed (Q : Finset (Cell n)) (S T : Finset (Fin n)) :=
  (Q ∩ (S ×ˢ T)) ∪ (Qᶜ ∩ (Sᶜ ×ˢ Tᶜ))

theorem uses_allowed (Q : Finset (Cell n)) (p : Permutation n) (j : Fin n) :
    (p j,j)∈allowed Q (rows Q p) (cols Q p) := by
  by_cases h : (p j,j)∈Q <;> simp [allowed,rows,cols,h]

private theorem same_size (Q : Finset (Cell n)) (p : Permutation n) :
    (rows Q p).card=(cols Q p).card := by
  have eq : (cols Q p).map p.toEmbedding=rows Q p := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      simpa [rows,cols] using hj
    · intro h
      exact mem_map.mpr ⟨p.symm i,by simpa [cols,rows] using h,p.apply_symm_apply i⟩
  rw [←eq,card_map]

theorem density (Q : Finset (Cell n)) (hn : 2≤n)
    (balanced : Q.card=n*n/2) (p : Permutation n) :
    4*(allowed Q (rows Q p) (cols Q p)).card≤3*n*n := by
  let S := rows Q p
  let T := cols Q p
  let k := T.card
  have cardS : S.card=k := same_size Q p
  have cardT : T.card=k := rfl
  have ks : k≤n := by simpa [k] using T.card_le_univ
  let a := (Q ∩ (S ×ˢ T)).card
  let b := (Qᶜ ∩ (Sᶜ ×ˢ Tᶜ)).card
  have aSq : a≤k*k := by simpa [cardS,cardT] using (card_le_card (inter_subset_right (s₁:=Q) (s₂:=S ×ˢ T)))
  have bSq : b≤(n-k)*(n-k) := by
    simpa [card_compl,cardS,cardT] using (card_le_card (inter_subset_right (s₁:=Qᶜ) (s₂:=Sᶜ ×ˢ Tᶜ)))
  have ar : a≤n*n/2 := (card_le_card (inter_subset_left ..)).trans_eq balanced
  have br : b≤n*n-n*n/2 := by
    have bc : Qᶜ.card=n*n-n*n/2 := by simp [card_compl,Cell,balanced]
    exact (card_le_card (inter_subset_left ..)).trans_eq bc
  have bd : (allowed Q S T).card≤a+b := card_union_le ..
  change 4*(allowed Q S T).card≤3*n*n
  have nn : 4≤n*n := Nat.mul_le_mul hn hn
  have blue : 2*b≤n*n+1 := by omega
  have red : 2*a≤n*n := by omega
  by_cases small : 4*k≤n
  · have sq := Nat.mul_le_mul small small
    linarith only [sq,aSq,blue,bd,nn]
  by_cases big : 4*(n-k)≤n
  · have sq := Nat.mul_le_mul big big
    linarith only [sq,bSq,red,bd]
  have mid : 0≤(4*(k:ℤ)-n)*(4*((n-k:ℕ):ℤ)-n) := mul_nonneg (by omega) (by omega)
  have eq : (n:ℤ)=(k:ℤ)+(↑(n-k:ℕ):ℤ) := by omega
  zify at aSq bSq bd ⊢
  rw [eq] at mid ⊢
  linarith only [mid,aSq,bSq,bd,sq_nonneg ((k:ℤ)-↑(n-k:ℕ))]

/-- One board suffices for every permutation accepted with this certificate. -/
theorem support_of_certificate (Q : Finset (Cell n)) (hn : 2≤n) (balanced : Q.card=n*n/2)
    (L : View Q → Prop) (R : Outside Q → Prop)
    (sound : ∀ x,L (readLeft Q x) →
      R (readRight Q x) → Matches x) :
    ∃ H : Finset (Cell n),4*H.card≤3*n*n ∧ ∀ p : Permutation n,
      L (readLeft Q (board p)) →
      R (readRight Q (board p)) → ∀ j,(p j,j)∈H := by
  classical
  by_cases ex : ∃ p : Permutation n,L (readLeft Q (board p)) ∧
      R (readRight Q (board p))
  · obtain ⟨p,l,r⟩ := ex
    refine ⟨allowed Q (rows Q p) (cols Q p),density Q hn balanced p,?_⟩
    intro q lq rq j
    obtain ⟨rs,cs⟩ := signature Q L R sound p q l r lq rq
    rw [rs,cs]
    exact uses_allowed Q q j
  · exact ⟨∅,by simp,fun p l r => (ex ⟨p,l,r⟩).elim⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignatureSupport
