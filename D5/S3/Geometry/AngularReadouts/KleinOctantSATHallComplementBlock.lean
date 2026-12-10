/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallComplementBlock
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallComplementBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The permanent of the doubled block matrix with blocks J, -I, J-A and I equals the permanent of A. Expanding each auxiliary column independently turns its two signed choices into the original row entries. -/
import D5.S3.Geometry.AngularReadouts.MatchingBlockComposition

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallComplementBlock
set_option autoImplicit false

open Matrix Finset Equiv
variable {n : ℕ}
abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Side (n : ℕ) := Fin n ⊕ Fin n

private def original (A : Board n) : Side n → Fin n → ℚ
  | .inl _,_ => 1
  | .inr i,j => 1-A i j

private def auxiliary (b : Bool) (r : Side n) (j : Fin n) : ℚ :=
  if b then (if r=Sum.inl j then -1 else 0) else (if r=Sum.inr j then 1 else 0)

def block (A : Board n) : Matrix (Side n) (Side n) ℚ := Matrix.of fun r =>
  Sum.elim (original A r) (fun j => auxiliary true r j + auxiliary false r j)

private def piece (A : Board n) (b : Fin n → Bool) : Matrix (Side n) (Side n) ℚ :=
  Matrix.of fun r => Sum.elim (original A r) (fun j => auxiliary (b j) r j)

private theorem expand (A : Board n) : (block A).permanent=∑ b,(piece A b).permanent := by
  simp only [Matrix.permanent,Fintype.prod_sum_type,block,piece,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [←mul_sum,←Fintype.prod_sum (fun j c => auxiliary c (σ (.inr j)) j)]
  simp

private def exchange (b : Fin n → Bool) : Side n → Side n
  | .inl i => if b i then .inr i else .inl i
  | .inr i => if b i then .inl i else .inr i

private def flip (b : Fin n → Bool) : Equiv.Perm (Side n) :=
  (show Function.Involutive (exchange b) from by
    intro r
    rcases r with i|i <;> cases e : b i <;> simp [exchange,e]).toPerm _

private def top (A : Board n) (b : Fin n → Bool) : Board n :=
  Matrix.of fun i j => if b i then 1-A i j else 1
private def sign (b : Bool) : ℚ := if b then -1 else 1

private theorem value (A : Board n) (b : Fin n → Bool) :
    (piece A b).permanent=(top A b).permanent * ∏ i,sign (b i) := by
  let L : Board n := Matrix.of fun i j => original A (exchange b (.inr i)) j
  have blocks : (piece A b).submatrix (flip b) id =
      fromBlocks (top A b) 0 L (diagonal (fun i => sign (b i))) := by
    ext r c
    rcases r with i|i <;> rcases c with j|j
    · cases e : b i <;> simp [piece,flip,Function.Involutive.toPerm,exchange,e,top,original]
    · by_cases h : i=j
      · subst j; cases e : b i <;> simp [piece,flip,Function.Involutive.toPerm,exchange,auxiliary,e]
      · cases e : b i <;> cases f : b j <;> simp [piece,flip,Function.Involutive.toPerm,exchange,auxiliary,e,f,h]
    · rfl
    · by_cases h : i=j
      · subst j; cases e : b i <;> simp [piece,flip,Function.Involutive.toPerm,exchange,auxiliary,sign,e]
      · cases e : b i <;> cases f : b j <;> simp [piece,flip,Function.Involutive.toPerm,exchange,auxiliary,e,f,h]
  rw [←permanent_permute_cols (flip b),blocks,MatchingBlockComposition.lower,permanent_diagonal]

theorem permanent (A : Board n) : (block A).permanent=A.permanent := by
  rw [expand]
  simp_rw [value]
  simp only [Matrix.permanent,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  have pick (b : Fin n → Bool) :
      (∏ j,top A b (σ j) j)*(∏ i,sign (b i)) =
        ∏ i,top A b i (σ.symm i)*sign (b i) := by
    rw [prod_mul_distrib,←Equiv.prod_comp σ (fun i => top A b i (σ.symm i))]
    simp
  simp_rw [pick]
  let f (i : Fin n) (c : Bool) : ℚ := (if c then 1-A i (σ.symm i) else 1)*sign c
  change (∑ b : Fin n → Bool,∏ i,f i (b i))=_
  rw [←Fintype.prod_sum,←Equiv.prod_comp σ (fun i => ∑ c,f i c)]
  simp [f,sign]

def board (A : Board n) : Board (n+n) := (block A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem board_permanent (A : Board n) : (board A).permanent=A.permanent := by
  rw [board,MatchingBlockComposition.relabel,permanent]

theorem coordinate (p : Fin (n+n) × Fin (n+n)) :
    (∃ c : ℚ,∀ A : Board n,board A p.1 p.2=c) ∨
      ∃ i j,∀ A : Board n,board A p.1 p.2=1-A i j := by
  obtain ⟨r,c⟩ := p
  obtain ⟨(i|i),rfl⟩ := finSumFinEquiv.surjective r <;>
    obtain ⟨(j|j),rfl⟩ := finSumFinEquiv.surjective c <;>
    simp only [board,submatrix_apply,block,Matrix.of_apply,symm_apply_apply,Sum.elim_inl,Sum.elim_inr,original]
  · exact Or.inl ⟨1,fun _ => rfl⟩
  · exact Or.inl ⟨_,fun _ => rfl⟩
  · exact Or.inr ⟨i,j,fun _ => rfl⟩
  · exact Or.inl ⟨_,fun _ => rfl⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallComplementBlock
