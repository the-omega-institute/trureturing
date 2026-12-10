/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathTwoCNFWords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathTwoCNFWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The binary 2-CNF file uses only the public variable indices and satisfies an explicit bit bound for the repository's unary-indexed SAT syntax. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathTwoCNF
import D5.S0.Computability.BinaryMachine.SATBounds

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathTwoCNFWords
open Complexity.SAT Complexity.SATBounds KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
open KleinOctantSATPathTwoCNF
set_option autoImplicit false
variable {n m : ℕ} (D : Slots n) (d : Fin m → Fin n × Fin n) (σ : Fin m → Equiv.Perm Axis)

theorem index_bound (c : Clause) (hc : c∈formula D d σ) (l : Literal) (hl : l∈c) : l.var<n := by
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    obtain rfl := List.mem_singleton.mp hl
    exact p.1.isLt
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hl with rfl|h
    · exact (d p.1).1.isLt
    · obtain rfl := List.mem_singleton.mp h; exact (d p.1).2.isLt

private theorem clause_bits (c : Clause) (h : ∀ l∈c,l.var<n) :
    (encodeClause c).length ≤ (n+2)*c.length+1 := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun l hl => h l (by simp [hl]))
    rw [encodeClause_cons_length,List.length_cons,Nat.mul_succ]
    omega

private theorem formula_bits (f : CNF) (bound : ∀ c∈f,(encodeClause c).length≤2*(n+2)+1) :
    (encode f).length ≤ (2*n+6)*f.length+1 := by
  induction f with
  | nil => simp only [encode_nil_length,List.length_nil,Nat.mul_zero,Nat.zero_add,le_refl]
  | cons x xs ih =>
    have a := bound x (by simp)
    have b := ih (fun c hc => bound c (by simp [hc]))
    rw [encode_cons_length,List.length_cons,Nat.mul_succ]
    omega

theorem bits : (encode (formula D d σ)).length ≤ (2*n+6)*(2*n+4*m)+1 := by
  apply (formula_bits (formula D d σ) (n:=n) ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size D d σ)) 1)
  intro c h
  have lim := Nat.mul_le_mul_left (n+2) (width D d σ c h)
  exact (clause_bits c (index_bound D d σ c h)).trans (by omega)

theorem accepts : SAT (encode (formula D d σ)) ↔
    ∃ z : Model d σ,∀ v,∃ b,D v b=some (relative d σ z v) := by
  rw [←satisfiable]
  constructor
  · rintro ⟨f,eq,h⟩
    have id := congrArg decode eq
    simp only [decode_encode,Option.some.injEq] at id
    exact id ▸ h
  · exact fun h => ⟨_,rfl,h⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathTwoCNFWords
