/- GID: D5/S3/Geometry/AngularReadouts/ExactOneSlabReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneSlabReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit positive one-in-three formula produces a finite slot mask and three native selection windows per clause. Satisfying assignments and feasible unit-slab coordinates are in bijection. -/
import D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks
import D5.S3.Geometry.AngularReadouts.SlabRookSelectionLinks

namespace D5.S3.Geometry.AngularReadouts.ExactOneSlabReduction
open ExactOneRookBlocks SlabRookSelectionLinks SlabRookMaskedCoordinates SlabRookIncidences
open BlueprintRayAddress
set_option autoImplicit false

def order (v m : ℕ) := v*2+m*3
def pack (v m : ℕ) : Board v m ≃ Fin (order v m) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def matrix (v m : ℕ) (i j : Fin (order v m)) := adjacent ((pack v m).symm i) ((pack v m).symm j)
def literal {v m : ℕ} (F : Formula v m) (c : Fin m) (t : Fin 3) : Link (order v m) :=
  let e := pack v m
  let x := F c t
  ((e (vr x 0),e (vr x 0)),(e (cr c 0),e (cr c t)))
def links {v m : ℕ} (F : Formula v m) :=
  (List.finRange m).flatMap fun c => (List.finRange 3).map (literal F c)

theorem resources {v m : ℕ} (F : Formula v m) :
    let k := order v m
    frames k=18*k*k+3 ∧ (windows k++(links F).map window).length=
      11*(k*k)+2*(k*(k-1))+3+3*m := by
  refine ⟨rfl,?_⟩
  simp [links,SlabRookIncidences.resources,List.length_flatMap,Nat.mul_comm]

/-- The matching interface sends columns to rows; the block constructor maps rows to columns. -/
def convertPerm (v m : ℕ) : Equiv.Perm (Board v m) ≃ Equiv.Perm (Fin (order v m)) :=
  (pack v m).permCongr.trans (Equiv.symmEquiv _ _)

private theorem occupied {v m : ℕ} (π : Equiv.Perm (Board v m)) (u w : Board v m) :
    pack v m u=convertPerm v m π (pack v m w) ↔ π u=w := by
  change _=((pack v m).permCongr π).symm _ ↔ _
  rw [Equiv.eq_symm_apply]
  simp

private theorem compiled {v m : ℕ} (F : Formula v m) (π : Equiv.Perm (Board v m)) :
    Valid F π ↔ (∀ j, matrix v m (convertPerm v m π j) j=true) ∧ Agrees (links F) (convertPerm v m π) := by
  have edges : (∀ u, adjacent u (π u)=true) ↔ ∀ j, matrix v m (convertPerm v m π j) j=true := by
    constructor
    · intro h j
      obtain ⟨w,rfl⟩ := (pack v m).surjective j
      have eq := (occupied π (π.symm w) w).mpr (π.apply_symm_apply w)
      simp [matrix,←eq]
      simpa using h (π.symm w)
    · intro h u
      have eq := (occupied π u (π u)).mpr rfl
      simpa [matrix,←eq] using h (pack v m (π u))
  apply and_congr edges
  simp only [Agrees,links,List.forall_mem_flatMap,List.forall_mem_map,List.mem_finRange,forall_const,literal,occupied]

def Instance {v m : ℕ} (F : Formula v m) (p : Ray) := Linked (matrix v m) (links F) p

noncomputable def reduction {v m : ℕ} (F : Formula v m) :
    {a // Satisfies F a} ≃ {p // Instance F p} :=
  (blockEquiv F).trans (Equiv.ofBijective
    (fun π => ⟨point (convertPerm v m π.val),(linked_iff ..).mpr
      ⟨_,rfl,(compiled F π.val).mp π.property⟩⟩) (by
    constructor
    · intro π τ h
      exact Subtype.ext ((convertPerm v m).injective (injective _ (congrArg Subtype.val h)))
    · rintro ⟨p,yes⟩
      obtain ⟨σ,eq,edge,agree⟩ := (linked_iff ..).mp yes
      obtain ⟨π,rfl⟩ := (convertPerm v m).surjective σ
      exact ⟨⟨π,(compiled F π).mpr ⟨edge,agree⟩⟩,Subtype.ext eq⟩))

theorem decision {v m : ℕ} (F : Formula v m) : (∃ a, Satisfies F a) ↔ ∃ p, Instance F p := by
  simpa only [nonempty_subtype] using (reduction F).nonempty_congr

theorem count {v m : ℕ} (F : Formula v m) : Nat.card {p // Instance F p}=Nat.card {a // Satisfies F a} :=
  Nat.card_congr (reduction F).symm

/-- An explicit variable list contributes even when the clause table is empty. -/
theorem empty_count {v : ℕ} (F : Formula v 0) : Nat.card {p // Instance F p}=2^v := by
  rw [count]
  let forget : {a // Satisfies F a} ≃ (Fin v → Bool) :=
    ⟨Subtype.val,fun a => ⟨a,fun c => Fin.elim0 c⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr forget,Nat.card_eq_fintype_card]
  simp

end D5.S3.Geometry.AngularReadouts.ExactOneSlabReduction
