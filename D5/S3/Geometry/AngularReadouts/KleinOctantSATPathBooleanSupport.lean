/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathBooleanSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathBooleanSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dropping a duplicate second slot makes the satisfying Boolean choices bijective with feasible public axis assignments. Every public weight, including a rational polynomial, is then counted once. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathTwoCNF

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBooleanSupport
open KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct Complexity.SAT
open KleinOctantSATPathTwoCNF
set_option autoImplicit false
variable {n m : ℕ} (D : Slots n)

def uniqueSlots (v : Fin n) : Bool → Option Axis
  | false => D v false
  | true => if D v false=D v true then none else D v true

theorem range_iff (v : Fin n) (x : Axis) :
    (∃ b,uniqueSlots D v b=some x) ↔ ∃ b,D v b=some x := by
  cases eq : D v false with
  | none => cases eq' : D v true <;> simp [uniqueSlots,Bool.exists_bool,eq,eq']
  | some y => cases eq' : D v true with
    | none => simp [uniqueSlots,Bool.exists_bool,eq,eq']
    | some z => by_cases h : y=z <;> simp [uniqueSlots,Bool.exists_bool,eq,eq',h]

theorem unique_choice (v : Fin n) (b c : Bool) (x : Axis)
    (hb : uniqueSlots D v b=some x) (hc : uniqueSlots D v c=some x) : b=c := by
  by_cases eq : D v false=D v true <;> cases b <;> cases c <;> simp_all [uniqueSlots]

def liftBits (b : Fin n → Bool) : Assignment := fun i => if h : i<n then b ⟨i,h⟩ else false

variable (d : Fin m → Fin n × Fin n) (σ : Fin m → Equiv.Perm Axis)
abbrev Bits := {b : Fin n → Bool // evalCNF (liftBits b) (formula (uniqueSlots D) d σ)=true}
abbrev Public := {p : Fin n → Axis // (∃ z : Model d σ,relative d σ z=p) ∧ ∀ v,∃ b,D v b=some (p v)}

private theorem correspondence (b : Fin n → Bool) :
    evalCNF (liftBits b) (formula (uniqueSlots D) d σ)=true ↔
    ∃ p : Public D d σ,∀ v,uniqueSlots D v (b v)=some (p.val v) := by
  rw [eval_iff]
  simp only [liftBits,dite_eq_left (Fin.isLt _),Fin.eta]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨⟨_,⟨z,rfl⟩,fun v => (range_iff D v _).mp ⟨_,h v⟩⟩,h⟩
  · rintro ⟨⟨p,⟨z,rfl⟩,_⟩,h⟩; exact ⟨z,h⟩

noncomputable def toPublic (b : Bits D d σ) := ((correspondence D d σ b.val).mp b.property).choose
private theorem correct (b : Bits D d σ) (v : Fin n) :
    uniqueSlots D v (b.val v)=some ((toPublic D d σ b).val v) :=
  ((correspondence D d σ b.val).mp b.property).choose_spec v

noncomputable def choices : Bits D d σ ≃ Public D d σ := Equiv.ofBijective (toPublic D d σ) (by
  constructor
  · intro a b eq
    apply Subtype.ext
    funext v
    exact unique_choice D v _ _ _ (correct D d σ a v) (eq ▸ correct D d σ b v)
  · intro p
    have hx (v : Fin n) := (range_iff D v _).mpr (p.property.2 v)
    choose b hb using hx
    let z : Bits D d σ := ⟨b,(correspondence D d σ b).mpr ⟨p,hb⟩⟩
    refine ⟨z,Subtype.ext (funext fun v => Option.some.inj ?_)⟩
    exact (correct D d σ z v).symm.trans (hb v))

open scoped Classical in
theorem weighted {R : Type} [CommSemiring R] (w : (Fin n → Axis) → R) :
    (∑ b : Bits D d σ,w ((choices D d σ b).val))=∑ p : Public D d σ,w p.val :=
  (choices D d σ).sum_comp (fun p => w p.val)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathBooleanSupport
