/- GID: D5/S3/Geometry/AngularReadouts/SlabRookTransitions
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookTransitions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Row and column paths with shared selection bits have one completion per permutation. Their matrix-weighted sum is the permanent over any commutative semiring. -/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace D5.S3.Geometry.AngularReadouts.SlabRookTransitions
set_option autoImplicit false

/-- The three occurrences of a transition refer to its incoming bit, its selection bit and its outgoing bit. -/
def bitAt (role : Fin 3) (mode : Fin 3) : Bool :=
  ![decide (mode=2),decide (mode=1),decide (mode≠0)] role

def scan : {k : ℕ} → Bool → (Fin k → Fin 3) → Prop
  | 0,b,_ => b=true
  | k+1,b,f => bitAt 0 (f 0)=b ∧ scan (k:=k) (bitAt 2 (f 0)) (fun i => f i.succ)

def mode {k : ℕ} (hit i : Fin k) : Fin 3 := if i<hit then 0 else if i=hit then 1 else 2

private theorem past {k : ℕ} (f : Fin k → Fin 3) : scan true f ↔ ∀ i, f i=2 := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan,Fin.forall_fin_succ]
    have tab : ∀ s : Fin 3, bitAt 0 s=true ↔ s=2 := by decide
    rw [tab]
    apply and_congr_right
    intro eq
    rw [eq,show bitAt 2 2=true by decide,ih]

@[simp] private theorem mode_succ {k : ℕ} (i j : Fin k) : mode i.succ j.succ=mode i j := by simp [mode]
@[simp] private theorem selected {k : ℕ} (i j : Fin k) : mode i j=1 ↔ j=i := by
  by_cases h : j < i
  · simp [mode,h,ne_of_lt h]
  · by_cases eq : j=i <;> simp [mode,h,eq]

theorem one_hit {k : ℕ} (f : Fin k → Fin 3) : scan false f ↔ ∃ j, ∀ i, f i=mode j i := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    constructor
    · rintro ⟨head,rest⟩
      have cases' : ∀ s : Fin 3, bitAt 0 s=false → s=0 ∨ s=1 := by decide
      rcases cases' _ head with h|h
      · rw [h] at rest
        obtain ⟨j,hj⟩ := (ih _).mp rest
        refine ⟨j.succ,Fin.cases ?_ (fun i => by simpa using hj i)⟩
        simpa [mode] using h
      · rw [h] at rest
        have hp := (past _).mp rest
        refine ⟨0,Fin.cases ?_ (fun i => ?_)⟩
        · simpa [mode] using h
        · simpa [mode] using hp i
    · rintro ⟨j,h⟩
      induction j using Fin.cases with
      | zero =>
        have h₀ : f 0=1 := by simpa [mode] using h 0
        refine ⟨by rw [h₀]; decide,?_⟩
        rw [h₀]
        apply (past _).mpr
        intro i; simpa [mode] using h i.succ
      | succ j =>
        have h₀ : f 0=0 := by simpa [mode] using h 0
        refine ⟨by rw [h₀]; decide,?_⟩
        rw [h₀]
        exact (ih _).mpr ⟨j,fun i => by simpa using h i.succ⟩

abbrev Grid (k : ℕ) := (Fin k → Fin k → Fin 3) × (Fin k → Fin k → Fin 3)
def Legal {k : ℕ} (g : Grid k) := (∀ i, scan false (g.1 i)) ∧ (∀ j, scan false (g.2 j)) ∧
  ∀ i j, g.1 i j=1 ↔ g.2 j i=1

def ofPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Grid k := (fun i => mode (σ.symm i),fun j => mode (σ j))
theorem legal_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Legal (ofPerm σ) :=
  ⟨fun i => (one_hit _).mpr ⟨_,fun _ => rfl⟩,fun j => (one_hit _).mpr ⟨_,fun _ => rfl⟩,
    fun i j => by
      change mode (σ.symm i) j=1 ↔ mode (σ j) i=1
      rw [selected,selected,Equiv.eq_symm_apply,eq_comm]⟩

noncomputable def completion (k : ℕ) : Equiv.Perm (Fin k) ≃ {g : Grid k // Legal g} :=
  Equiv.ofBijective (fun σ => ⟨ofPerm σ,legal_perm σ⟩) (by
    constructor
    · intro σ τ he
      apply Equiv.ext
      intro j
      have h := congrArg (fun u : {g : Grid k // Legal g} => u.val.2 j (σ j)) he
      change mode (σ j) (σ j)=mode (τ j) (σ j) at h
      exact (selected ..).mp (h.symm.trans ((selected ..).mpr rfl))
    · rintro ⟨g,row,col,tie⟩
      choose r hr using fun i => (one_hit _).mp (row i)
      choose c hc using fun j => (one_hit _).mp (col j)
      have inv (i j) : j=r i ↔ i=c j := by simpa only [hr,hc,selected] using tie i j
      let σ : Equiv.Perm (Fin k) := ⟨c,r,fun j => ((inv (c j) j).mpr rfl).symm,
        fun i => ((inv i (r i)).mp rfl).symm⟩
      refine ⟨σ,Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact funext fun i => funext fun j => (hr i j).symm
      · exact funext fun j => funext fun i => (hc j i).symm)

open scoped BigOperators Classical in
theorem weighted {k : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin k) (Fin k) R) :
    ∑ g : {g : Grid k // Legal g}, (∏ j, ∏ i, if g.val.1 i j=1 then A i j else 1)=A.permanent := by
  classical
  rw [←(completion k).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  change (∏ j, ∏ i, if mode (σ.symm i) j=1 then A i j else 1)=_
  simp [Equiv.eq_symm_apply]

end D5.S3.Geometry.AngularReadouts.SlabRookTransitions
