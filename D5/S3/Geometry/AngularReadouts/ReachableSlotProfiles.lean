/- GID: D5/S3/Geometry/AngularReadouts/ReachableSlotProfiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ReachableSlotProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The attainable residue profiles of any finite set of positions are exactly the bounded single-window states obtained by reading that many visible slots. -/
import D5.S3.Geometry.AngularReadouts.ConcentricSlotFormula

namespace D5.S3.Geometry.AngularReadouts.ReachableSlotProfiles
open SingleWindowStates SingleWindowRank IntervalSlotReader FreeSlotPolynomial PartialSlotFeasibility
open CrossingSlotProfiles NestedWindowStates
set_option autoImplicit false

def profile {n : ℕ} (s : Fin n → Name) := (List.ofFn s).foldr readSlot 0
def reached : ℕ → Finset State
  | 0 => {0}
  | n+1 => (reached n).biUnion fun q => Finset.univ.image (fun s => readSlot s q)

/-- Short counts attain proper subsets. Four or more slots attain every state. -/
def levels : ℕ → Finset State
  | 0 => {0}
  | 1 => {0,1,3,6,13}
  | 2 => {0,1,2,3,4,5,6,7,8,10,13,14,15,17,20}
  | 3 => Finset.univ.erase 26
  | _+4 => Finset.univ

theorem reached_levels (n : ℕ) : reached n = levels n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reached,ih]
    rcases n with _|n
    · decide +kernel
    rcases n with _|n
    · decide +kernel
    rcases n with _|n
    · decide +kernel
    rcases n with _|n
    · decide +kernel
    change Finset.univ.biUnion (fun q : State => Finset.univ.image (fun s => readSlot s q))=Finset.univ
    decide +kernel

theorem exact_length (n : ℕ) (q : State) : q ∈ reached n ↔ ∃ s : Fin n → Name, profile s=q := by
  induction n generalizing q with
  | zero =>
    simp only [reached,Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Fin.elim0,rfl⟩
    · rintro ⟨s,rfl⟩; rfl
  | succ n ih =>
    simp only [reached,Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,ih]
    constructor
    · rintro ⟨_,⟨s,rfl⟩,v,rfl⟩
      refine ⟨Fin.cons v s,?_⟩
      simp only [profile,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.foldr_cons]
    · rintro ⟨s,rfl⟩
      exact ⟨profile (fun t => s t.succ),⟨_,rfl⟩,s 0,by
        simp only [profile,List.ofFn_succ,List.foldr_cons]⟩

abbrev States (n : ℕ) := ↥(reached n)
def index {n : ℕ} (s : Fin n → Name) : States n := ⟨profile s,(exact_length ..).mpr ⟨s,rfl⟩⟩

theorem onto (n : ℕ) : Function.Surjective (@index n) := by
  intro q
  obtain ⟨s,h⟩ := (exact_length n q.val).mp q.property
  exact ⟨s,Subtype.ext h⟩

theorem possible_sum {n : ℕ} (s : Fin n → Name) (r : Fin 9) :
    contains (profile s) r=true ↔ ∃ f : Fin n → Gate,
      (∀ i, permits (some (s i)) (f i)) ∧ (∑ i, modNine (f i))=r := by
  let w : IntervalTape.Window := ⟨0,n,0⟩
  rw [profile,←classify_full 0 w (List.ofFn s) (Nat.zero_le _) (by simp [w]),possible]
  apply exists_congr
  intro f
  rw [score_eq_sum]
  simp [w,inside]

noncomputable def onSet {I : Type} [Fintype I] (s : I → Name) : States (Fintype.card I) :=
  index (s ∘ (Fintype.equivFin I).symm)

theorem onto_set (I : Type) [Fintype I] : Function.Surjective (@onSet I _) := by
  intro q
  obtain ⟨s,rfl⟩ := onto _ q
  exact ⟨s ∘ Fintype.equivFin I,by simp [onSet,Function.comp_def]⟩

theorem possible_set {I : Type} [Fintype I] (s : I → Name) (r : Fin 9) :
    contains (onSet s).val r=true ↔ ∃ f : I → Gate,
      (∀ i, permits (some (s i)) (f i)) ∧ (∑ i, modNine (f i))=r := by
  let e := Fintype.equivFin I
  change contains (profile (s ∘ e.symm)) r=true ↔ _
  rw [possible_sum]
  constructor
  · rintro ⟨g,hg,total⟩
    exact ⟨g ∘ e,fun i => by simpa using hg (e i),(e.sum_comp (fun i => modNine (g i))).trans total⟩
  · rintro ⟨g,hg,total⟩
    exact ⟨g ∘ e.symm,fun i => hg _,(e.symm.sum_comp (fun i => modNine (g i))).trans total⟩

def localTable (c : Fin 3) (n m : ℕ) : Matrix (States n) (States m) ℚ :=
  (table (NestedWindowRank.residue c)).submatrix Subtype.val Subtype.val

end D5.S3.Geometry.AngularReadouts.ReachableSlotProfiles
