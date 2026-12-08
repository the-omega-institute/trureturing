/- GID: D5/S3/Geometry/AngularReadouts/BinaryTableElimination
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryTableElimination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-order elimination of a Boolean variable preserves arbitrary binary constraints, including directed and diagonal entries. -/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod

namespace D5.S3.Geometry.AngularReadouts.BinaryTableElimination
set_option autoImplicit false
variable {n : ℕ}

abbrev Cell (n : ℕ) := (Fin n × Bool) × (Fin n × Bool)
abbrev Table (n : ℕ) := Cell n → Bool
def valid (t : Table n) (f : Fin n → Bool) := ∀ i j, t ((i,f i),(j,f j)) = true

/-- The requirements involving the eliminated variable and a single retained vertex. -/
def neighbor (t : Table (n+1)) (i : Fin n) (x b : Bool) :=
  t ((0,b),(0,b)) && t ((0,b),(i.succ,x)) && t ((i.succ,x),(0,b))

def drop (t : Table (n+1)) (p : Cell n) : Bool :=
  let (i,x) := p.1
  let (j,y) := p.2
  t ((i.succ,x),(j.succ,y)) &&
    ((neighbor t i x false && neighbor t j y false) ||
     (neighbor t i x true && neighbor t j y true))

private theorem common {ι : Type} (p : ι → Bool → Bool)
    (pair : ∀ i j, ∃ b, p i b = true ∧ p j b = true) : ∃ b, ∀ i, p i b = true := by
  by_cases h : ∀ i, p i false = true
  · exact ⟨false,h⟩
  · obtain ⟨i,hi⟩ := not_forall.mp h
    refine ⟨true,fun j => ?_⟩
    obtain ⟨b,bi,bj⟩ := pair i j
    cases b with
    | false => exact False.elim (hi bi)
    | true => exact bj

theorem extends_iff (t : Table (n+2)) (f : Fin (n+1) → Bool) :
    valid (drop t) f ↔ ∃ b, valid t (Fin.cons b f) := by
  constructor
  · intro h
    have both (i j : Fin (n+1)) := Bool.and_eq_true_iff.mp (h i j)
    have pair (i j : Fin (n+1)) : ∃ b, neighbor t i (f i) b = true ∧ neighbor t j (f j) b = true := by
      rcases Bool.or_eq_true_iff.mp (both i j).2 with hl|hr
      · exact ⟨false,Bool.and_eq_true_iff.mp hl⟩
      · exact ⟨true,Bool.and_eq_true_iff.mp hr⟩
    obtain ⟨b,hb⟩ := common _ pair
    have near (i : Fin (n+1)) := Bool.and_eq_true_iff.mp (hb i)
    refine ⟨b,fun i j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact (Bool.and_eq_true_iff.mp (near 0).1).1
    · exact (Bool.and_eq_true_iff.mp (near j).1).2
    · exact (near i).2
    · exact (both i j).1
  · rintro ⟨b,h⟩ i j
    have near (v : Fin (n+1)) : neighbor t v (f v) b = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h 0 0,h 0 v.succ⟩,h v.succ 0⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨h i.succ j.succ,Bool.or_eq_true_iff.mpr ?_⟩
    cases b
    · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨near i,near j⟩)
    · exact Or.inr (Bool.and_eq_true_iff.mpr ⟨near i,near j⟩)

def solve : (n : ℕ) → Table (n+1) → Bool
  | 0,t => t ((0,false),(0,false)) || t ((0,true),(0,true))
  | n+1,t => solve n (drop t)

theorem correct (t : Table (n+1)) : solve n t = true ↔ ∃ f, valid t f := by
  induction n with
  | zero =>
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with hf|ht
      · exact ⟨fun _ => false,fun i j => by simpa only [show i=0 by apply Fin.ext; omega,show j=0 by apply Fin.ext; omega] using hf⟩
      · exact ⟨fun _ => true,fun i j => by simpa only [show i=0 by apply Fin.ext; omega,show j=0 by apply Fin.ext; omega] using ht⟩
    · rintro ⟨f,h⟩
      have loop := h 0 0
      cases e : f 0 <;> simp [e] at loop <;> simp [solve,loop]
  | succ n ih =>
    rw [solve,ih]
    constructor
    · rintro ⟨f,h⟩
      obtain ⟨b,hb⟩ := (extends_iff t f).mp h
      exact ⟨_,hb⟩
    · rintro ⟨f,h⟩
      exact ⟨Fin.tail f,(extends_iff _ _).mpr ⟨f 0,by simpa using h⟩⟩

end D5.S3.Geometry.AngularReadouts.BinaryTableElimination
