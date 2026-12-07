/- GID: D5/S3/Geometry/AngularReadouts/ConcentricCutRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricCutRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each partition of the physical frames has visible coefficient rank equal to the product of the local profile ranks for its shell occupancies. -/
import D5.S3.Geometry.AngularReadouts.ReachableSlotProfiles
import D5.S3.Geometry.AngularReadouts.ShellProductRank

namespace D5.S3.Geometry.AngularReadouts.ConcentricCutRank
open ConcentricSlotWindows ReachableSlotProfiles SingleWindowStates SingleWindowRank IntervalSlotReader
open NestedWindowRank (residue)
open FreeSlotPolynomial PartialSlotFeasibility
set_option autoImplicit false
variable {k : ℕ}
abbrev Mask (k : ℕ) := Fin (Length k) → Bool
abbrev Side {I : Type} (m : I → Bool) (b : Bool) := {i : I // if b then m i=true else ¬m i=true}

def join {I A : Type} (m : I → Bool) (l : Side m true → A) (r : Side m false → A) (i : I) :=
  if h : m i=true then l ⟨i,h⟩ else r ⟨i,h⟩

theorem join_left {I A : Type} (m : I → Bool) (l : Side m true → A) (r : Side m false → A)
    (i : Side m true) : join m l r i.val=l i := dite_eq_left (show m i.val=true from i.property)

theorem join_right {I A : Type} (m : I → Bool) (l : Side m true → A) (r : Side m false → A)
    (i : Side m false) : join m l r i.val=r i := dite_eq_right (show ¬m i.val=true from i.property)

def slice (m : Mask k) (j : Fin k) (t : Fin 8) := m (position k (j,t))
abbrev Count (m : Mask k) (b : Bool) (j : Fin k) := Fintype.card (Side (slice m j) b)

def restrictSide {A : Type} (m : Mask k) (b : Bool) (s : Side m b → A)
    (j : Fin k) (i : Side (slice m j) b) := s ⟨position k (j,i.val),i.property⟩

private theorem allSides (m : Mask k) (b : Bool) :
    Function.Surjective (@restrictSide k Name m b) := by
  intro f
  let extend (p : Fin k × Fin 8) := if h : (if b then slice m p.1 p.2=true else ¬slice m p.1 p.2=true)
    then f p.1 ⟨p.2,h⟩ else ⟨(0,0),by decide⟩
  refine ⟨fun i => extend ((position k).symm i.val),?_⟩
  funext j t
  change extend ((position k).symm ((position k) (j,t.val)))=f j t
  rw [Equiv.symm_apply_apply]
  exact dite_eq_left t.property

noncomputable def indices (m : Mask k) (b : Bool) (s : Side m b → Name) (j : Fin k) :
    States (Count m b j) := onSet (restrictSide m b s j)

theorem allIndices (m : Mask k) (b : Bool) : Function.Surjective (indices m b) := by
  intro qs
  choose s hs using fun j => onto_set (Side (slice m j) b) (qs j)
  obtain ⟨f,hf⟩ := allSides m b s
  exact ⟨f,by funext j; simp only [indices,hf,hs]⟩

private theorem local_test {m : Fin 8 → Bool} (c : Fin 3) (l : Side m true → Name) (r : Side m false → Name) :
    ConcentricSlotFormula.test c (join m l r)=true ↔ hit (residue c) (onSet l).val (onSet r).val=true := by
  rw [ConcentricSlotFormula.local_spec]
  simp only [hit,decide_eq_true_eq,possible_set]
  have sum (g : Fin 8 → Gate) :
      (∑ t : Side m true, modNine (g t.val))+(∑ t : Side m false, modNine (g t.val))=∑ i, modNine (g i) :=
    Fintype.sum_subtype_add_sum_subtype (fun i => m i=true) (fun i => modNine (g i))
  constructor
  · rintro ⟨g,hg,ok⟩
    have eq := (local_tests c g).mp ok
    refine ⟨_,⟨fun i => g i.val,fun i => ?_,rfl⟩,fun i => g i.val,fun i => ?_,?_⟩
    · simpa only [join_left] using hg i.val
    · simpa only [join_right] using hg i.val
    · rw [←eq,←sum g]; abel
  · rintro ⟨x,⟨f,hf,fx⟩,g,hg,gx⟩
    refine ⟨join m f g,?_,(local_tests c _).mpr ?_⟩
    · intro i
      by_cases h : m i=true
      · simpa [join,h] using hf ⟨i,h⟩
      · simpa [join,h] using hg ⟨i,h⟩
    · rw [←sum]
      simp only [join_left,join_right,fx,gx]; abel

theorem accepts_iff (cs : Fin k → Fin 3) (m : Mask k)
    (l : Side m true → Name) (r : Side m false → Name) :
    ConcentricSlotFormula.accepts cs (join m l r)=true ↔
      ∀ j, hit (residue (cs j)) (indices m true l j).val (indices m false r j).val=true := by
  have piece (j : Fin k) : (fun t => join m l r (position k (j,t))) =
      join (slice m j) (restrictSide m true l j) (restrictSide m false r j) := by
    funext t; by_cases h : m (position k (j,t))=true <;> simp [join,slice,restrictSide,h]
  simp only [ConcentricSlotFormula.accepts,decide_eq_true_eq,piece,local_test,indices]

/-- Entries select individual visible records from the original window polynomial. -/
noncomputable def flatten (cs : Fin k → Fin 3) (m : Mask k) :
    Matrix (Side m true → Name) (Side m false → Name) ℚ := Matrix.of fun l r =>
  MvPolynomial.eval (SingleWindowFactors.select (join m l r)) (unrestricted (Length k) (windows cs))

private theorem entries (cs : Fin k → Fin 3) (m : Mask k) :
    flatten cs m=(ShellProductRank.product (fun j => localTable (cs j) (Count m true j) (Count m false j))).submatrix
      (indices m true) (indices m false) := by
  classical
  apply Matrix.ext
  intro l r
  simp only [flatten,Matrix.of_apply,SingleWindowFactors.select_record,←ConcentricSlotFormula.spec,
    accepts_iff,ShellProductRank.product,Matrix.submatrix_apply,
    localTable,table,Fintype.prod_ite_zero,Finset.prod_const_one]

theorem rank (cs : Fin k → Fin 3) (m : Mask k) :
    (flatten cs m).rank=∏ j, (localTable (cs j) (Count m true j) (Count m false j)).rank := by
  classical
  let a := ShellProductRank.product (fun j => localTable (cs j) (Count m true j) (Count m false j))
  have le := a.rank_submatrix_le (indices m true) (indices m false)
  choose l hl using allIndices m true
  choose r hr using allIndices m false
  have back : (flatten cs m).submatrix l r=a := by
    rw [entries]; apply Matrix.ext; intro x y; simp only [Matrix.submatrix_apply,hl,hr]; rfl
  rw [←ShellProductRank.rank]
  apply Nat.le_antisymm
  · simpa only [entries] using le
  · simpa only [back] using (flatten cs m).rank_submatrix_le l r

end D5.S3.Geometry.AngularReadouts.ConcentricCutRank
