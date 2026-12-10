/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMixedFlags
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueMixedFlags
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Stream all mixed conflict decisions for one variable choice, remembering a single flag between consecutive literal positions and resetting it for each new clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueConflictSuffix

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMixedFlags
open Complexity.SAT
open KleinOctantSATFirstTrueEdgeEnumeration (focuses mixed)
set_option autoImplicit false

def clause (v : ℕ) (b : Bool) : Bool → Clause → List Bool
  | _, [] => []
  | seen, l::c =>
    (seen || decide (l=⟨v,!b⟩)) :: clause v b (seen || decide (l=⟨v,b⟩)) c

def flags (v : ℕ) (b : Bool) (f : CNF) := f.flatMap (clause v b false)

@[simp] theorem clause_length (v : ℕ) (b seen : Bool) (c : Clause) :
    (clause v b seen c).length=c.length := by
  induction c generalizing seen with
  | nil => rfl
  | cons l c ih => simp [clause,ih]

private theorem clause_at (v : ℕ) (b seen : Bool) (c : Clause) (j : ℕ) (hj : j<c.length) :
    (clause v b seen c)[j]'(by simpa using hj)=
      (seen || decide ((⟨v,b⟩ : Literal) ∈ c.take j ∨ c.get ⟨j,hj⟩ = (⟨v,!b⟩ : Literal))) := by
  induction c generalizing j seen with
  | nil => simp at hj
  | cons l c ih =>
    cases j with
    | zero => simp [clause]
    | succ j =>
      have h : j<c.length := by simpa using hj
      simp only [List.get_eq_getElem,clause,List.getElem_cons_succ,List.take_succ_cons,List.mem_cons,ih _ j h]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      grind

theorem layout (v : ℕ) (b : Bool) (f : CNF) (r : ℕ) :
    flags v b f=(focuses r f).map (mixed v b) := by
  induction f generalizing r with
  | nil => rfl
  | cons c f ih =>
    simp only [flags,List.flatMap_cons,focuses,List.map_append,List.map_map]
    change clause v b false c++flags v b f=_
    rw [ih (r+1)]
    apply congrArg (·++_)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have h : i<c.length := by simpa using hi
      simp [clause_at v b false c i h,Function.comp_def,mixed]

@[simp] theorem flags_length (v : ℕ) (b : Bool) (f : CNF) : (flags v b f).length=f.flatten.length := by
  simp [flags,List.length_flatMap,List.length_flatten]

/-- The emitted endpoints are exactly those positions with true flags. -/
def targets : ℕ → List Bool → List ℕ
  | _, [] => []
  | j, b::bs => if b then j::targets (j+1) bs else targets (j+1) bs

theorem ordered (p : ℕ → Bool) (j : ℕ) (bs : List Bool)
    (h : ∀ n (hn : n<bs.length), p (j+n)=bs[n]) :
    (List.range' j bs.length).filter p=targets j bs := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    have hd := h 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at hd
    have tail := ih (j+1) (fun n hn => by
      have hh := h (n+1) (by simpa using hn)
      change p (j+(n+1))=bs[n] at hh
      rwa [show j+1+n=j+(n+1) by omega])
    simp [List.range'_succ,List.filter_cons,hd,targets,tail]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMixedFlags
