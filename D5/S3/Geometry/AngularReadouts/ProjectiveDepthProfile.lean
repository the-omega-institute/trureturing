/- GID: D5/S3/Geometry/AngularReadouts/ProjectiveDepthProfile
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ProjectiveDepthProfile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A depth-independent compressed walk either misses the diagonal at every depth or gives its least hitting time, the complete batches and the diagonal coordinates for all later depths. -/
import D5.S3.Geometry.AngularReadouts.BinaryDepthReader

namespace D5.S3.Geometry.AngularReadouts.ProjectiveDepthProfile
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal QuotientRayWalk BinaryRayTrace BinaryDepthReader
set_option autoImplicit false

structure Profile where
  batches : List Batch
  firstDepth : ℕ
  ray : Ray
  deriving Repr

def base (p : Ray) : Option Profile :=
  if balanced p then some ⟨[],0,p⟩ else none

def push (b : Batch) (v : Profile) : Profile :=
  ⟨b::v.batches,b.2+1+v.firstDepth,v.ray⟩

/-- The count is accumulated in binary without expanding runs of corner 1. -/
def prepare : ℕ → Ray → Option Profile
  | 0,p => base p
  | fuel+1,p =>
    match next p with
    | none => base p
    | some (b,r) => (prepare fuel r).map (push b)

def atDepth (v : Profile) (depth : ℕ) : Option Observation :=
  if v.firstDepth ≤ depth then some ⟨v.batches,depth-v.firstDepth,v.ray⟩ else none

private def terminal (o : Observation) : Option Observation :=
  if balanced o.ray then some o else none

private theorem balanced_prepare (f : ℕ) (p : Ray) (h : balanced p) :
    prepare f p = some ⟨[],0,p⟩ := by
  have stop : next p=none := by
    obtain ⟨x,y,z⟩ := p
    change 0<x ∧ x=y ∧ y=z at h
    obtain ⟨_,rfl,rfl⟩ := h; simp [next,spread]
  cases f <;> simp [prepare,base,h,stop]

private theorem first_zero (f : ℕ) (p : Ray) (v : Profile) (e : prepare f p = some v) :
    v.firstDepth = 0 ↔ balanced p := by
  constructor
  · intro z
    cases f with
    | zero => simp only [prepare,base] at e; split at e <;> simp_all
    | succ f =>
      rw [prepare] at e
      cases h : next p with
      | none => simp only [h,base] at e; split at e <;> simp_all
      | some t =>
        obtain ⟨b,r⟩ := t
        simp only [h,Option.map_eq_some_iff] at e
        obtain ⟨u,_,rfl⟩ := e
        change b.2+1+u.firstDepth=0 at z; omega
  · intro bal
    rw [balanced_prepare _ _ bal] at e; cases e; rfl

/-- A strict interior point of a corner run cannot be diagonal. -/
theorem off_diagonal (k : ℕ) (p : Ray) (good : positive p) : ¬balanced (extend (k+1) p) := by
  have x := good.1
  simp only [balanced,extend,Nat.succ_mul]
  omega

private theorem prepend_terminal (b : Batch) (o : Option Observation) :
    (o.bind terminal).map (prepend b) = (o.map (prepend b)).bind terminal := by
  cases o with
  | none => rfl
  | some o => by_cases h : balanced o.ray <;> simp [terminal,prepend,h]

theorem prepare_spec (f n : ℕ) (p : Ray) :
    (prepare f p).bind (atDepth · n) = (seek f n p).bind terminal := by
  induction f generalizing n p with
  | zero =>
    by_cases h : balanced p <;> cases n <;> simp [prepare,base,h,atDepth,seek,finish,terminal]
  | succ f ih =>
    cases step : next p with
    | none =>
      cases n <;> by_cases h : balanced p <;> simp [prepare,base,h,atDepth,seek,step,finish,terminal]
    | some pair =>
      obtain ⟨b,r⟩ := pair
      have active : ¬balanced p := by
        intro bal
        obtain ⟨x,y,z⟩ := p
        change 0<x ∧ x=y ∧ y=z at bal
        obtain ⟨_,rfl,rfl⟩ := bal; simp [next,spread] at step
      have pos := (next_spec (mass p) p r b le_rfl step).2.1
      cases n with
      | zero =>
        simp only [prepare,step,seek,Option.bind_some,terminal,active,ite_false]
        cases h : prepare f r <;> simp [push,atDepth]
      | succ k =>
        rw [prepare,seek,step]
        by_cases shorter : k < b.2
        · have e : ∃ t, b.2-k=t+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          obtain ⟨t,ht⟩ := e
          simp only [show k ≤ b.2 by omega,ite_true,ht,Option.bind_some,terminal,off_diagonal t r pos,ite_false]
          cases h : prepare f r with
          | none => rfl
          | some v =>
            have no : ¬(b.2+1+v.firstDepth ≤ k+1) := by omega
            simp [atDepth,push,no]
        · by_cases eq : k=b.2
          · subst k
            simp only [le_refl,ite_true,Nat.sub_self,extend,zero_mul,Nat.add_zero,Option.bind_some]
            by_cases bal : balanced r
            · simp [balanced_prepare f r bal,atDepth,push,terminal,bal]
            · cases h : prepare f r with
              | none => simp [terminal,bal]
              | some v =>
                have nz := (first_zero f r v h).not.mpr bal
                have no : ¬(b.2+1+v.firstDepth ≤ b.2+1) := by omega
                simp [atDepth,push,no,terminal,bal]
          · have more : b.2 < k := by omega
            simp only [show ¬k≤b.2 by omega,ite_false,← prepend_terminal,← ih]
            cases h : prepare f r with
            | none => rfl
            | some v =>
              by_cases fit : v.firstDepth ≤ k-b.2
              · have fit' : b.2+1+v.firstDepth ≤ k+1 := by omega
                simp [atDepth,push,prepend,fit,fit',show k+1-(b.2+1+v.firstDepth)=k-b.2-v.firstDepth by omega]
              · have no : ¬b.2+1+v.firstDepth ≤ k+1 := by omega
                simp [atDepth,push,fit,no]

def profile (p : Ray) := prepare (budget p) p

def read (depth : ℕ) (p : Ray) := (profile p).bind (atDepth · depth)

theorem read_eq (n : ℕ) (p : Ray) : read n p = (do
    let o ← readAt n p
    if balanced o.ray then some o else none) := prepare_spec _ _ _

theorem threshold (p : Ray) (n : ℕ) : (read n p).isSome = true ↔
    ∃ v, profile p=some v ∧ v.firstDepth ≤ n := by
  cases h : profile p with
  | none => simp [read,h]
  | some v => by_cases fit : v.firstDepth ≤ n <;> simp [read,h,atDepth,fit]

end D5.S3.Geometry.AngularReadouts.ProjectiveDepthProfile
