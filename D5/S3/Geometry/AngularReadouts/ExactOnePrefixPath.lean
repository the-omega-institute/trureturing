/- GID: D5/S3/Geometry/AngularReadouts/ExactOnePrefixPath
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOnePrefixPath
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean prefix path starting at zero and ending at one has a unique rising edge. Its states and edge bits are exactly the threshold and indicator of that edge. -/
import D5.S3.Geometry.AngularReadouts.ExactOneRookBlocks

namespace D5.S3.Geometry.AngularReadouts.ExactOnePrefixPath
set_option autoImplicit false

def Path {n : ℕ} (x : Fin n → Bool) (s : Fin (n+1) → Bool) :=
  s 0=false ∧ s (Fin.last n)=true ∧
  ∀ i, (s i.castSucc).toNat + (x i).toNat = (s i.succ).toNat

def edge {n : ℕ} (h i : Fin n) := decide (i=h)
def prefixBit {n : ℕ} (h : Fin n) (j : Fin (n+1)) := decide (h.val<j.val)

theorem path_at {n : ℕ} (h : Fin n) : Path (edge h) (prefixBit h) := by
  refine ⟨by simp [prefixBit],by simp [prefixBit,h.isLt],?_⟩
  intro i
  rcases lt_trichotomy i.val h.val with lt|eq|gt
  · have ne : i≠h := fun e => lt.ne (congrArg Fin.val e)
    simp [edge,prefixBit,ne,Fin.val_succ,show ¬ h ≤ i from Nat.not_le_of_lt lt,lt.asymm]
  · have same := Fin.ext eq
    simp [edge,prefixBit,same,Fin.val_succ]
  · have ne : i≠h := fun e => gt.ne (congrArg Fin.val e).symm
    simp [edge,prefixBit,ne,Fin.val_succ,gt,show h ≤ i from Nat.le_of_lt gt]

theorem classify {n : ℕ} {x : Fin n → Bool} {s : Fin (n+1) → Bool} (ok : Path x s) :
    ∃ h : Fin n, x=edge h ∧ s=prefixBit h := by
  obtain ⟨start,last,step⟩ := ok
  have mono : Monotone (fun j => (s j).toNat) :=
    Fin.monotone_iff_le_succ.mpr fun i => (step i) ▸ Nat.le_add_right _ _
  have hit : ∃ i, x i=true := by
    by_contra! none
    have zero (j : Fin (n+1)) : (s j).toNat=0 := by
      induction j using Fin.induction with
      | zero => simp [start]
      | succ i ih => rw [←step,ih]; simp [none i]
    simpa [last] using zero (Fin.last n)
  obtain ⟨h,hh⟩ := hit
  have jump := step h
  rw [hh] at jump
  have ends : s h.castSucc=false ∧ s h.succ=true := by
    cases a : s h.castSucc <;> cases b : s h.succ <;> simp_all
  have state : s=prefixBit h := by
    funext j
    by_cases before : j.val≤h.val
    · have lim := mono (show j≤h.castSucc from before)
      unfold prefixBit
      rw [decide_eq_false (Nat.not_lt.mpr before)]
      cases hj : s j <;> simp_all
    · have lim := mono (show h.succ≤j from Nat.lt_of_not_ge before)
      unfold prefixBit
      rw [decide_eq_true (Nat.lt_of_not_ge before)]
      cases hj : s j <;> simp_all
  refine ⟨h,?_,state⟩
  subst s
  funext i
  have eq := Nat.add_left_cancel ((step i).trans ((path_at h).2.2 i).symm)
  cases a : x i <;> cases b : edge h i <;> simp_all

end D5.S3.Geometry.AngularReadouts.ExactOnePrefixPath
