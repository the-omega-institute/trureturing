/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantClauseBits
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantClauseBits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Disjoint allowed bit positions in two physical words give a unique carry-free split of a Boolean assignment. A single comparison detects either polarity of a monotone clause. -/
import D5.S3.Geometry.AngularReadouts.TernarySupportTransfer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantClauseBits
set_option autoImplicit false

open TernarySupportTransfer
abbrev Bits (n : ℕ) := Fin n → Digit
abbrev Mask (n : ℕ) := Fin n → Bool
variable {n : ℕ}
def keep (s : Mask n) (x : Bits n) : Bits n := fun i => if s i then x i else 0
def ones (s : Mask n) : Bits n := fun i => if s i then 1 else 0
def full (s : Mask n) := readWord (ones s)
def picked (s : Mask n) (x : Bits n) := readWord (keep s x)
def allows (s : Mask n) (x : Bits n) := ∀ i, s i=false → x i=0
def sat (positive : Bool) (s : Mask n) (x : Bits n) :=
  if positive then ∃ i, s i=true ∧ x i=1 else ∃ i, s i=true ∧ x i=0

theorem bound (x : Bits n) : readWord x<2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change (x 0).val+2*readWord (fun i => x i.succ)<2^(n+1)
    have := ih (fun i => x i.succ)
    have := (x 0).isLt
    rw [pow_succ]; omega

theorem split (s : Mask n) (x : Bits n) :
    picked s x+picked (fun i => !s i) x=readWord x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => s i.succ) (fun i => x i.succ)
    unfold picked at *
    simp only [readWord,keep] at h ⊢
    change readWord (fun i => if s i.succ then x i.succ else 0)+readWord (fun i => if !s i.succ then x i.succ else 0)=_ at h
    by_cases e : s 0=true
    · simp only [e,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,Fin.val_zero,zero_add] at *
      omega
    · have z := Bool.eq_false_iff.mpr e
      simp only [z,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,Fin.val_zero,zero_add] at *
      omega

theorem unique_split (s : Mask n) (x u v : Bits n) (hu : allows s u) (hv : allows (fun i => !s i) v)
    (sum : readWord u+readWord v=readWord x) : u=keep s x ∧ v=keep (fun i => !s i) x := by
  let y (i : Fin n) := if s i then u i else v i
  have ueq : keep s y=u := by
    funext i; cases h : s i <;> simp [keep,y,h,hu i]
  have veq : keep (fun i => !s i) y=v := by
    funext i
    cases h : s i
    · simp [keep,y,h]
    · have z := hv i (by simp [h])
      simp [keep,h,z]
  have parts := split s y
  unfold picked at parts
  rw [ueq,veq,sum] at parts
  have xy := word_inj x y parts
  rw [xy,ueq,veq]; exact ⟨rfl,rfl⟩

theorem compare (s : Mask n) (x : Bits n) (positive : Bool) :
    sat positive s x ↔ if positive then 0<picked s x else picked s x<full s := by
  have dom (i : Fin n) : ((keep s x i).val)≤(ones s i).val := by
    cases h : s i <;> simp [keep,ones,h]; exact Nat.le_of_lt_succ (x i).isLt
  have mono {k : ℕ} (u v : Bits k) (h : ∀ i, (u i).val≤(v i).val) : readWord u≤readWord v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have t := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => h i.succ)
      simpa only [readWord] using Nat.add_le_add (h 0) (Nat.mul_le_mul_left 2 t)
  have zword (l : ℕ) : readWord (fun _ : Fin l => (0 : Digit))=0 := by induction l <;> simp_all [readWord]
  have bit (i : Fin n) : x i=0 ∨ x i=1 := by
    have h := (x i).isLt
    by_cases e : (x i).val=0
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext (by omega))
  cases positive
  · change (∃ i, s i=true ∧ x i=0) ↔ picked s x<full s
    have le := mono _ _ dom
    constructor
    · rintro ⟨i,hi,hx⟩
      apply lt_of_le_of_ne le
      intro eq
      have bad := congrFun (word_inj _ _ eq) i
      simp [keep,ones,hi,hx] at bad
    · intro h
      by_contra! no
      have same : keep s x=ones s := by
        funext i; cases e : s i <;> simp [keep,ones,e]
        exact (bit i).resolve_left (no i e)
      simp [picked,full,same] at h
  · change (∃ i, s i=true ∧ x i=1) ↔ 0<picked s x
    constructor
    · rintro ⟨i,hi,hx⟩
      by_contra! le
      have eq : readWord (keep s x)=readWord (fun _ : Fin n => 0) := by rw [zword]; exact Nat.eq_zero_of_le_zero le
      have bad := congrFun (word_inj _ _ eq) i
      simp [keep,hi,hx] at bad
    · intro h
      by_contra! no
      have same : keep s x=(fun _ => 0) := by
        funext i; cases e : s i <;> simp [keep,e]
        exact (bit i).resolve_right (no i e)
      simp [picked,same,zword] at h


end D5.S3.Geometry.AngularReadouts.KleinOctantClauseBits
