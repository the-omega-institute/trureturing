/- GID: D5/S3/Observer/Conditioning/UncalibratedIntensityCross
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/UncalibratedIntensityCross
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two independently installed sine-squared phase catalogues are distinguishable on at most four addresses, and four are necessary. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.UncalibratedIntensityCross
open Real

structure Catalogue where
  left : ℕ → ℝ
  right : ℕ → ℝ

/-- Each catalogue has its own offset, shared by every selected address. -/
def admits (c : Catalogue) (m : Finset ℕ) : Prop := ∃ t u : ℝ, ∀ h∈m,
  sin (π*(t+c.left h))^2 = sin (π*(u+c.right h))^2

def difference (c : Catalogue) (h : ℕ) := Int.fract (c.left h-c.right h)
def total (c : Catalogue) (h : ℕ) := Int.fract (c.left h+c.right h)

/-- One difference residue or one sum residue must cover each address. -/
def cross (c : Catalogue) (m : Finset ℕ) := ∃ a b : ℝ, ∀ h∈m, difference c h=a ∨ total c h=b

private theorem sine_zero (x : ℝ) : sin (π*x)=0 ↔ ∃ n : ℤ, x=(n:ℝ) := by
  rw [sin_eq_zero_iff]
  constructor
  · rintro ⟨n,e⟩
    refine ⟨n,?_⟩
    apply mul_left_cancel₀ pi_ne_zero
    rw [← e,mul_comm]
  · rintro ⟨n,rfl⟩
    exact ⟨n,mul_comm _ _⟩

private theorem local_read (t u f g : ℝ) :
    sin (π*(t+f))^2=sin (π*(u+g))^2 ↔
      Int.fract (f-g)=Int.fract (u-t) ∨ Int.fract (f+g)=Int.fract (-u-t) := by
  let a := π*(t+f)
  let b := π*(u+g)
  have identity : sin (a-b)*sin (a+b)=sin a^2-sin b^2 := by
    calc
      _ = sin a^2*cos b^2-cos a^2*sin b^2 := by rw [sin_sub,sin_add]; ring
      _ = _ := by
        linear_combination (sin a)^2 * (sin_sq_add_cos_sq b) - (sin b)^2 * (sin_sq_add_cos_sq a)
  change sin a^2=sin b^2 ↔ _
  rw [← sub_eq_zero,←identity,mul_eq_zero]
  rw [show a-b=π*((f-g)-(u-t)) by dsimp [a,b]; ring,
    show a+b=π*((f+g)-(-u-t)) by dsimp [a,b]; ring,sine_zero,sine_zero,
    Int.fract_eq_fract,Int.fract_eq_fract]

private theorem geometric (c : Catalogue) (m : Finset ℕ) : admits c m ↔ cross c m := by
  constructor
  · rintro ⟨t,u,law⟩
    exact ⟨Int.fract (u-t),Int.fract (-u-t),fun h hh => (local_read ..).mp (law h hh)⟩
  · rintro ⟨a,b,cover⟩
    let t := -(a+b)/2
    let u := (a-b)/2
    refine ⟨t,u,fun h hh => (local_read ..).mpr ?_⟩
    rw [show u-t=a by dsimp [u,t];ring,show -u-t=b by dsimp [u,t];ring]
    rcases cover h hh with e|e
    · left
      simpa [difference] using congrArg Int.fract e
    · right
      simpa [total] using congrArg Int.fract e

private theorem cross_local (c : Catalogue) (m : Finset ℕ) :
    cross c m ↔ ∀ n⊆m, n.card≤4 → cross c n := by
  classical
  constructor
  · rintro ⟨a,b,cover⟩ n sub _
    exact ⟨a,b,fun i hi => cover i (sub hi)⟩
  · intro test
    by_cases empty : m=∅
    · exact ⟨0,0,by simp [empty]⟩
    obtain ⟨base,baseMem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    by_cases two : ∃ i∈m, ∃ j∈m, difference c i≠difference c j ∧ total c i≠total c j
    · obtain ⟨i,hi,j,hj,de,te⟩ := two
      by_cases first : ∀ h∈m, difference c h=difference c i ∨ total c h=total c j
      · exact ⟨_,_,first⟩
      by_cases second : ∀ h∈m, difference c h=difference c j ∨ total c h=total c i
      · exact ⟨_,_,second⟩
      push Not at first second
      obtain ⟨k,hk,kd,kt⟩ := first
      obtain ⟨l,hl,ld,lt⟩ := second
      let n : Finset ℕ := {i,j,k,l}
      have sub : n⊆m := by
        intro z hz
        simp only [n,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl|rfl <;> assumption
      have size : n.card≤4 := by
        have e₁ := Finset.card_insert_le i ({j,k,l} : Finset ℕ)
        have e₂ := Finset.card_insert_le j ({k,l} : Finset ℕ)
        have e₃ := Finset.card_insert_le k ({l} : Finset ℕ)
        simp only [Finset.card_singleton] at e₃
        dsimp [n]
        omega
      obtain ⟨a,b,cover⟩ := test n sub size
      have ei := cover i (by simp [n]); have ej := cover j (by simp [n])
      have ek := cover k (by simp [n]); have el := cover l (by simp [n])
      grind
    · refine ⟨difference c base,total c base,?_⟩
      intro h hh
      by_contra! bad
      exact two ⟨h,hh,base,baseMem,bad⟩

private def row (h : ℕ) : ℝ := if h=0 ∨ h=1 then 0 else 1/2
private def col (h : ℕ) : ℝ := if h=0 ∨ h=2 then 0 else 1/2

/-- Four actual phase pairs realizing the four residue corners in row-major order. -/
def square : Catalogue := ⟨fun h => (row h+col h)/2,fun h => (col h-row h)/2⟩
def corners : Finset ℕ := {0,1,2,3}

private theorem square_difference (h : ℕ) : difference square h = row h := by
  unfold difference square
  simp only
  rw [show (row h+col h)/2-(col h-row h)/2=row h by ring]
  unfold row
  split <;> norm_num [Int.fract]

private theorem square_total (h : ℕ) : total square h = col h := by
  unfold total square
  simp only
  rw [show (row h+col h)/2+(col h-row h)/2=col h by ring]
  unfold col
  split <;> norm_num [Int.fract]

private theorem corners_fail : ¬ admits square corners := by
  rw [geometric]
  rintro ⟨a,b,cover⟩
  have h₀ := cover 0 (by decide); have h₁ := cover 1 (by decide)
  have h₂ := cover 2 (by decide); have h₃ := cover 3 (by decide)
  norm_num [square_difference,square_total,row,col] at h₀ h₁ h₂ h₃
  grind

private theorem omit_one (i : ℕ) (hi : i∈corners) : admits square (corners.erase i) := by
  rw [geometric]
  refine ⟨1/2-row i,1/2-col i,?_⟩
  intro h hh
  obtain ⟨ne,hc⟩ := Finset.mem_erase.mp hh
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hi hc
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl <;>
    norm_num [square_difference,square_total,row,col] at *

/-- Address sets on which the two independently installed profiles can have the same reading. -/
def possible (c : Catalogue) : Set (Finset ℕ) := {m | admits c m}

/-- Test every member of the observed family, with the four-corner catalogue marking sharpness. -/
def criterion (c : Catalogue) (family : Set (Finset ℕ)) : Prop :=
  (∀ m : Finset ℕ, (m∈family ↔ cross c m) ∧
    (m∈family ↔ ∀ n⊆m, n.card≤4 → n∈family)) ∧
  (c=square → corners∉family ∧ ∀ i∈corners, corners.erase i∈family)

/-- Equality of the independently installed intensities admits a residue row-and-column
cover. Every failure is visible on at most four addresses, and removing any one of four
explicit phase pairs from a sharp obstruction restores agreement. -/
theorem four_address_intensity_criterion (c : Catalogue) : criterion c (possible c) := by
  refine ⟨?_,?_⟩
  · intro m
    refine ⟨geometric c m,?_⟩
    change admits c m ↔ ∀ n⊆m, n.card≤4 → admits c n
    simp only [geometric]
    exact cross_local c m
  · rintro rfl
    exact ⟨corners_fail,omit_one⟩

end D5.S3.Observer.Conditioning.UncalibratedIntensityCross
