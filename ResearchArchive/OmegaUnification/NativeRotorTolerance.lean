import NativePrimeTolerance
namespace NativeRotorTolerance
open NativePrimeFixed NativePrimeAxis NativeGateInterval NativeGateWord NativeGateClasses
open NativePrimeReach NativePrimeTolerance Quaternion Finset
local notation "Q" => Quaternion ℝ
noncomputable section

structure Setup where
  v : Word
  w : Word
  ne : idx v ≠ idx w
  u : Axis
  p : Q
  hp : normSq p = 1
  k : ℕ → ℤ

def gain (s : Setup) (v : Word) := 4*(1-coord (idx v) (vec s.u))
def read (s : Setup) (v : Word) (i : ℕ) := obs s.u s.p v i (s.k i)
def dist2 (s : Setup) (i j : ℕ) :=
  max |read s s.v i - read s s.v j| |read s s.w i - read s s.w j|

theorem bounds (s : Setup) (i j : ℕ) :
    2*|D i-D j| ≤ dist2 s i j ∧ dist2 s i j ≤ 4*|D i-D j| := by
  have h := NativeGateBounds.sumBound (vec s.u) (idx s.v) (idx s.w)
    (by unfold idx; omega) (by unfold idx; omega) s.ne
  change coord _ _ + coord _ _ ≤ s.u.a^2 + s.u.b^2 + s.u.c^2 at h
  rw [s.u.unit] at h
  have nn (v : Word) : 0 ≤ coord (idx v) (vec s.u) := by
    unfold coord; split_ifs <;> positivity
  have a := nn s.v
  have b := nn s.w
  have eq (v : Word) (hv : 0 ≤ gain s v) :
      |read s v i-read s v j| = gain s v*|D i-D j| := by
    rw [read,read,factor _ _ s.hp,factor _ _ s.hp,← mul_sub,abs_mul]
    exact congrArg (fun x => x*|D i-D j|) (abs_of_nonneg hv)
  rw [dist2,eq _ (by unfold gain; linarith),eq _ (by unfold gain; linarith)]
  unfold gain
  rw [le_max_iff,max_le_iff]
  constructor
  · by_cases t : coord (idx s.v) (vec s.u) ≤ 1/2
    · left; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · right; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · constructor <;> exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

def sep (s t : Setup) (r i j : ℕ) := max (dist2 s i j) (dist2 t (i+r) (j+r))

theorem transfer (s t : Setup) (r i j : ℕ) :
    2*gap r i j ≤ sep s t r i j ∧ sep s t r i j ≤ 4*gap r i j := by
  obtain ⟨a,b⟩ := bounds s i j
  obtain ⟨c,d⟩ := bounds t (i+r) (j+r)
  unfold sep gap
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  exact ⟨max_le_max a c,max_le_max b d⟩

def fits2 (s : Setup) (i : ℕ) (ε x y : ℝ) :=
  |read s s.v i-x| ≤ ε ∧ |read s s.w i-y| ≤ ε

theorem two (s : Setup) (i j : ℕ) (ε : ℝ) :
    (∃ x y, fits2 s i ε x y ∧ fits2 s j ε x y) ↔ dist2 s i j ≤ 2*ε := by
  unfold fits2 dist2
  simp only [abs_le,max_le_iff]
  constructor
  · rintro ⟨x,y,⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine ⟨(read s s.v i+read s s.v j)/2,(read s s.w i+read s s.w j)/2,?_⟩
    repeat' first | constructor | linarith

def ambiguous (s t : Setup) (r i j : ℕ) (ε : ℝ) :=
  (∃ x y, fits2 s i ε x y ∧ fits2 s j ε x y) ∧
  (∃ x y, fits2 t (i+r) ε x y ∧ fits2 t (j+r) ε x y)

theorem four (s t : Setup) (r i j : ℕ) (ε : ℝ) :
    ambiguous s t r i j ε ↔ sep s t r i j ≤ 2*ε := by
  rw [ambiguous,two,two,sep,max_le_iff]

theorem sharp (s t : Setup) (S : Finset ℕ) (hs : ∀ i ∈ S, 0 < i) (h : S.offDiag.Nonempty)
    (r : ℕ) (hr : 0 < r) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ 0 < sep s t r i j ∧
      ∀ ε : ℝ, (∀ a ∈ S, ∀ b ∈ S, ambiguous s t r a b ε → a = b) ↔
        ε < sep s t r i j / 2 := by
  obtain ⟨⟨i,j⟩,a,b⟩ := exists_min_image S.offDiag (fun z => sep s t r z.1 z.2) h
  obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp a
  have pos := NativePrimeTolerance.positive r i j hr (hs i hi) (hs j hj) ne
  refine ⟨i,hi,j,hj,ne,by linarith [(transfer s t r i j).1],fun ε => ?_⟩
  constructor
  · intro u
    by_contra! e
    exact ne (u i hi j hj ((four _ _ _ _ _ _).mpr (by linarith)))
  · intro e k hk l hl c
    by_contra n
    have m : sep s t r i j ≤ sep s t r k l := b (k,l) (mem_offDiag.mpr ⟨hk,hl,n⟩)
    linarith [(four _ _ _ _ _ _).mp c]

theorem tail (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ r : ℕ, ∀ s t : Setup, ambiguous s t r i j ε := by
  obtain ⟨N,h⟩ := NativePrimeTolerance.collapse (ε/4) (by positivity)
  refine ⟨N,fun i hi j hj r s t => (four _ _ _ _ _ _).mpr ?_⟩
  have e := (NativePrimeTolerance.overlap r i j (ε/4)).mp ⟨0,0,h i hi r,h j hj r⟩
  linarith [(transfer s t r i j).2]

#print axioms tail
#print axioms transfer
#print axioms four
#print axioms sharp
end
end NativeRotorTolerance
