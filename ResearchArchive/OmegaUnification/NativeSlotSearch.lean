import NativeSlotTwoBits
namespace NativeSlotSearch
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix NativeSlotJoint NativeSlotTwoBits
abbrev R := ℚ × ℚ × ℚ
noncomputable def embed (x : R) : V := (x.1,x.2.1,x.2.2)

def near (x : R) (w : W) : Bool :=
  let a := view (state w)
  decide (((a.1:ℚ)/4-x.1)^2 + ((a.2.1:ℚ)/4-x.2.1)^2 + ((a.2.2:ℚ)/4-x.2.2)^2 < 2/3)

theorem test (x : R) (w : W) :
    near x w = true ↔ d (direct w) (embed x) < 2/3 := by
  rw [direct,read]
  unfold near
  generalize view (state w) = a
  rcases a with ⟨a,b,c⟩
  simp only [decide_eq_true_eq,d,embed,scale]
  norm_cast
  rw [show (2:ℝ)/3 = ↑((2:ℚ)/3) by norm_num, Rat.cast_lt]

def first (p : W → Bool) : List W → W
  | [] => []
  | w :: ws => if p w then w else first p ws

theorem found (p : W → Bool) (l : List W) (h : ∃ w ∈ l, p w = true) :
    p (first p l) = true := by
  induction l with
  | nil => simp at h
  | cons w l ih =>
    rw [first]
    split
    · assumption
    · apply ih
      simp only [List.mem_cons] at h
      grind

def encode (x : R) (w : W) : Bits :=
  (view (state w) == view (state (first (near x) samples)),signBit (state w))
def decodeWord (x : R) (b : Bits) :=
  first (fun w => near x w && (encode x w == b)) samples

theorem rep (w : W) : ∃ v ∈ samples, state v = state w := by
  rw [← List.mem_map,cover.1]
  exact NativeSlotGate.invariant _

theorem decodeOK (x : R) (w : W) (h : d (direct w) (embed x) < 2/3) :
    let v := decodeWord x (encode x w)
    evalQ w = evalQ v ∨ evalQ w = -evalQ v := by
  obtain ⟨s,m,j⟩ := rep w
  have n : near x s = true := by simpa only [near,j] using (test x w).mpr h
  let u := first (near x) samples
  have a := (test x u).mp (found (near x) samples ⟨s,m,n⟩)
  let v := decodeWord x (encode x w)
  have b : (near x v && (encode x v == encode x w)) = true := by
    apply found (fun k => near x k && (encode x k == encode x w)) samples
    exact ⟨s,m,by simp [n,encode,j]⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at b
  have c := (test x v).mp b.1
  have e := b.2
  simp only [encode,Prod.mk.injEq] at e
  apply identify _ _ _ e.2.symm
  change direct w = direct v
  by_contra f
  have t : direct v = direct u ↔ direct w = direct u := by
    simp only [direct,read,faithful.eq_iff]
    simpa only [beq_iff_eq,u] using (congrArg (fun z => z = true) e.1 : _ = _).to_iff
  have g : direct v ≠ direct u := fun l => f ((t.mp l).trans l.symm)
  have k : direct w ≠ direct u := fun l => g (t.mpr l)
  linarith only [triple (embed x) (direct w) (direct v) (direct u),a,h,c,
    gap w v f,gap v u g,gap u w (Ne.symm k)]

#print axioms test
#print axioms found
#print axioms rep
#print axioms decodeOK
#eval encode (1/2,0,-1/2) [4]
#eval decodeWord (1/2,0,-1/2) (encode (1/2,0,-1/2) [4])
end NativeSlotSearch
