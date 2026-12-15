import NativeHopfBias
namespace NativeHopfBiasLimit
open NativeHopfCyclePrime NativeHopfBias Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def works (g : Fin 64) (p : Q) (b r : ℝ) :=
  ∃ D : ℝ → ℝ, ∀ (x : ℝ) (k : ℤ), |x| ≤ r →
    D (energy3 g p (x+256*k+b)) = x

theorem obstruction (g : Fin 64) (p : Q) (hp : normSq p = 1) (b r : ℝ)
    (h : works g p b r) (m : ℤ) : r ≤ |128*m-b| := by
  obtain ⟨D,hD⟩ := h
  by_contra! bad
  let c := 128*(m:ℝ)-b
  let t := (r-|c|)/2
  have pos : 0 < t := by unfold t c; linarith
  have inside : |c|+t ≤ r := by unfold t c; linarith
  have x : |c+t| ≤ r := (abs_add_le _ _).trans (by rwa [abs_of_pos pos])
  have y : |c-t| ≤ r := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rwa [abs_neg,abs_of_pos pos])
  have a := hD (c+t) 0 x
  have d := hD (c-t) (-m) y
  have e : c-t+256*((-m:ℤ):ℝ)+b = -(c+t+256*((0:ℤ):ℝ)+b) := by
    unfold c
    push_cast
    ring
  rw [e,evenEnergy g p hp,a] at d
  linarith

theorem threshold (g : Fin 64) (p : Q) (hp : normSq p = 1) (r : ℝ) :
    (∃ b, works g p b r) ↔ r ≤ 64 := by
  constructor
  · rintro ⟨b,h⟩
    let m := ⌊b/128+1/2⌋
    apply (obstruction g p hp b r h m).trans
    unfold m
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (b/128+1/2),Int.lt_floor_add_one (b/128+1/2)]
  · intro h
    exact ⟨64,decode,fun x k hx => signed g p hp x k (hx.trans h)⟩

#print axioms obstruction
theorem optimalOffset (g : Fin 64) (p : Q) (hp : normSq p = 1) (b : ℝ)
    (h : works g p b 64) : ∃ m : ℤ, b = 128*m+64 := by
  let m := ⌊b/128⌋
  have lo : 128*(m:ℝ) ≤ b := by unfold m; linarith [Int.floor_le (b/128)]
  have hi : b < 128*((m:ℝ)+1) := by unfold m; linarith [Int.lt_floor_add_one (b/128)]
  have a := obstruction g p hp b 64 h m
  have d := obstruction g p hp b 64 h (m+1)
  push_cast at d
  rw [abs_of_nonpos (by linarith : 128*(m:ℝ)-b ≤ 0)] at a
  rw [abs_of_nonneg (by linarith : 0 ≤ 128*((m:ℝ)+1)-b)] at d
  exact ⟨m,by linarith⟩

theorem classify (g : Fin 64) (p : Q) (hp : normSq p = 1) (b : ℝ) :
    works g p b 64 ↔ ∃ m : ℤ, b = 128*m+64 := by
  refine ⟨optimalOffset g p hp b,?_⟩
  rintro ⟨m,rfl⟩
  rcases show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega with e|e
  · refine ⟨decode,fun x k hx => ?_⟩
    convert signed g p hp x (k+m/2) hx using 3
    push_cast
    linarith [show (m:ℝ) = 2*((m/2:ℤ):ℝ) by exact_mod_cast e]
  · refine ⟨fun z => -decode z,fun x k hx => ?_⟩
    have a : x+256*(k:ℝ)+(128*(m:ℝ)+64) =
        -(-x+256*((-k-m/2-1:ℤ):ℝ)+64) := by
      push_cast
      linarith [show (m:ℝ) = 2*((m/2:ℤ):ℝ)+1 by exact_mod_cast e]
    dsimp only
    rw [a,evenEnergy g p hp,signed g p hp (-x) _ (by rwa [abs_neg]),neg_neg]

#print axioms classify
#print axioms optimalOffset
#print axioms threshold
end
end NativeHopfBiasLimit
