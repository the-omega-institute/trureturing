import NativeSlotWeights
namespace NativeSlotLag
open Real Filter NativeSlotWeights NativeSlotSpectralOrbit NativeSlotCosine
noncomputable section

def row (k : ℤ) (x : ℕ → ℝ) :=
  x 1*ev (cos2 k) + x 2*ev (cos2 (2*k)) + x 3*ev (cos2 (3*k)) +
  x 4*ev (cos2 (4*k)) + x 5*ev (cos2 (5*k)) + x 6*ev (cos2 (6*k))/2

def weight (z : ℝ) (F : ℕ → ℝ) (k : ℤ) := (z + row k F)/(12*z)

def remLag (F : ℕ → ℝ) (Z D A : ℝ) (j : ℕ) := (F j - Z)/D + j*A

theorem dc (k : ℤ) (hk : 1 ≤ k) (hu : k ≤ 11) :
    row k (fun _ => 1) = -1 := by
  interval_cases k <;> norm_num [row,ev,cos2]

theorem splitRow (k : ℤ) (hk : 1 ≤ k) (hu : k ≤ 11)
    (F : ℕ → ℝ) (Z D A : ℝ) (hd : 0 < D) :
    row k F = -Z + D*(row k (remLag F Z D A) + slope k*A) := by
  have t := dc k hk hu
  unfold row at *
  unfold remLag slope
  push_cast
  field_simp
  linear_combination 2*Z*t

theorem evenSlope (k : ℤ) (hk : k ∈ [2,4,6,8,10]) : slope k = 0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> norm_num [slope,ev,cos2]

theorem rowLimit (x : ℕ → ℕ → ℝ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      Tendsto (fun n => x n j) atTop (nhds (j*log j/4))) (k : ℤ) :
    Tendsto (fun n => row k (x n)) atTop (nhds (coeff k/4)) := by
  have t := ((((((h 1 le_rfl (by decide)).mul_const (ev (cos2 k))).add
    ((h 2 (by decide) (by decide)).mul_const (ev (cos2 (2*k))))).add
    ((h 3 (by decide) (by decide)).mul_const (ev (cos2 (3*k))))).add
    ((h 4 (by decide) (by decide)).mul_const (ev (cos2 (4*k))))).add
    ((h 5 (by decide) (by decide)).mul_const (ev (cos2 (5*k)))))
  have u := t.add (((h 6 (by decide) le_rfl).mul_const (ev (cos2 (6*k)))).div_const 2)
  unfold row NativeSlotWeights.coeff
  norm_num at u
  convert u using 2; ring

theorem cancel (k : ℤ) (hk : 1 ≤ k) (hu : k ≤ 11)
    (F : ℕ → ℝ) (Z D A z : ℝ) (hd : 0 < D) :
    weight z F k / D = weight z F 6 / D +
    (row k (remLag F Z D A) - row 6 (remLag F Z D A) + slope k*A)/(12*z) := by
  unfold weight
  rw [splitRow k hk hu F Z D A hd, splitRow 6 (by decide) (by decide) F Z D A hd,
    evenSlope 6 (by decide)]
  by_cases hz : z = 0
  · simp [hz]
  field_simp
  ring

theorem lagFloors (F : ℕ → ℕ → ℝ) (D L A z : ℕ → ℝ) (Z : ℝ) (hz : 0 < Z)
    (hd : ∀ᶠ n in atTop, 0 < D n ∧ 0 < L n)
    (ht : Tendsto z atTop (nhds Z)) (hl : Tendsto L atTop atTop)
    (ha : Tendsto (fun n => A n / L n) atTop (nhds (1/4)))
    (hs : Tendsto (fun n => weight (z n) (F n) 6 / D n) atTop (nhds 0))
    (hr : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → Tendsto
      (fun n => remLag (F n) Z (D n) (A n) j) atTop (nhds (j*log j/4))) :
    ∀ᶠ n in atTop,
      (∀ k ∈ ([2,4,8,10] : List ℤ), log (3/2)/(96*Z)*D n ≤ weight (z n) (F n) k) ∧
      (∀ k ∈ ([1,3,5,7,9,11] : List ℤ), 1/(96*Z)*(D n*L n) ≤ weight (z n) (F n) k) := by
  have r := rowLimit (fun n => remLag (F n) Z (D n) (A n)) hr
  have u := ht.const_mul 12
  have nz : (12:ℝ)*Z ≠ 0 := by positivity
  apply floors Z hz D L (fun k n => weight (z n) (F n) k) hd
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    have e := evenSlope k (by simp; omega)
    have t := hs.add (((r k).sub (r 6)).div u nz)
    convert t.congr' (show _ =ᶠ[atTop] (fun n => weight (z n) (F n) k / D n) from ?_) using 2
    · ring
    filter_upwards [hd] with n h
    simp only [Pi.div_apply]
    rw [cancel k (by omega) (by omega) (F n) Z (D n) (A n) (z n) h.1,e]
    ring
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    have t := (hs.div_atTop hl).add (((((r k).sub (r 6)).div_atTop hl).add
      (ha.const_mul (slope k))).div u nz)
    convert t.congr' (show _ =ᶠ[atTop] (fun n => weight (z n) (F n) k / (D n*L n)) from ?_) using 2
    · ring
    filter_upwards [hd] with n h
    simp only [Pi.div_apply]
    rw [← div_div _ (D n) (L n), cancel k (by omega) (by omega) (F n) Z (D n) (A n) (z n) h.1]
    ring

#print axioms dc
#print axioms splitRow
#print axioms evenSlope
#print axioms lagFloors
#print axioms cancel
#print axioms rowLimit
end
end NativeSlotLag
