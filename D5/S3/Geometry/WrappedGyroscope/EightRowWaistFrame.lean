/- GID: D5/S3/Geometry/WrappedGyroscope/EightRowWaistFrame
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/EightRowWaistFrame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eight waist rows control trace-free Frobenius energy with sharp constant ten. -/
import Mathlib.Tactic

namespace D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame

/-- Cartesian entries of a trace-free symmetric three-by-three matrix.
The third diagonal entry is minus the sum of the first two. -/
structure Frame where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

def third (m : Frame) := -m.x-m.y
def diagonalEnergy (m : Frame) := m.x^2+m.y^2+(third m)^2
def energy (m : Frame) := diagonalEnergy m+2*(m.a^2+m.b^2+m.c^2)

/-- The zero, three axial and four body-diagonal quadratic-form differences. -/
noncomputable def row (m : Frame) : Fin 8 → ℝ :=
  ![0,m.x,m.y,third m,(m.a+m.b+m.c)/2,(m.a-m.b-m.c)/2,
    (-m.a+m.b-m.c)/2,(-m.a-m.b+m.c)/2]

noncomputable def peak (m : Frame) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |row m i|)
noncomputable def meanSquare (m : Frame) := (∑ i : Fin 8,(row m i)^2)/8

private theorem row_bound (m : Frame) (i : Fin 8) : |row m i| ≤ peak m :=
  Finset.le_sup' (fun j : Fin 8 => |row m j|) (Finset.mem_univ i)

private theorem off_bound (a b c t : ℝ)
    (p : |(a+b+c)/2|≤t) (q : |(a-b-c)/2|≤t)
    (r : |(-a+b-c)/2|≤t) (s : |(-a-b+c)/2|≤t) : |a|+|b|+|c|≤2*t := by
  obtain ⟨p₁,p₂⟩ := abs_le.mp p
  obtain ⟨q₁,q₂⟩ := abs_le.mp q
  obtain ⟨r₁,r₂⟩ := abs_le.mp r
  obtain ⟨s₁,s₂⟩ := abs_le.mp s
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc <;>
    simp only [abs_of_nonneg,abs_of_nonpos, *] <;> linarith

private theorem diag_bound (x y z t : ℝ) (hs : x+y+z=0)
    (hx : |x|≤t) (hy : |y|≤t) (hz : |z|≤t) : x^2+y^2+z^2≤2*t^2 := by
  have ht : 0≤t := (abs_nonneg x).trans hx
  have mass : |x|+|y|+|z|≤2*t := by
    obtain ⟨x₁,x₂⟩ := abs_le.mp hx
    obtain ⟨y₁,y₂⟩ := abs_le.mp hy
    obtain ⟨z₁,z₂⟩ := abs_le.mp hz
    rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k <;>
      rcases le_total 0 z with j|j <;>
      simp only [abs_of_nonneg,abs_of_nonpos, *] <;> linarith
  have one (u : ℝ) (hu : |u|≤t) : u^2≤t*|u| := by
    simpa [←sq_abs u,pow_two] using mul_le_mul_of_nonneg_right hu (abs_nonneg u)
  nlinarith only [one x hx,one y hy,one z hz,mul_le_mul_of_nonneg_right mass ht]

/-- The uniform mean square is determined by the Frobenius and diagonal energies.
The maximum absolute row controls the entire trace-free matrix. -/
theorem readout_energy_peak (m : Frame) :
    meanSquare m=(energy m+diagonalEnergy m)/16 ∧ energy m≤10*(peak m)^2 := by
  constructor
  · simp [meanSquare,energy,diagonalEnergy,row,Fin.sum_univ_succ]
    ring
  · have h (i : Fin 8) := row_bound m i
    have hx : |m.x|≤peak m := h 1
    have hy : |m.y|≤peak m := h 2
    have hz : |third m|≤peak m := h 3
    have hdiag := diag_bound m.x m.y (third m) (peak m) (by unfold third; ring) hx hy hz
    have off := off_bound m.a m.b m.c (peak m) (h 4) (h 5) (h 6) (h 7)
    have offSq := pow_le_pow_left₀ (show 0≤|m.a|+|m.b|+|m.c| by positivity) off 2
    have sqSum : m.a^2+m.b^2+m.c^2 ≤ (|m.a|+|m.b|+|m.c|)^2 := by
      nlinarith only [sq_abs m.a,sq_abs m.b,sq_abs m.c,
        mul_nonneg (abs_nonneg m.a) (abs_nonneg m.b),mul_nonneg (abs_nonneg m.b) (abs_nonneg m.c),
        mul_nonneg (abs_nonneg m.a) (abs_nonneg m.c)]
    unfold energy diagonalEnergy
    nlinarith only [hdiag,offSq,sqSum]

/-- A scaled two-dimensional block with eigenvalues ±√5 t and a zero third axis. -/
def block (t : ℝ) : Frame := ⟨t,-t,2*t,0,0⟩

/-- The scaled block attains the exact peak constant, including the zero scale. -/
theorem block_extremizer (t : ℝ) : energy (block t)=10*t^2 ∧ peak (block t)=|t| ∧
    (∀ m : Frame, energy m=10*t^2 → |t|≤peak m) := by
  constructor
  · dsimp [energy,diagonalEnergy,third,block]; ring
  · constructor
    · apply le_antisymm
      · apply Finset.sup'_le
        intro i _
        fin_cases i <;> norm_num [row,third,block,neg_div]
      · exact row_bound (block t) 1
    · intro m hm
      have hp : 0≤peak m := (abs_nonneg _).trans (row_bound m 0)
      have he := (readout_energy_peak m).2
      rw [hm] at he
      exact (sq_le_sq₀ (abs_nonneg t) hp).mp (by rw [sq_abs]; linarith)

end D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
