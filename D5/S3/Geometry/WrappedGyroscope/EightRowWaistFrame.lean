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

private theorem diag_mass (x y z t : ℝ) (hs : x+y+z=0)
    (hx : |x|≤t) (hy : |y|≤t) (hz : |z|≤t) : |x|+|y|+|z|≤2*t := by
  obtain ⟨x₁,x₂⟩ := abs_le.mp hx
  obtain ⟨y₁,y₂⟩ := abs_le.mp hy
  obtain ⟨z₁,z₂⟩ := abs_le.mp hz
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k <;>
    rcases le_total 0 z with j|j <;> simp only [abs_of_nonneg,abs_of_nonpos, *] <;> linarith

private theorem diag_bound (x y z t : ℝ) (hs : x+y+z=0)
    (hx : |x|≤t) (hy : |y|≤t) (hz : |z|≤t) : x^2+y^2+z^2≤2*t^2 := by
  have ht : 0≤t := (abs_nonneg x).trans hx
  have mass := diag_mass x y z t hs hx hy hz
  have one (u : ℝ) (hu : |u|≤t) : u^2≤t*|u| := by
    simpa [←sq_abs u,pow_two] using mul_le_mul_of_nonneg_right hu (abs_nonneg u)
  nlinarith only [one x hx,one y hy,one z hz,mul_le_mul_of_nonneg_right mass ht]

/-- The absolute components are a permutation of (0,t,t). -/
def twoAt (x y z t : ℝ) : Prop :=
  (x=0 ∧ |y|=t ∧ |z|=t) ∨ (y=0 ∧ |x|=t ∧ |z|=t) ∨ (z=0 ∧ |x|=t ∧ |y|=t)

/-- The absolute components are a permutation of (t,0,0). -/
def oneAt (a b c t : ℝ) : Prop :=
  (|a|=t ∧ b=0 ∧ c=0) ∨ (|b|=t ∧ a=0 ∧ c=0) ∨ (|c|=t ∧ a=0 ∧ b=0)

private theorem saturated (x y z t k : ℝ) (ht : 0≤t)
    (hx : |x|≤t) (hy : |y|≤t) (hz : |z|≤t)
    (mass : |x|+|y|+|z|≤k*t) (sq : x^2+y^2+z^2=k*t^2) :
    (x=0 ∨ |x|=t) ∧ (y=0 ∨ |y|=t) ∧ (z=0 ∨ |z|=t) ∧ |x|+|y|+|z|=k*t := by
  have dx := mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)
  have dy := mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hy)
  have dz := mul_nonneg (abs_nonneg z) (sub_nonneg.mpr hz)
  have total := mul_nonneg ht (sub_nonneg.mpr mass)
  have eq : |x| *(t-|x|)+|y| *(t-|y|)+|z| *(t-|z|)+t*(k*t-(|x|+|y|+|z|))=0 := by
    nlinarith only [sq,sq_abs x,sq_abs y,sq_abs z]
  have disc (u : ℝ) (h : |u| *(t-|u|)=0) : u=0 ∨ |u|=t := by
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (abs_eq_zero.mp h)
    · exact Or.inr (by linarith)
  refine ⟨disc x (by linarith),disc y (by linarith),disc z (by linarith),?_⟩
  have zero : t*(k*t-(|x|+|y|+|z|))=0 := by linarith
  rcases mul_eq_zero.mp zero with h|h
  · rw [h,mul_zero] at mass ⊢
    linarith [abs_nonneg x,abs_nonneg y,abs_nonneg z]
  · linarith

private theorem two_sq (x y z t : ℝ) (h : twoAt x y z t) : x^2+y^2+z^2=2*t^2 := by
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    nlinarith only [congrArg (fun u : ℝ => u^2) h₁, congrArg (fun u : ℝ => u^2) h₂,
      congrArg (fun u : ℝ => u^2) h₃,sq_abs x,sq_abs y,sq_abs z]

private theorem one_sq (x y z t : ℝ) (h : oneAt x y z t) : x^2+y^2+z^2=t^2 := by
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    nlinarith only [congrArg (fun u : ℝ => u^2) h₁, congrArg (fun u : ℝ => u^2) h₂,
      congrArg (fun u : ℝ => u^2) h₃,sq_abs x,sq_abs y,sq_abs z]

/-- The uniform mean square is determined by the Frobenius and diagonal energies.
The maximum absolute row controls the entire trace-free matrix. -/
theorem readout_energy_peak (m : Frame) :
    meanSquare m=(energy m+diagonalEnergy m)/16 ∧ energy m≤10*(peak m)^2 ∧
    (energy m=10*(peak m)^2 ↔ twoAt m.x m.y (third m) (peak m) ∧ oneAt m.a m.b m.c (2*peak m)) := by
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
    have hp : 0≤peak m := (abs_nonneg m.x).trans hx
    have hd := diag_mass m.x m.y (third m) (peak m) (by unfold third; ring) hx hy hz
    have offEnergy : m.a^2+m.b^2+m.c^2≤(2*peak m)^2 := sqSum.trans offSq
    unfold energy diagonalEnergy
    refine ⟨by nlinarith only [hdiag,offEnergy],?_⟩
    constructor
    · intro eq
      have di : m.x^2+m.y^2+(third m)^2=2*(peak m)^2 := by nlinarith only [hdiag,offEnergy,eq]
      have ofi : m.a^2+m.b^2+m.c^2=1*(2*peak m)^2 := by nlinarith only [hdiag,offEnergy,eq]
      obtain ⟨x,y,z,sm⟩ := saturated _ _ _ _ 2 hp hx hy hz hd di
      have ha := abs_nonneg m.a
      have hb := abs_nonneg m.b
      have hc := abs_nonneg m.c
      obtain ⟨a,b,c,sn⟩ := saturated m.a m.b m.c (2*peak m) 1 (by positivity)
        (by linarith) (by linarith) (by linarith) (by linarith) ofi
      by_cases hp0 : peak m=0
      · have zx := abs_eq_zero.mp (le_antisymm (hp0 ▸ hx) (abs_nonneg _))
        have zy := abs_eq_zero.mp (le_antisymm (hp0 ▸ hy) (abs_nonneg _))
        have zz := abs_eq_zero.mp (le_antisymm (hp0 ▸ hz) (abs_nonneg _))
        have za : m.a=0 := abs_eq_zero.mp (by rw [hp0] at off; linarith)
        have zb : m.b=0 := abs_eq_zero.mp (by rw [hp0] at off; linarith)
        have zc : m.c=0 := abs_eq_zero.mp (by rw [hp0] at off; linarith)
        simp [twoAt,oneAt,zx,zy,zz,za,zb,zc,hp0]
      have hpos : 0<peak m := lt_of_le_of_ne hp (Ne.symm hp0)
      constructor
      · rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;>
          first | exact Or.inl ⟨x,y,z⟩ | exact Or.inr (Or.inl ⟨y,x,z⟩) |
            exact Or.inr (Or.inr ⟨z,x,y⟩) |
            (exfalso; simp only [x,y,z,abs_zero,zero_add,add_zero] at sm; linarith only [sm,hpos])
      · rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
          first | exact Or.inl ⟨a,b,c⟩ | exact Or.inr (Or.inl ⟨b,a,c⟩) |
            exact Or.inr (Or.inr ⟨c,a,b⟩) |
            (exfalso; simp only [a,b,c,abs_zero,zero_add,add_zero] at sn; linarith only [sn,hpos])
    · rintro ⟨hdg,ho⟩
      nlinarith only [two_sq _ _ _ _ hdg,one_sq _ _ _ _ ho]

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
      have he := (readout_energy_peak m).2.1
      rw [hm] at he
      exact (sq_le_sq₀ (abs_nonneg t) hp).mp (by rw [sq_abs]; linarith)

end D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
