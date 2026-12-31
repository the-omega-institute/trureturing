/- GID: D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual five-compatible and paired-group residual chord criteria for real order-four orthostochastic lifts. -/
import D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
open Matrix Finset
open scoped RealInnerProductSpace
namespace D5.S3.Quantum.Matrix.Orthostochastic.ChenDeyNaiveEquationsFourChord
open D5.S3.Quantum.Matrix.ChenDeyNaiveEquationsFive

def OnUnitCircle (p : ℝ × ℝ) : Prop := p.1^2 + p.2^2 = 1

def OnChord (a b d : ℝ) (p : ℝ × ℝ) : Prop :=
  OnUnitCircle p ∧ a*p.1 + b*p.2 = d

/-- A nonzero affine line meets the actual real unit circle in at most two points. -/
theorem chordAtMostTwo {a b d : ℝ} (hn : a^2+b^2 ≠ 0)
    {p q r : ℝ × ℝ} (hp : OnChord a b d p)
    (hq : OnChord a b d q) (hr : OnChord a b d r) :
    p=q ∨ p=r ∨ q=r := by
  let t : ℝ × ℝ → ℝ := fun z => -b*z.1+a*z.2
  have ht : ∀ z, OnChord a b d z → (t z)^2 = a^2+b^2-d^2 := by
    intro z hz
    have hc := hz.1
    change z.1^2+z.2^2=1 at hc
    have hl := hz.2
    calc
      _ = (a^2+b^2)*(z.1^2+z.2^2)-(a*z.1+b*z.2)^2 := by unfold t; ring
      _ = _ := by rw [hc,hl,mul_one]
  have hi : ∀ x y, OnChord a b d x → OnChord a b d y → t x=t y → x=y := by
    intro x y hx hy hxy
    have hxl := hx.2
    have hyl := hy.2
    unfold t at hxy
    have h1 : (a^2+b^2)*(x.1-y.1)=0 := by
      linear_combination a*hxl-a*hyl-b*hxy
    have h2 : (a^2+b^2)*(x.2-y.2)=0 := by
      linear_combination b*hxl-b*hyl+a*hxy
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hn))
      (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hn))
  have hq' := sq_eq_sq_iff_eq_or_eq_neg.mp ((ht q hq).trans (ht p hp).symm)
  have hr' := sq_eq_sq_iff_eq_or_eq_neg.mp ((ht r hr).trans (ht p hp).symm)
  rcases hq' with h | h
  · exact Or.inl (hi p q hp hq h.symm)
  · rcases hr' with h' | h'
    · exact Or.inr (Or.inl (hi p r hp hr h'.symm))
    · exact Or.inr (Or.inr (hi q r hq hr (h.trans h'.symm)))

/-- A star in the compatibility graph of four actual affine circle chords
already forces a common point, provided their affine forms sum to zero. -/
theorem chordStarCommonPoint (a b d : Fin 4 → ℝ)
    (hn : (a 0)^2+(b 0)^2 ≠ 0)
    (hsum : ∀ p : ℝ × ℝ, ∑ j, (a j*p.1+b j*p.2-d j) = 0)
    (hStar : ∀ j ≠ 0, ∃ p : ℝ × ℝ,
      OnChord (a 0) (b 0) (d 0) p ∧ OnChord (a j) (b j) (d j) p) :
    ∃ p : ℝ × ℝ, ∀ j, OnChord (a j) (b j) (d j) p := by
  obtain ⟨p,hp0,hp1⟩ := hStar 1 (by decide)
  obtain ⟨q,hq0,hq2⟩ := hStar 2 (by decide)
  obtain ⟨r,hr0,hr3⟩ := hStar 3 (by decide)
  rcases chordAtMostTwo hn hp0 hq0 hr0 with h | h | h
  · subst q
    have h3 : OnChord (a 3) (b 3) (d 3) p := by
      refine ⟨hp0.1,?_⟩
      have hs := hsum p
      simp only [Fin.sum_univ_four] at hs
      linarith [hp0.2,hp1.2,hq2.2]
    refine ⟨p,?_⟩
    intro j; fin_cases j <;> assumption
  · subst r
    have h2 : OnChord (a 2) (b 2) (d 2) p := by
      refine ⟨hp0.1,?_⟩
      have hs := hsum p
      simp only [Fin.sum_univ_four] at hs
      linarith [hp0.2,hp1.2,hr3.2]
    refine ⟨p,?_⟩
    intro j; fin_cases j <;> assumption
  · subst r
    have h1 : OnChord (a 1) (b 1) (d 1) q := by
      refine ⟨hq0.1,?_⟩
      have hs := hsum q
      simp only [Fin.sum_univ_four] at hs
      linarith [hq0.2,hq2.2,hr3.2]
    refine ⟨q,?_⟩
    intro j; fin_cases j <;> assumption

/-- Algebraic half-angle lift of any actual real unit-circle point. -/
theorem circleHalfAngle {p : ℝ × ℝ} (hp : OnUnitCircle p) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ c^2-s^2=p.1 ∧ 2*c*s=p.2 := by
  have hc : p.1^2+p.2^2=1 := hp
  have hx : -1 ≤ p.1 := by nlinarith [sq_nonneg p.2]
  let c := Real.sqrt ((1+p.1)/2)
  have hc2 : c^2=(1+p.1)/2 := Real.sq_sqrt (by linarith)
  by_cases hcz : c=0
  · have hx' : p.1 = -1 := by rw [hcz] at hc2; nlinarith
    have hy' : p.2=0 := by rw [hx'] at hc; nlinarith
    exact ⟨0,1,by norm_num,by norm_num [hx'],by norm_num [hy']⟩
  · let s := p.2/(2*c)
    have hsc : 2*c*s=p.2 := by dsimp [s]; field_simp [hcz]
    have hs2 : s^2=(1-p.1)/2 := by
      have h : 4*c^2*s^2=p.2^2 := by
        have he := congrArg (fun x : ℝ => x^2) hsc
        nlinarith
      have he : 4*c^2*(s^2-(1-p.1)/2)=0 := by
        calc
          _ = 4*c^2*s^2-4*c^2*((1-p.1)/2) := by ring
          _ = p.2^2-4*c^2*((1-p.1)/2) := by rw [h]
          _ = 0 := by rw [hc2]; nlinarith
      have hne : 4*c^2 ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)
    exact ⟨c,s,by linarith,by linarith,hsc⟩

/-- In the oriented case, equal planar Gram data are realized by a single
actual real rotation. -/
private theorem orientedGramRotation (a b c d x y z w : ℝ)
    (hm : a^2+b^2 ≠ 0)
    (hn : a^2+b^2=x^2+y^2)
    (hdot : a*c+b*d=x*z+y*w)
    (hdet : a*d-b*c=x*w-y*z) :
    ∃ p q : ℝ, p^2+q^2=1 ∧ p*a+q*b=x ∧ -q*a+p*b=y ∧
      p*c+q*d=z ∧ -q*c+p*d=w := by
  let m := a^2+b^2
  let p := (a*x+b*y)/m
  let q := (b*x-a*y)/m
  have hm' : m ≠ 0 := hm
  have hn' : m=x^2+y^2 := hn
  refine ⟨p,q,?_,?_,?_,?_,?_⟩
  · dsimp [p,q]
    field_simp
    calc
      _ = (a^2+b^2)*(x^2+y^2) := by ring
      _ = m^2 := by rw [← hn']; dsimp [m]; ring
  · dsimp [p,q]
    field_simp
    dsimp [m]; ring
  · dsimp [p,q]
    field_simp
    dsimp [m]; ring
  · dsimp [p,q]
    field_simp
    calc
      _ = x*(a*c+b*d)-y*(a*d-b*c) := by ring
      _ = m*z := by rw [hdot,hdet,hn']; ring
  · dsimp [p,q]
    field_simp
    calc
      _ = x*(a*d-b*c)+y*(a*c+b*d) := by ring
      _ = m*w := by rw [hdot,hdet,hn']; ring

/-- Equal planar Gram data can be realized up to coordinate reflection,
which preserves all target squares. -/
theorem planarGramSquares (a b c d x y z w : ℝ)
    (hm : a^2+b^2 ≠ 0)
    (hn : a^2+b^2=x^2+y^2) (hn2 : c^2+d^2=z^2+w^2)
    (hdot : a*c+b*d=x*z+y*w) :
    ∃ p q : ℝ, p^2+q^2=1 ∧
      (p*a+q*b)^2=x^2 ∧ (-q*a+p*b)^2=y^2 ∧
      (p*c+q*d)^2=z^2 ∧ (-q*c+p*d)^2=w^2 := by
  have hsq : (a*d-b*c)^2=(x*w-y*z)^2 := by
    calc
      _ = (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by ring
      _ = _ := by rw [hn,hn2,hdot]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · obtain ⟨p,q,hpq,hx,hy,hz,hw⟩ := orientedGramRotation a b c d x y z w hm hn hdot h
    exact ⟨p,q,hpq,by rw [hx],by rw [hy],by rw [hz],by rw [hw]⟩
  · have hn' : a^2+b^2=x^2+(-y)^2 := by rw [neg_sq,hn]
    have hd' : a*c+b*d=x*z+(-y)*(-w) := by rw [neg_mul_neg,hdot]
    have ht' : a*d-b*c=x*(-w)-(-y)*z := by rw [h]; ring
    obtain ⟨p,q,hpq,hx,hy,hz,hw⟩ := orientedGramRotation a b c d x (-y) z (-w) hm hn' hd' ht'
    exact ⟨p,q,hpq,by rw [hx],by rw [hy,neg_sq],by rw [hz],by rw [hw,neg_sq]⟩


private theorem orthRows {U : Matrix (Fin 4) (Fin 4) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (i k : Fin 4) :
    ∑ j, U i j * U k j = if i = k then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i k)
    ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp hU)
  simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h

private theorem orthCols {U : Matrix (Fin 4) (Fin 4) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (i k : Fin 4) :
    ∑ j, U j i * U j k = if i = k then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i k)
    ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hU)
  simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h

private theorem residualNorm {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (htop : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j) (j : Fin 4) :
    (U 2 j)^2+(U 3 j)^2=B 2 j+B 3 j := by
  have h := orthCols hU j j
  simp only [Fin.sum_univ_four,ite_true] at h
  have hD := (mem_doublyStochastic_iff_sum.mp hB).2.2 j
  simp only [Fin.sum_univ_four] at hD
  nlinarith [(htop j).1,(htop j).2]

/-- Actual affine doubled-angle chord for the target bottom-row square in
a fixed orthogonal completion of the two upper signed rows. -/
def residualChord (B U : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) (p : ℝ × ℝ) : Prop :=
  OnChord ((U 2 j)^2-(U 3 j)^2) (2*U 2 j*U 3 j)
    (2*B 2 j-((U 2 j)^2+(U 3 j)^2)) p

/-- The affine forms for the four actual residual chords sum to zero. -/
theorem residualChordSum {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (p : ℝ × ℝ) :
    ∑ j, (((U 2 j)^2-(U 3 j)^2)*p.1 +
      (2*U 2 j*U 3 j)*p.2 - (2*B 2 j-((U 2 j)^2+(U 3 j)^2))) = 0 := by
  have h2 := orthRows hU 2 2
  have h3 := orthRows hU 3 3
  have h23 := orthRows hU 2 3
  have hb2 := (mem_doublyStochastic_iff_sum.mp hB).2.1 2
  simp [Fin.sum_univ_four] at h2 h3 h23 hb2
  simp only [Fin.sum_univ_four]
  linear_combination (p.1+1)*h2+(1-p.1)*h3+2*p.2*h23-2*hb2

/-- A common point on the four actual residual chords supplies the real
orthogonal lift, by a bottom-row rotation. -/
theorem residualChordLift {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (htop : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j)
    (hChord : ∃ p : ℝ × ℝ, ∀ j, residualChord B U j p) :
    IsOrthostochastic B := by
  obtain ⟨P,hP⟩ := hChord
  obtain ⟨c,s,hcs,hX,hY⟩ := circleHalfAngle (hP 0).1
  let L : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if i = 2 then (if j = 2 then c else if j = 3 then s else 0)
    else if i = 3 then (if j = 2 then -s else if j = 3 then c else 0)
    else if i = j then 1 else 0
  have hL : L ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.transpose_apply,Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [L] <;> nlinarith
  let O := L * U
  have hO : O ∈ Matrix.orthogonalGroup (Fin 4) ℝ := mul_mem hL hU
  have hO0 : ∀ j, O 0 j=U 0 j := by
    intro j; rw [show O=L*U from rfl,Matrix.mul_apply]; simp [L]
  have hO1 : ∀ j, O 1 j=U 1 j := by
    intro j; rw [show O=L*U from rfl,Matrix.mul_apply]; simp [L]
  have hO2 : ∀ j, O 2 j=c*U 2 j+s*U 3 j := by
    intro j; rw [show O=L*U from rfl,Matrix.mul_apply]; simp [L,Fin.sum_univ_four]
  have hOsq2 : ∀ j, (O 2 j)^2=B 2 j := by
    intro j
    rw [hO2]
    have hh := (hP j).2
    change ((U 2 j)^2-(U 3 j)^2)*P.1+(2*U 2 j*U 3 j)*P.2 =
      2*B 2 j-((U 2 j)^2+(U 3 j)^2) at hh
    rw [← hX,← hY] at hh
    have hid : 2*(c*U 2 j+s*U 3 j)^2 =
        ((U 2 j)^2-(U 3 j)^2)*(c^2-s^2)+(2*U 2 j*U 3 j)*(2*c*s) +
          ((U 2 j)^2+(U 3 j)^2)*(c^2+s^2) := by ring
    rw [hcs,mul_one] at hid
    linarith
  have hOsq0 : ∀ j, (O 0 j)^2=B 0 j := by intro j; rw [hO0,(htop j).1]
  have hOsq1 : ∀ j, (O 1 j)^2=B 1 j := by intro j; rw [hO1,(htop j).2]
  have hOsq3 : ∀ j, (O 3 j)^2=B 3 j := by
    intro j
    have h := orthCols hO j j
    simp only [Fin.sum_univ_four,ite_true,← pow_two,hOsq0,hOsq1,hOsq2] at h
    have hb := (mem_doublyStochastic_iff_sum.mp hB).2.2 j
    simp only [Fin.sum_univ_four] at hb
    linarith
  refine ⟨O,hO,?_⟩
  ext i j
  have he : (O i j)^2=B i j := by
    fin_cases i
    · exact hOsq0 j
    · exact hOsq1 j
    · exact hOsq2 j
    · exact hOsq3 j
  simpa [RHLinalg.normSqMatrix,Real.norm_eq_abs,sq_abs] using he.symm

/-- A star of actual residual chord intersections suffices for a lift. -/
theorem residualChordStarLift {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4))
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (htop : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j)
    (hpos : 0 < B 2 0 + B 3 0)
    (hStar : ∀ j ≠ 0, ∃ p : ℝ × ℝ, residualChord B U 0 p ∧ residualChord B U j p) :
    IsOrthostochastic B := by
  let a := fun j : Fin 4 => (U 2 j)^2-(U 3 j)^2
  let b := fun j : Fin 4 => 2*U 2 j*U 3 j
  let d := fun j : Fin 4 => 2*B 2 j-((U 2 j)^2+(U 3 j)^2)
  have hn : (a 0)^2+(b 0)^2 ≠ 0 := by
    have he : (a 0)^2+(b 0)^2=((U 2 0)^2+(U 3 0)^2)^2 := by dsimp [a,b]; ring
    rw [he,residualNorm hB hU htop]
    positivity
  have hsum : ∀ p : ℝ × ℝ, ∑ j, (a j*p.1+b j*p.2-d j)=0 :=
    residualChordSum hB hU
  exact residualChordLift hB hU htop (chordStarCommonPoint a b d hn hsum hStar)

/-- The actual remaining planar Gram compatibility for a pair of columns
after the upper two signed rows have been selected. -/
def ResidualCompatible (B U : Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) : Prop :=
  ∃ ε η : ℝ, (ε=1 ∨ ε= -1) ∧ (η=1 ∨ η= -1) ∧
    U 2 j*U 2 k+U 3 j*U 3 k =
      ε*Real.sqrt (B 2 j*B 2 k)+η*Real.sqrt (B 3 j*B 3 k)

/-- A compatible actual column pair yields a common point on its two
residual affine circle chords. -/
theorem compatibleResidualChords {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (htop : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j)
    {j k : Fin 4} (hpos : 0 < B 2 j+B 3 j) (h : ResidualCompatible B U j k) :
    ∃ p : ℝ × ℝ, residualChord B U j p ∧ residualChord B U k p := by
  have hD := mem_doublyStochastic_iff_sum.mp hB
  obtain ⟨ε,η,hε,hη,he⟩ := h
  let x := Real.sqrt (B 2 j)
  let y := Real.sqrt (B 3 j)
  let z := ε*Real.sqrt (B 2 k)
  let w := η*Real.sqrt (B 3 k)
  have hx : x^2=B 2 j := Real.sq_sqrt (hD.1 2 j)
  have hy : y^2=B 3 j := Real.sq_sqrt (hD.1 3 j)
  have hz : z^2=B 2 k := by
    rcases hε with hε | hε <;> simp [z,hε,Real.sq_sqrt (hD.1 2 k)]
  have hw : w^2=B 3 k := by
    rcases hη with hη | hη <;> simp [w,hη,Real.sq_sqrt (hD.1 3 k)]
  have hm : (U 2 j)^2+(U 3 j)^2≠0 := by
    rw [residualNorm hB hU htop]; exact ne_of_gt hpos
  have hn : (U 2 j)^2+(U 3 j)^2=x^2+y^2 := by
    rw [residualNorm hB hU htop,hx,hy]
  have hn2 : (U 2 k)^2+(U 3 k)^2=z^2+w^2 := by
    rw [residualNorm hB hU htop,hz,hw]
  have hdot : U 2 j*U 2 k+U 3 j*U 3 k=x*z+y*w := by
    rw [he,Real.sqrt_mul (hD.1 2 j),Real.sqrt_mul (hD.1 3 j)]
    dsimp [x,y,z,w]
    ring
  obtain ⟨p,q,hpq,hx',hy',hz',hw'⟩ := planarGramSquares
    (U 2 j) (U 3 j) (U 2 k) (U 3 k) x y z w hm hn hn2 hdot
  let P : ℝ × ℝ := (p^2-q^2,2*p*q)
  have hCircle : OnUnitCircle P := by
    change (p^2-q^2)^2+(2*p*q)^2=1
    calc
      _ = (p^2+q^2)^2 := by ring
      _ = 1 := by rw [hpq]; norm_num
  have hpoint : ∀ l, (p*U 2 l+q*U 3 l)^2=B 2 l → residualChord B U l P := by
    intro l hl
    refine ⟨hCircle,?_⟩
    change ((U 2 l)^2-(U 3 l)^2)*(p^2-q^2)+(2*U 2 l*U 3 l)*(2*p*q) =
      2*B 2 l-((U 2 l)^2+(U 3 l)^2)
    have hid : 2*(p*U 2 l+q*U 3 l)^2 =
        ((U 2 l)^2-(U 3 l)^2)*(p^2-q^2)+(2*U 2 l*U 3 l)*(2*p*q)+
          ((U 2 l)^2+(U 3 l)^2)*(p^2+q^2) := by ring
    rw [hpq,mul_one,hl] at hid
    linarith
  exact ⟨P,hpoint j (hx'.trans hx),hpoint k (hz'.trans hz)⟩

/-- A star of compatible actual column pairs for a selected upper-row
completion suffices for a real orthostochastic lift. -/
theorem compatibleStarLift {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (htop : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j)
    (hpos : 0 < B 2 0+B 3 0)
    (hStar : ∀ j ≠ 0, ResidualCompatible B U 0 j) :
    IsOrthostochastic B :=
  residualChordStarLift hB hU htop hpos
    (fun j hj => compatibleResidualChords hB hU htop hpos (hStar j hj))

/-- A true column-naive signed witness compatible with the two selected
upper-row signs supplies the actual residual planar Gram compatibility. -/
theorem compatibleOfColumnSigns {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    {j k : Fin 4} (hjk : j≠k) (e : Fin 4 → ℝ)
    (he : ∀ i, e i=1 ∨ e i= -1)
    (hs : ∑ i, e i*Real.sqrt (B i j*B i k)=0)
    (h0 : e 0*Real.sqrt (B 0 j*B 0 k)=U 0 j*U 0 k)
    (h1 : e 1*Real.sqrt (B 1 j*B 1 k)=U 1 j*U 1 k) :
    ResidualCompatible B U j k := by
  refine ⟨e 2,e 3,he 2,he 3,?_⟩
  have hCol := orthCols hU j k
  simp [hjk,Fin.sum_univ_four] at hCol
  simp only [Fin.sum_univ_four,h0,h1] at hs
  linarith



/-- The affine chord-star theorem is independent of the chosen center. -/
theorem chordStarCommonPointAt (a b d : Fin 4 → ℝ) {i : Fin 4}
    (hn : (a i)^2+(b i)^2 ≠ 0)
    (hsum : ∀ p : ℝ × ℝ, ∑ j, (a j*p.1+b j*p.2-d j) = 0)
    (hStar : ∀ j ≠ i, ∃ p : ℝ × ℝ,
      OnChord (a i) (b i) (d i) p ∧ OnChord (a j) (b j) (d j) p) :
    ∃ p : ℝ × ℝ, ∀ j, OnChord (a j) (b j) (d j) p := by
  let σ := Equiv.swap (0 : Fin 4) i
  have hσ0 : σ 0=i := Equiv.swap_apply_left 0 i
  have hsum' : ∀ p : ℝ × ℝ, ∑ j, (a (σ j)*p.1+b (σ j)*p.2-d (σ j))=0 := by
    intro p
    rw [Equiv.sum_comp σ (fun j => a j*p.1+b j*p.2-d j)]
    exact hsum p
  have hStar' : ∀ j ≠ 0, ∃ p : ℝ × ℝ,
      OnChord (a (σ 0)) (b (σ 0)) (d (σ 0)) p ∧
        OnChord (a (σ j)) (b (σ j)) (d (σ j)) p := by
    intro j hj
    have he : σ j≠i := by
      intro h
      exact hj (σ.injective (h.trans hσ0.symm))
    simpa [hσ0] using hStar (σ j) he
  obtain ⟨p,hp⟩ := chordStarCommonPoint (a ∘ σ) (b ∘ σ) (d ∘ σ)
    (by simpa [hσ0] using hn) hsum' hStar'
  refine ⟨p,?_⟩
  intro j
  simpa using hp (σ.symm j)

/-- A star of actual compatibility pairs at any column suffices for lift. -/
theorem compatibleStarLiftAt {B U : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (htop : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j)
    {i : Fin 4} (hpos : 0 < B 2 i+B 3 i)
    (hStar : ∀ j ≠ i, ResidualCompatible B U i j) :
    IsOrthostochastic B := by
  let a := fun j : Fin 4 => (U 2 j)^2-(U 3 j)^2
  let b := fun j : Fin 4 => 2*U 2 j*U 3 j
  let d := fun j : Fin 4 => 2*B 2 j-((U 2 j)^2+(U 3 j)^2)
  have hn : (a i)^2+(b i)^2 ≠ 0 := by
    have he : (a i)^2+(b i)^2=((U 2 i)^2+(U 3 i)^2)^2 := by dsimp [a,b]; ring
    rw [he,residualNorm hB hU htop]
    positivity
  have hsum : ∀ p : ℝ × ℝ, ∑ j, (a j*p.1+b j*p.2-d j)=0 :=
    residualChordSum hB hU
  exact residualChordLift hB hU htop (chordStarCommonPointAt a b d hn hsum
    (fun j hj => compatibleResidualChords hB hU htop hpos (hStar j hj)))

/-- Every actual orthonormal pair of real four-coordinate rows has a real
orthogonal completion retaining those two rows exactly. -/
theorem completeTopPair (u v : Fin 4 → ℝ)
    (hu : ∑ j, u j*u j=1) (hv : ∑ j, v j*v j=1)
    (hcross : ∑ j, u j*v j=0) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      ∀ j, U 0 j=u j ∧ U 1 j=v j := by
  classical
  let f : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i =>
    WithLp.toLp 2 (if i=0 then u else v)
  let S : Set (Fin 4) := {i | i=0 ∨ i=1}
  have hf : Orthonormal ℝ (S.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i k
    have hi : (i : Fin 4)=0 ∨ (i : Fin 4)=1 := i.property
    have hk : (k : Fin 4)=0 ∨ (k : Fin 4)=1 := k.property
    simp only [PiLp.inner_apply]
    rcases hi with hi | hi <;> rcases hk with hk | hk <;>
      simp [f, Set.domRestrict, RCLike.inner_apply, Subtype.ext_iff,
        hi,hk,hcross,mul_comm] <;>
      first | simpa [pow_two] using hu | simpa [pow_two] using hv
  obtain ⟨b,hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let U : Matrix (Fin 4) (Fin 4) ℝ := fun i j => b i j
  have hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    simpa [U,PiLp.inner_apply,RCLike.inner_apply,mul_comm] using b.inner_eq_ite i k
  refine ⟨U,hU,?_⟩
  intro j
  constructor
  · have he := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w j) (hb 0 (by simp [S]))
    simpa [U,f] using he
  · have he := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w j) (hb 1 (by simp [S]))
    simpa [U,f] using he

/-- A chosen actual row-naive sign witness for rows zero and one has a
real orthogonal completion with exactly that chosen upper pair. -/
theorem completeNaiveTopWitness {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (e : Fin 4 → ℝ)
    (he : ∀ j, e j=1 ∨ e j= -1)
    (hs : ∑ j, e j*Real.sqrt (B 0 j*B 1 j)=0) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ, U ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      ∀ j, U 0 j=Real.sqrt (B 0 j) ∧ U 1 j=e j*Real.sqrt (B 1 j) := by
  have hD := mem_doublyStochastic_iff_sum.mp hB
  let u := fun j : Fin 4 => Real.sqrt (B 0 j)
  let v := fun j : Fin 4 => e j*Real.sqrt (B 1 j)
  apply completeTopPair u v
  · simp only [u]
    simp_rw [← pow_two,Real.sq_sqrt (hD.1 _ _)]
    exact hD.2.1 0
  · calc
      _ = ∑ j, B 1 j := by
        apply sum_congr rfl
        intro j _
        rcases he j with hj | hj <;> simp [v,hj,← pow_two,Real.sq_sqrt (hD.1 1 j)]
      _ = 1 := hD.2.1 1
  · calc
      _ = ∑ j, e j*Real.sqrt (B 0 j*B 1 j) := by
        apply sum_congr rfl
        intro j _
        dsimp [u,v]
        rw [Real.sqrt_mul (hD.1 0 j)]
        ring
      _ = 0 := hs

/-- The actual column-naive witness compatibility with a chosen upper-row
sign witness e. Its overall sign is normalized at row zero, and its row-one
sign must agree with the actual relative parity e(j)e(k). -/
def TopWitnessCompatible (B : Matrix (Fin 4) (Fin 4) ℝ) (e : Fin 4 → ℝ)
    (j k : Fin 4) : Prop :=
  ∃ f : Fin 4 → ℝ, f 0=1 ∧ f 1=e j*e k ∧
    (∀ i, f i=1 ∨ f i= -1) ∧ ∑ i, f i*Real.sqrt (B i j*B i k)=0

/-- A true star of column-naive witness compatibility with an actual selected
upper-row witness implies an orthostochastic lift. -/
theorem topWitnessStarLift {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (e : Fin 4 → ℝ)
    (he : ∀ j, e j=1 ∨ e j= -1)
    (hs : ∑ j, e j*Real.sqrt (B 0 j*B 1 j)=0)
    {i : Fin 4} (hpos : 0 < B 2 i+B 3 i)
    (hStar : ∀ j ≠ i, TopWitnessCompatible B e i j) :
    IsOrthostochastic B := by
  have hD := mem_doublyStochastic_iff_sum.mp hB
  obtain ⟨U,hU,hTop⟩ := completeNaiveTopWitness hB e he hs
  have htop : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j := by
    intro j
    constructor
    · rw [(hTop j).1,Real.sq_sqrt (hD.1 0 j)]
    · rw [(hTop j).2]
      rcases he j with hj | hj <;> simp [hj,Real.sq_sqrt (hD.1 1 j)]
  apply compatibleStarLiftAt hB hU htop hpos
  intro j hj
  obtain ⟨f,hf0,hf1,hf,hfs⟩ := hStar j hj
  have h0 : f 0*Real.sqrt (B 0 i*B 0 j)=U 0 i*U 0 j := by
    rw [hf0,(hTop i).1,(hTop j).1,Real.sqrt_mul (hD.1 0 i),one_mul]
  have h1 : f 1*Real.sqrt (B 1 i*B 1 j)=U 1 i*U 1 j := by
    rw [hf1,(hTop i).2,(hTop j).2,Real.sqrt_mul (hD.1 1 i)]
    ring
  exact compatibleOfColumnSigns hU hj.symm f hf hfs h0 h1

private theorem existsThird (i j : Fin 4) : ∃ k : Fin 4, k≠i ∧ k≠j := by
  revert i j
  decide +kernel

/-- At least five of the six actual column pairs compatible with the chosen
upper-row witness suffice for an orthostochastic lift. The exceptional pair
may also be compatible. This is the exact positive gluing criterion. -/
theorem fiveCompatibleLift {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (e : Fin 4 → ℝ)
    (he : ∀ j, e j=1 ∨ e j= -1)
    (hs : ∑ j, e j*Real.sqrt (B 0 j*B 1 j)=0)
    (hpos : ∀ j, 0 < B 2 j+B 3 j)
    (hFive : ∃ a b : Fin 4, a≠b ∧
      ∀ j k : Fin 4, j≠k → ¬ ((j=a ∧ k=b) ∨ (j=b ∧ k=a)) →
        TopWitnessCompatible B e j k) :
    IsOrthostochastic B := by
  obtain ⟨a,b,hab,hFive⟩ := hFive
  obtain ⟨i,hia,hib⟩ := existsThird a b
  apply topWitnessStarLift hB e he hs (hpos i)
  intro j hj
  apply hFive i j hj.symm
  rintro (⟨ha,_⟩ | ⟨hb,_⟩)
  · exact hia ha
  · exact hib hb



/-- Group reflection gluing for the multiply-balanced residual plane.
The coefficient sum of the second coordinate is zero within the first pair.
The second pair may be reflected in the V coordinate; cross compatibility in
one orientation handles the identically-zero group-form case. -/
theorem pairedChordReflection (a b d : Fin 4 → ℝ)
    (hsum : ∀ p : ℝ × ℝ, ∑ j, (a j*p.1+b j*p.2-d j)=0)
    (hb : b 0+b 1=0)
    (hA : ∃ p, OnChord (a 0) (b 0) (d 0) p ∧ OnChord (a 1) (b 1) (d 1) p)
    (hB : ∃ q, OnChord (a 2) (b 2) (d 2) q ∧ OnChord (a 3) (b 3) (d 3) q)
    (hCross : ∃ p, OnChord (a 0) (b 0) (d 0) p ∧
      (OnChord (a 2) (b 2) (d 2) p ∨ OnChord (a 2) (-b 2) (d 2) p)) :
    (∃ p, ∀ j, OnChord (a j) (b j) (d j) p) ∨
    (∃ p, ∀ j, OnChord (a j) (if j=2 ∨ j=3 then -b j else b j) (d j) p) := by
  classical
  obtain ⟨p,hp0,hp1⟩ := hA
  obtain ⟨q,hq2,hq3⟩ := hB
  have hp : (a 0+a 1)*p.1=d 0+d 1 := by
    linear_combination hp0.2+hp1.2-p.2*hb
  have hq : (a 0+a 1)*q.1=d 0+d 1 := by
    have hs := hsum q
    simp only [Fin.sum_univ_four] at hs
    linear_combination hs-hq2.2-hq3.2-q.2*hb
  by_cases ha : a 0+a 1=0
  · have hd : d 0+d 1=0 := by rw [ha,zero_mul] at hp; exact hp.symm
    have hAzero : ∀ w : ℝ × ℝ,
        (a 0*w.1+b 0*w.2-d 0)+(a 1*w.1+b 1*w.2-d 1)=0 := by
      intro w
      linear_combination w.1*ha+w.2*hb-hd
    have hBzero : ∀ w : ℝ × ℝ,
        (a 2*w.1+b 2*w.2-d 2)+(a 3*w.1+b 3*w.2-d 3)=0 := by
      intro w
      have hs := hsum w
      simp only [Fin.sum_univ_four] at hs
      linarith [hAzero w]
    obtain ⟨w,hw0,hw2 | hw2⟩ := hCross
    · have hw1 : OnChord (a 1) (b 1) (d 1) w := ⟨hw0.1,by linarith [hAzero w,hw0.2]⟩
      have hw3 : OnChord (a 3) (b 3) (d 3) w := ⟨hw0.1,by linarith [hBzero w,hw2.2]⟩
      left; refine ⟨w,?_⟩; intro j; fin_cases j <;> assumption
    · let w' : ℝ × ℝ := (w.1,-w.2)
      have hw2' : OnChord (a 2) (b 2) (d 2) w' := by
        refine ⟨?_,?_⟩
        · change w.1^2+(-w.2)^2=1
          rw [neg_sq]; exact hw0.1
        · change a 2*w.1+b 2*(-w.2)=d 2
          have h := hw2.2
          linarith
      have hw3' : OnChord (a 3) (b 3) (d 3) w' := ⟨hw2'.1,by linarith [hBzero w',hw2'.2]⟩
      have hw3 : OnChord (a 3) (-b 3) (d 3) w := by
        refine ⟨hw0.1,?_⟩
        have h := hw3'.2
        change a 3*w.1+b 3*(-w.2)=d 3 at h
        linarith
      have hw1 : OnChord (a 1) (b 1) (d 1) w := ⟨hw0.1,by linarith [hAzero w,hw0.2]⟩
      right; refine ⟨w,?_⟩
      intro j; fin_cases j <;> simp <;> assumption
  · have hx : p.1=q.1 := by
      have h : (a 0+a 1)*(p.1-q.1)=0 := by linear_combination hp-hq
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)
    have hy : p.2^2=q.2^2 := by
      have h1 := hp0.1
      have h2 := hq2.1
      change p.1^2+p.2^2=1 at h1
      change q.1^2+q.2^2=1 at h2
      rw [hx] at h1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hy | hy
    · have heq : p=q := Prod.ext hx hy
      subst q
      left; refine ⟨p,?_⟩; intro j; fin_cases j <;> assumption
    · have hp2 : OnChord (a 2) (-b 2) (d 2) p := by
        refine ⟨hp0.1,?_⟩
        rw [hx,hy]
        simpa using hq2.2
      have hp3 : OnChord (a 3) (-b 3) (d 3) p := by
        refine ⟨hp0.1,?_⟩
        rw [hx,hy]
        simpa using hq3.2
      right; refine ⟨p,?_⟩; intro j; fin_cases j <;> simp <;> assumption



private def groupCombine (x : Fin 4 → ℝ) (p q : ℝ) : Fin 4 → ℝ :=
  fun j => (if j=0 ∨ j=1 then p else q) * x j

private theorem groupDot (x y : Fin 4 → ℝ) (p q r s : ℝ) :
    ∑ j, groupCombine x p q j * groupCombine y r s j =
      p*r*(x 0*y 0+x 1*y 1)+q*s*(x 2*y 2+x 3*y 3) := by
  simp [groupCombine,Fin.sum_univ_four]
  ring

private def pairCompletion (u v : Fin 4 → ℝ) (s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i =>
  let α := Real.sqrt (u 0^2+u 1^2)
  let β := Real.sqrt (u 2^2+u 3^2)
  let γ := Real.sqrt (v 0^2+v 1^2)
  let δ := Real.sqrt (v 2^2+v 3^2)
  if i=0 then groupCombine u 1 1
  else if i=1 then groupCombine v 1 s
  else if i=2 then groupCombine u (β/α) (-α/β)
  else groupCombine v (δ/γ) (-s*γ/δ)

private theorem pairCompletionOrthogonal (u v : Fin 4 → ℝ)
    (hu : ∑ j,u j^2=1) (hv : ∑ j,v j^2=1)
    (hA : u 0*v 0+u 1*v 1=0) (hB : u 2*v 2+u 3*v 3=0)
    (huA : 0<u 0^2+u 1^2) (huB : 0<u 2^2+u 3^2)
    (hvA : 0<v 0^2+v 1^2) (hvB : 0<v 2^2+v 3^2)
    (s : ℝ) (hs : s^2=1) :
    pairCompletion u v s ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  let α := Real.sqrt (u 0^2+u 1^2)
  let β := Real.sqrt (u 2^2+u 3^2)
  let γ := Real.sqrt (v 0^2+v 1^2)
  let δ := Real.sqrt (v 2^2+v 3^2)
  have ha : α^2=u 0^2+u 1^2 := Real.sq_sqrt huA.le
  have hb : β^2=u 2^2+u 3^2 := Real.sq_sqrt huB.le
  have hg : γ^2=v 0^2+v 1^2 := Real.sq_sqrt hvA.le
  have hd : δ^2=v 2^2+v 3^2 := Real.sq_sqrt hvB.le
  have ha' : α≠0 := ne_of_gt (Real.sqrt_pos.2 huA)
  have hb' : β≠0 := ne_of_gt (Real.sqrt_pos.2 huB)
  have hg' : γ≠0 := ne_of_gt (Real.sqrt_pos.2 hvA)
  have hd' : δ≠0 := ne_of_gt (Real.sqrt_pos.2 hvB)
  have hu' : α^2+β^2=1 := by rw [ha,hb]; simpa [Fin.sum_univ_four,add_assoc] using hu
  have hv' : γ^2+δ^2=1 := by rw [hg,hd]; simpa [Fin.sum_univ_four,add_assoc] using hv
  have hA' : v 0*u 0+v 1*u 1=0 := by simpa [mul_comm] using hA
  have hB' : v 2*u 2+v 3*u 3=0 := by simpa [mul_comm] using hB
  let U := pairCompletion u v s
  have hU0 : U 0=groupCombine u 1 1 := by simp [U,pairCompletion]
  have hU1 : U 1=groupCombine v 1 s := by simp [U,pairCompletion]
  have hU2 : U 2=groupCombine u (β/α) (-α/β) := by simp [U,pairCompletion,α,β]
  have hU3 : U 3=groupCombine v (δ/γ) (-s*γ/δ) := by simp [U,pairCompletion,γ,δ]
  have g00 : (∑ j, (U 0) j*(U 0) j)=1 := by
    rw [hU0,groupDot]
    simp only [← pow_two,← ha,← hb]
    simpa using hu'
  have g11 : (∑ j, (U 1) j*(U 1) j)=1 := by
    rw [hU1,groupDot]
    simp only [← pow_two,← hg,← hd,hs,one_mul]
    simpa using hv'
  have g22 : (∑ j, (U 2) j*(U 2) j)=1 := by
    rw [hU2,groupDot]
    simp only [← pow_two,← ha,← hb]
    calc
      _ = β^2+α^2 := by field_simp [ha',hb']
      _ = 1 := by linarith
  have g33 : (∑ j, (U 3) j*(U 3) j)=1 := by
    rw [hU3,groupDot]
    simp only [← pow_two,← hg,← hd]
    calc
      _ = δ^2+s^2*γ^2 := by field_simp [hg',hd']
      _ = 1 := by rw [hs,one_mul]; linarith
  have g01 : (∑ j, (U 0) j*(U 1) j)=0 := by rw [hU0,hU1,groupDot,hA,hB]; simp
  have g02 : (∑ j, (U 0) j*(U 2) j)=0 := by
    rw [hU0,hU2,groupDot]
    simp only [one_mul,← pow_two,← ha,← hb]
    field_simp [ha',hb']
    ring
  have g03 : (∑ j, (U 0) j*(U 3) j)=0 := by rw [hU0,hU3,groupDot,hA,hB]; simp
  have g12 : (∑ j, (U 1) j*(U 2) j)=0 := by rw [hU1,hU2,groupDot,hA',hB']; simp
  have g13 : (∑ j, (U 1) j*(U 3) j)=0 := by
    rw [hU1,hU3,groupDot]
    simp only [one_mul,← pow_two,← hg,← hd]
    calc
      _ = γ*δ*(1-s^2) := by field_simp [hg',hd']; ring
      _ = 0 := by rw [hs,sub_self,mul_zero]
  have g23 : (∑ j, (U 2) j*(U 3) j)=0 := by rw [hU2,hU3,groupDot,hA,hB]; simp
  have g10 : (∑ j, (U 1) j*(U 0) j)=0 := by simpa [mul_comm] using g01
  have g20 : (∑ j, (U 2) j*(U 0) j)=0 := by simpa [mul_comm] using g02
  have g30 : (∑ j, (U 3) j*(U 0) j)=0 := by simpa [mul_comm] using g03
  have g21 : (∑ j, (U 2) j*(U 1) j)=0 := by simpa [mul_comm] using g12
  have g31 : (∑ j, (U 3) j*(U 1) j)=0 := by simpa [mul_comm] using g13
  have g32 : (∑ j, (U 3) j*(U 2) j)=0 := by simpa [mul_comm] using g23
  change U ∈ Matrix.orthogonalGroup (Fin 4) ℝ
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i k
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  change (∑ j, (U i) j*(U k) j)=_
  fin_cases i <;> fin_cases k <;>
    first | exact g00 | exact g11 | exact g22 | exact g33 | exact g01 |
      exact g02 | exact g03 | exact g12 | exact g13 | exact g23 |
      exact g10 | exact g20 | exact g30 | exact g21 | exact g31 | exact g32



/-- The actual paired residual-plane gluing for a selected upper signed pair.
The two coordinate groups (0,1) and (2,3) are separately orthogonal under
that witness. If both within-group column pairs can use compatible actual
naive witnesses, the original matrix lifts (one may flip the second group). -/
theorem pairedTopWitnessLift {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ doublyStochastic ℝ (Fin 4)) (hpos : ∀ i j, 0 < B i j)
    (hN : SatisfiesNaive B) (e : Fin 4 → ℝ) (he : ∀ j, e j=1 ∨ e j= -1)
    (hA : e 0*Real.sqrt (B 0 0*B 1 0)+e 1*Real.sqrt (B 0 1*B 1 1)=0)
    (hBpair : e 2*Real.sqrt (B 0 2*B 1 2)+e 3*Real.sqrt (B 0 3*B 1 3)=0)
    (hCA : TopWitnessCompatible B e 0 1) (hCB : TopWitnessCompatible B e 2 3) :
    IsOrthostochastic B := by
  classical
  have hD := mem_doublyStochastic_iff_sum.mp hB
  let u := fun j : Fin 4 => Real.sqrt (B 0 j)
  let v := fun j : Fin 4 => e j*Real.sqrt (B 1 j)
  have huSq : ∀ j, (u j)^2=B 0 j := fun j => Real.sq_sqrt (hD.1 0 j)
  have hvSq : ∀ j, (v j)^2=B 1 j := by
    intro j; rcases he j with hj | hj <;> simp [v,hj,Real.sq_sqrt (hD.1 1 j)]
  have hu : ∑ j, (u j)^2=1 := by simp_rw [huSq]; exact hD.2.1 0
  have hv : ∑ j, (v j)^2=1 := by simp_rw [hvSq]; exact hD.2.1 1
  have huA : 0<(u 0)^2+(u 1)^2 := by rw [huSq,huSq]; exact add_pos (hpos 0 0) (hpos 0 1)
  have huB : 0<(u 2)^2+(u 3)^2 := by rw [huSq,huSq]; exact add_pos (hpos 0 2) (hpos 0 3)
  have hvA : 0<(v 0)^2+(v 1)^2 := by rw [hvSq,hvSq]; exact add_pos (hpos 1 0) (hpos 1 1)
  have hvB : 0<(v 2)^2+(v 3)^2 := by rw [hvSq,hvSq]; exact add_pos (hpos 1 2) (hpos 1 3)
  have hGA : u 0*v 0+u 1*v 1=0 := by
    rw [Real.sqrt_mul (hD.1 0 0),Real.sqrt_mul (hD.1 0 1)] at hA
    dsimp [u,v]
    linear_combination hA
  have hGB : u 2*v 2+u 3*v 3=0 := by
    rw [Real.sqrt_mul (hD.1 0 2),Real.sqrt_mul (hD.1 0 3)] at hBpair
    dsimp [u,v]
    linear_combination hBpair
  let U := pairCompletion u v 1
  let V := pairCompletion u v (-1)
  have hU := pairCompletionOrthogonal u v hu hv hGA hGB huA huB hvA hvB 1 (by norm_num)
  have hV := pairCompletionOrthogonal u v hu hv hGA hGB huA huB hvA hvB (-1) (by norm_num)
  let e' := fun j : Fin 4 => if j=0 ∨ j=1 then e j else -e j
  have hTopU : ∀ j, U 0 j=Real.sqrt (B 0 j) ∧ U 1 j=e j*Real.sqrt (B 1 j) := by
    intro j; simp [U,pairCompletion,groupCombine,u,v]
  have hTopV : ∀ j, V 0 j=Real.sqrt (B 0 j) ∧ V 1 j=e' j*Real.sqrt (B 1 j) := by
    intro j
    simp [V,pairCompletion,groupCombine,u,v,e']
  have hTopUSq : ∀ j, (U 0 j)^2=B 0 j ∧ (U 1 j)^2=B 1 j := by
    intro j
    rw [(hTopU j).1,(hTopU j).2]
    exact ⟨huSq j,hvSq j⟩
  have hV2 : ∀ j,V 2 j=U 2 j := by intro j; simp [V,U,pairCompletion]
  have hV3 : ∀ j,V 3 j=if j=2 ∨ j=3 then -U 3 j else U 3 j := by
    intro j
    fin_cases j <;> simp [V,U,pairCompletion,groupCombine] <;> ring
  have hTopVSq : ∀ j, (V 0 j)^2=B 0 j ∧ (V 1 j)^2=B 1 j := by
    intro j
    rw [(hTopV j).1,(hTopV j).2]
    refine ⟨huSq j,?_⟩
    by_cases hj : j=0 ∨ j=1
    · simpa [e',hj] using hvSq j
    · simpa [e',hj,v,mul_pow] using hvSq j
  have hComp : ∀ (W : Matrix (Fin 4) (Fin 4) ℝ) (g : Fin 4 → ℝ),
      W ∈ Matrix.orthogonalGroup (Fin 4) ℝ →
      (∀ j, W 0 j=Real.sqrt (B 0 j) ∧ W 1 j=g j*Real.sqrt (B 1 j)) →
      ∀ j k, j≠k → TopWitnessCompatible B g j k → ResidualCompatible B W j k := by
    intro W g hW hTop j k hjk hC
    obtain ⟨f,hf0,hf1,hf,hfs⟩ := hC
    have h0 : f 0*Real.sqrt (B 0 j*B 0 k)=W 0 j*W 0 k := by
      rw [hf0,(hTop j).1,(hTop k).1,Real.sqrt_mul (hD.1 0 j),one_mul]
    have h1 : f 1*Real.sqrt (B 1 j*B 1 k)=W 1 j*W 1 k := by
      rw [hf1,(hTop j).2,(hTop k).2,Real.sqrt_mul (hD.1 1 j)]
      ring
    exact compatibleOfColumnSigns hW hjk f hf hfs h0 h1
  let a := fun j : Fin 4 => (U 2 j)^2-(U 3 j)^2
  let b := fun j : Fin 4 => 2*U 2 j*U 3 j
  let d := fun j : Fin 4 => 2*B 2 j-((U 2 j)^2+(U 3 j)^2)
  have hsum : ∀ p : ℝ × ℝ, ∑ j, (a j*p.1+b j*p.2-d j)=0 :=
    residualChordSum hB hU
  have hb : b 0+b 1=0 := by
    calc
      _ = 2*(Real.sqrt (u 2^2+u 3^2)/Real.sqrt (u 0^2+u 1^2))*
          (Real.sqrt (v 2^2+v 3^2)/Real.sqrt (v 0^2+v 1^2))*
            (u 0*v 0+u 1*v 1) := by
        simp [b,U,pairCompletion,groupCombine]
        ring
      _ = 0 := by rw [hGA,mul_zero]
  have hApt : ∃ p, OnChord (a 0) (b 0) (d 0) p ∧ OnChord (a 1) (b 1) (d 1) p :=
    compatibleResidualChords hB hU hTopUSq (add_pos (hpos 2 0) (hpos 3 0))
      (hComp U e hU hTopU 0 1 (by decide) hCA)
  have hBpt : ∃ q, OnChord (a 2) (b 2) (d 2) q ∧ OnChord (a 3) (b 3) (d 3) q :=
    compatibleResidualChords hB hU hTopUSq (add_pos (hpos 2 2) (hpos 3 2))
      (hComp U e hU hTopU 2 3 (by decide) hCB)
  have hVChord : ∀ j p, residualChord B V j p ↔
      OnChord (a j) (if j=2 ∨ j=3 then -b j else b j) (d j) p := by
    intro j p
    unfold residualChord a b d
    rw [hV2,hV3]
    split_ifs <;> simp [mul_neg]
  have hCross : ∃ p, OnChord (a 0) (b 0) (d 0) p ∧
      (OnChord (a 2) (b 2) (d 2) p ∨ OnChord (a 2) (-b 2) (d 2) p) := by
    obtain ⟨f,hf,hfs⟩ := (hN 0 2 (by decide)).1
    let g := fun i : Fin 4 => f 0*f i
    have hg0 : g 0=1 := by rcases hf 0 with hf0 | hf0 <;> simp [g,hf0]
    have hgs : ∀ i,g i=1 ∨ g i= -1 := by
      intro i; rcases hf 0 with hf0 | hf0 <;> rcases hf i with hfi | hfi <;> simp [g,hf0,hfi]
    have hgb : ∑ i,g i*Real.sqrt (B i 0*B i 2)=0 := by
      calc
        _ = f 0*(∑ i,f i*Real.sqrt (B i 0*B i 2)) := by
          rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; dsimp [g]; ring
        _ = 0 := by rw [hfs,mul_zero]
    have hg1 : g 1=e 0*e 2 ∨ g 1=e' 0*e' 2 := by
      rcases hgs 1 with hg | hg <;> rcases he 0 with he0 | he0 <;>
        rcases he 2 with he2 | he2 <;> simp [hg,he0,he2,e']
    rcases hg1 with hg1 | hg1
    · obtain ⟨p,hp0,hp2⟩ := compatibleResidualChords hB hU hTopUSq
        (add_pos (hpos 2 0) (hpos 3 0))
        (hComp U e hU hTopU 0 2 (by decide) ⟨g,hg0,hg1,hgs,hgb⟩)
      exact ⟨p,hp0,Or.inl hp2⟩
    · obtain ⟨p,hp0,hp2⟩ := compatibleResidualChords hB hV hTopVSq
        (add_pos (hpos 2 0) (hpos 3 0))
        (hComp V e' hV hTopV 0 2 (by decide) ⟨g,hg0,hg1,hgs,hgb⟩)
      refine ⟨p,?_,Or.inr ?_⟩
      · have h := (hVChord 0 p).1 hp0
        simpa using h
      · have h := (hVChord 2 p).1 hp2
        simpa using h
  rcases pairedChordReflection a b d hsum hb hApt hBpt hCross with h | h
  · exact residualChordLift hB hU hTopUSq h
  · obtain ⟨p,hp⟩ := h
    exact residualChordLift hB hV hTopVSq ⟨p,fun j => (hVChord j p).2 (hp j)⟩


end D5.S3.Quantum.Matrix.Orthostochastic.ChenDeyNaiveEquationsFourChord
