/- GID: D5/S3/Quantum/Recovery/Projection/SequentialOutsiderPhase
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/SequentialOutsiderPhase
   mirror-E: none(waiver:normalized-sequential-outsider-phase)
   anchors: []
   utility: none
   digest: Normalized actual row-shift moment collapse and exact first-outsider phase selector. -/
import D5.S3.Quantum.Recovery.Projection.SymmetricRowRisk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.SequentialOutsiderPhase
open IncidenceRecoveryCone SymmetricRowRisk
noncomputable section

variable {A : Type*} [Fintype A]

/-- The literal cost-preserving change from an outside source's own
route to a specified forward destination. Rows are destinations. -/
def columnShift {I : Type*} [DecidableEq I] (θ : I → ℝ)
    (k : ℝ) (j l : I) (d c : I) : ℝ :=
  (if d = l ∧ c = j then 1 else 0) -
    (if d = j ∧ c = j then k * θ l / θ j else 0)

/-- Normalized density moment for an outside row. The factor v
represents the outside conditional mass p/r, including the r = 0
boundary chart. No division by r occurs. -/
def normalizedMoment {I : Type*} (θ : I → ℝ)
    (p v : A → I → ℝ) (ω : A → ℝ) (i j : I) : ℝ :=
  ∑ a, ω a * (v a i / θ i) * (p a j / θ j)

private theorem singleReturn {I : Type*} [Fintype I] [DecidableEq I]
    (d c : I) (b : ℝ) (v p : I → ℝ) :
    bilinear (fun l i => if l = d ∧ i = c then b else 0) v p =
      b * v c * p d := by
  unfold bilinear
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · intro l _ hl
    simp [hl]
  · simp

private theorem shiftReturn {I : Type*} [Fintype I] [DecidableEq I]
    (θ : I → ℝ) (k : ℝ) (j l : I) (v p : I → ℝ) :
    bilinear (columnShift θ k j l) v p =
      v j * p l - (k * θ l / θ j) * v j * p j := by
  have h := singleReturn l j (1 : ℝ) v p
  have h' := singleReturn j j (k * θ l / θ j) v p
  unfold bilinear at h h' ⊢
  unfold columnShift
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  rw [h,h']
  ring

private theorem expectedShift {I : Type*} [Fintype I] [DecidableEq I]
    (θ : I → ℝ) (hθ : ∀ i,0 < θ i) (k : ℝ)
    (p v : A → I → ℝ) (ω : A → ℝ) (j l : I) :
    (∑ a, ω a * bilinear (columnShift θ k j l) (v a) (p a)) =
      θ j * θ l * (normalizedMoment θ p v ω j l -
        k * normalizedMoment θ p v ω j j) := by
  unfold normalizedMoment
  calc
    _ = ∑ a,θ j * θ l * (ω a * (v a j / θ j) * (p a l / θ l) -
          k * (ω a * (v a j / θ j) * (p a j / θ j))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [shiftReturn]
      field_simp [ne_of_gt (hθ j),ne_of_gt (hθ l)] <;> ring
    _ = _ := by
      rw [←Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum]

private theorem momentKernel {I : Type*} [Fintype I]
    (θ z : I → ℝ) (p v : A → I → ℝ) (ω : A → ℝ)
    (hk : ∀ a, (∑ j,p a j * (z j / θ j)) = 0) (i : I) :
    (∑ j,normalizedMoment θ p v ω i j * z j) = 0 := by
  unfold normalizedMoment
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have H (a : A) :
      (∑ j,ω a * (v a i / θ i) * (p a j / θ j) * z j) = 0 := by
    calc
      _ = ∑ j,(ω a * (v a i / θ i)) * (p a j * (z j / θ j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [←Finset.mul_sum,hk a,mul_zero]
  simp_rw [H]
  simp

private theorem momentSymm (h : ℕ) (θ : Fin (h+2) → ℝ)
    (p v : A → Fin (h+2) → ℝ) (ω r : A → ℝ)
    (hf : ∀ a i,i.val < h → p a i = r a * v a i)
    (i j : Fin (h+2)) (hi : i.val < h) (hj : j.val < h) :
    normalizedMoment θ p v ω i j = normalizedMoment θ p v ω j i := by
  unfold normalizedMoment
  apply Finset.sum_congr rfl
  intro a _
  rw [hf a i hi,hf a j hj]
  ring

private theorem triangularCollapse (h : ℕ) (k : ℝ) (hk : 0 < k)
    (z : Fin (h+2) → ℝ) (M : Fin (h+2) → Fin (h+2) → ℝ)
    (hz : ∀ i,i.val < h → z i ≠ 0)
    (hrow : ∀ i,i.val < h → (∑ j,M i j * z j) = 0)
    (hrec : ∀ i,i.val < h →
      z i + k * (∑ j : Fin (h+2), if i < j then z j else 0) = 0)
    (htie : ∀ i j,i.val < h → i < j → M i j = k * M i i)
    (hsym : ∀ i j,i.val < h → j.val < h → M i j = M j i) :
    ∀ i,i.val+1 < h → M i i = 0 := by
  classical
  have hprefix (i : Fin (h+2)) (hi : i.val < h) :
      (∑ j : Fin (h+2), if j < i then k * M j j * z j else 0) = 0 := by
    have he (j : Fin (h+2)) : M i j * z j =
        (if j < i then k * M j j * z j else 0) +
        (if j = i then M i i * z i else 0) +
        (k * M i i) * (if i < j then z j else 0) := by
      rcases lt_trichotomy j i with hlt|heq|hgt
      · have hj : j.val < h := lt_trans (show j.val < i.val from hlt) hi
        rw [hsym i j hi hj,htie j i hj hlt]
        simp [hlt,ne_of_lt hlt,not_lt_of_ge hlt.le]
      · subst j
        simp
      · rw [htie i j hi hgt]
        simp [hgt,ne_of_gt hgt,not_lt_of_ge hgt.le]
    have hh : (∑ j : Fin (h+2), (
        (if j < i then k * M j j * z j else 0) +
        (if j = i then M i i * z i else 0) +
        (k * M i i) * (if i < j then z j else 0))) = 0 := by
      calc
        _ = ∑ j,M i j * z j := Finset.sum_congr rfl (fun j _ => (he j).symm)
        _ = 0 := hrow i hi
    simp_rw [Finset.sum_add_distrib] at hh
    have hdiag : (∑ j : Fin (h+2),if j = i then M i i * z i else 0) =
        M i i * z i := by simp
    rw [hdiag,←Finset.mul_sum] at hh
    have hr := congrArg (fun x : ℝ => M i i * x) (hrec i hi)
    simp only [mul_zero] at hr
    nlinarith only [hh,hr]
  have all : ∀ n : ℕ, ∀ i : Fin (h+2), i.val = n → n+1 < h → M i i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hval hi
      let j : Fin (h+2) := ⟨n+1,by omega⟩
      have hj : j.val < h := hi
      have hs := hprefix j hj
      have hsum : (∑ l : Fin (h+2),if l < j then k * M l l * z l else 0) =
          k * M i i * z i := by
        rw [Finset.sum_eq_single i]
        · have hlt : i < j := by show i.val < j.val; dsimp [j]; omega
          simp [hlt]
        · intro l _ hli
          by_cases hlt : l < j
          · have hlt' : l.val < n := by
              have hne : l.val ≠ n := by
                intro he
                apply hli
                exact Fin.ext (he.trans hval.symm)
              have hv : l.val < j.val := hlt
              dsimp [j] at hv
              omega
            rw [if_pos hlt,ih l.val hlt' l rfl (by omega),mul_zero,zero_mul]
          · simp [hlt]
        · simp
      rw [hsum] at hs
      have h1 := (mul_eq_zero.mp hs).resolve_right (hz i (by omega))
      exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hk)
  intro i hi
  exact all i.val i rfl hi

/-- Normalized finite adversary laws annihilating every literal
budget-preserving forward column shift in a sequential rank-one route
have no outside proportion on any source except the first-added
outsider (last in the outside topological order). The conclusion
includes r = 0 direction atoms; these cannot hide in a vanishing
diagonal moment. -/
theorem actual_normalized_outsider_collapse (h : ℕ) (k : ℝ) (hk : 0 < k)
    (θ z : Fin (h+2) → ℝ) (hθ : ∀ i,0 < θ i)
    (hz : ∀ i,i.val < h → z i ≠ 0)
    (p v : A → Fin (h+2) → ℝ) (ω r : A → ℝ)
    (hp : ∀ a,prob (p a)) (hv : ∀ a,prob (v a))
    (hω : ∀ a,0 ≤ ω a)
    (hf : ∀ a i,i.val < h → p a i = r a * v a i)
    (hboundary : ∀ a,r a = 0 → 0 < p a ⟨h,by omega⟩)
    (hker : ∀ a,(∑ j,p a j * (z j / θ j)) = 0)
    (hrec : ∀ i,i.val < h →
      z i + k * (∑ j : Fin (h+2),if i < j then z j else 0) = 0)
    (hann : ∀ i j,i.val < h → i < j →
      (∑ a,ω a * bilinear (columnShift θ k i j) (v a) (p a)) = 0) :
    ∀ i,i.val+1 < h → ∀ a,0 < ω a → v a i = 0 := by
  classical
  let M := normalizedMoment θ p v ω
  have htie (i j : Fin (h+2)) (hi : i.val < h) (hij : i < j) :
      M i j = k * M i i := by
    have hh := hann i j hi hij
    rw [expectedShift θ hθ k p v ω i j] at hh
    have hpos : θ i * θ j ≠ 0 := mul_ne_zero (ne_of_gt (hθ i)) (ne_of_gt (hθ j))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hpos)
  have hc := triangularCollapse h k hk z M hz
    (fun i _ => momentKernel θ z p v ω hker i) hrec htie
    (fun i j hi hj => momentSymm h θ p v ω r hf i j hi hj)
  have termNonneg (a : A) (i j : Fin (h+2)) :
      0 ≤ ω a * (v a i / θ i) * (p a j / θ j) :=
    mul_nonneg (mul_nonneg (hω a) (div_nonneg ((hv a).1 i) (hθ i).le))
      (div_nonneg ((hp a).1 j) (hθ j).le)
  have zeroTerm (i j : Fin (h+2)) (hm : M i j = 0) (a : A) :
      ω a * (v a i / θ i) * (p a j / θ j) = 0 := by
    have hh := Finset.single_le_sum (f := fun b : A =>
      ω b * (v b i / θ i) * (p b j / θ j)) (fun b _ => termNonneg b i j)
      (Finset.mem_univ a)
    change ω a * (v a i / θ i) * (p a j / θ j) ≤ M i j at hh
    rw [hm] at hh
    exact le_antisymm hh (termNonneg a i j)
  intro i hi a ha
  have hii := hc i hi
  by_contra hvi
  have hleft : 0 < ω a * (v a i / θ i) :=
    mul_pos ha (div_pos (lt_of_le_of_ne ((hv a).1 i) (Ne.symm hvi)) (hθ i))
  have hpzero : p a i = 0 := by
    have hh := zeroTerm i i hii a
    have hq := (mul_eq_zero.mp hh).resolve_left (ne_of_gt hleft)
    exact (div_eq_zero_iff.mp hq).resolve_right (ne_of_gt (hθ i))
  have hrzero : r a = 0 := by
    have hh := hf a i (by omega)
    rw [hpzero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right hvi
  let j : Fin (h+2) := ⟨h,by omega⟩
  have hj : i < j := by show i.val < j.val; dsimp [j]; omega
  have hm : M i j = 0 := by rw [htie i j (by omega) hj,hii,mul_zero]
  have hh := zeroTerm i j hm a
  have hpos := mul_pos hleft (div_pos (hboundary a hrzero) (hθ j))
  exact (ne_of_gt hpos) hh

/-- Active coordinate on the rank-one one-outsider tight line. -/
def phaseP (k lam r : ℝ) : ℝ := (1+(lam-1)*r)/(k+1)

def phaseR (k lam : ℝ) : ℝ := k/(k+lam)
def phaseC (k lam : ℝ) : ℝ := (k-1)/(k-1+2*lam)

/-- The exact threshold from the normalized first-order variance
polynomial. The upper chord is selected for positive cubic coefficient
and the point value for negative cubic coefficient. -/
def phaseGamma (k lam c V1 V2 V3 : ℝ) : ℝ :=
  c + (V1+V2*phaseC k lam+V3*phaseC k lam*
    (if 0 ≤ V3 then phaseR k lam else phaseC k lam)) /
      (lam*phaseP k lam (phaseC k lam))

def phaseMargin (k lam c V1 V2 V3 g B r : ℝ) : ℝ :=
  -lam*phaseP k lam r*(c-g)-(V1+V2*r+V3*r^2)+B*(r-phaseC k lam)

/-- Exact strict normalized phase-margin feasibility. The scalar tilt
is the free cost-preserving first-outsider column shift; the three V
coefficients are those of its literal tight-line variance polynomial.
The result covers both endpoint-chord and interior-point branches. -/
private theorem phase_selector (k lam c V1 V2 V3 g : ℝ)
    (hk : 1 < k) (hlam : 0 < lam) :
    (∃ B : ℝ, ∀ r : ℝ,0 ≤ r → r ≤ phaseR k lam →
      0 < phaseMargin k lam c V1 V2 V3 g B r) ↔
    phaseGamma k lam c V1 V2 V3 < g := by
  let R := phaseR k lam
  let Q := phaseC k lam
  have hk0 : 0 < k := by linarith
  have h1 : 0 < k+lam := by positivity
  have h2 : 0 < k-1+2*lam := by linarith
  have h3 : 0 < k+1 := by linarith
  have hR : 0 < R := div_pos hk0 h1
  have hQ : 0 < Q := div_pos (sub_pos.mpr hk) h2
  have hdiff : R-Q=lam*(k+1)/((k+lam)*(k-1+2*lam)) := by
    dsimp [R,Q,phaseR,phaseC]
    field_simp [ne_of_gt h1,ne_of_gt h2] <;> ring
  have hQR : Q < R := by
    have hh : 0 < lam*(k+1)/((k+lam)*(k-1+2*lam)) :=
      div_pos (mul_pos hlam h3) (mul_pos h1 h2)
    linarith
  have hP : phaseP k lam Q=lam/(k-1+2*lam) := by
    dsimp [phaseP,Q,phaseC]
    field_simp [ne_of_gt h2,ne_of_gt h3] <;> ring
  have hden : 0 < lam*phaseP k lam Q := by
    rw [hP]; exact mul_pos hlam (div_pos hlam h2)
  let H := lam*phaseP k lam Q*(g-phaseGamma k lam c V1 V2 V3)
  have hH : 0 < H ↔ phaseGamma k lam c V1 V2 V3 < g := by
    change 0 < lam*phaseP k lam Q*(g-phaseGamma k lam c V1 V2 V3) ↔ _
    rw [mul_pos_iff_of_pos_left hden,sub_pos]
  have hcenter : H = -lam*phaseP k lam Q*(c-g) -
      (V1+V2*Q+V3*Q*(if 0 ≤ V3 then R else Q)) := by
    let N := V1+V2*Q+V3*Q*(if 0 ≤ V3 then R else Q)
    have hc : (lam*phaseP k lam Q) * (N/(lam*phaseP k lam Q))=N := by
      rw [mul_comm,div_mul_cancel₀ N (ne_of_gt hden)]
    change lam*phaseP k lam Q*(g-(c+N/(lam*phaseP k lam Q))) =
      -lam*phaseP k lam Q*(c-g)-N
    rw [mul_sub,mul_add,hc]
    ring
  constructor
  · rintro ⟨B,hB⟩
    apply hH.mp
    by_cases hV : 0 ≤ V3
    · have h0 := hB 0 (by norm_num) hR.le
      have hR' := hB R hR.le le_rfl
      have he : (R-Q)*phaseMargin k lam c V1 V2 V3 g B 0 +
          Q*phaseMargin k lam c V1 V2 V3 g B R = R*H := by
        rw [hcenter,if_pos hV]
        simp only [phaseMargin,phaseP]
        change (R-Q)*(-lam*((1+(lam-1)*0)/(k+1))*(c-g)-
          (V1+V2*0+V3*0^2)+B*(0-Q))+
          Q*(-lam*((1+(lam-1)*R)/(k+1))*(c-g)-
          (V1+V2*R+V3*R^2)+B*(R-Q)) = _
        ring
      have hh : 0 < R*H := by
        rw [←he]
        exact add_pos (mul_pos (sub_pos.mpr hQR) h0) (mul_pos hQ hR')
      exact (mul_pos_iff_of_pos_left hR).mp hh
    · have h := hB Q hQ.le hQR.le
      have he : phaseMargin k lam c V1 V2 V3 g B Q=H := by
        rw [hcenter,if_neg hV]
        unfold phaseMargin
        change -lam*phaseP k lam Q*(c-g)-(V1+V2*Q+V3*Q^2)+B*(Q-Q) = _
        ring
      rwa [he] at h
  · intro hg
    have hpos := hH.mpr hg
    by_cases hV : 0 ≤ V3
    · let B := V3*R+lam*((lam-1)/(k+1))*(c-g)+V2
      refine ⟨B,fun r hr hrR => ?_⟩
      have he : phaseMargin k lam c V1 V2 V3 g B r=H+V3*r*(R-r) := by
        rw [hcenter,if_pos hV]
        dsimp [phaseMargin,phaseP,B]
        change -lam*((1+(lam-1)*r)/(k+1))*(c-g)-(V1+V2*r+V3*r^2)+
          (V3*R+lam*((lam-1)/(k+1))*(c-g)+V2)*(r-Q) = _
        ring
      rw [he]
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (mul_nonneg hV hr) (sub_nonneg.mpr hrR))
    · let B := 2*V3*Q+lam*((lam-1)/(k+1))*(c-g)+V2
      refine ⟨B,fun r _ _ => ?_⟩
      have he : phaseMargin k lam c V1 V2 V3 g B r=H+(-V3)*(r-Q)^2 := by
        rw [hcenter,if_neg hV]
        dsimp [phaseMargin,phaseP,B]
        change -lam*((1+(lam-1)*r)/(k+1))*(c-g)-(V1+V2*r+V3*r^2)+
          (2*V3*Q+lam*((lam-1)/(k+1))*(c-g)+V2)*(r-Q) = _
        ring
      rw [he]
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (by linarith) (sq_nonneg _))


/-- Literal variance in the three-label restriction of the sequential
rank-one route. x=D+k*s; the three squared terms are its actual
row returns minus x, on the explicit tight line. -/
def tightVariance (k lam D s r : ℝ) : ℝ :=
  let x := D+k*s
  let a := phaseP k lam r
  let b := (k-(k+lam)*r)/(k+1)
  a*((x+k^2*s)*a+2*(x-k*lam*s)*r-x)^2 +
  b*(2*D*a+(x+s)*b+2*(x+lam*s)*r-x)^2 +
  r*((x+lam^2*s)*r-x)^2

private def hSlope1 (k lam D s : ℝ) : ℝ :=
  (D*(lam+2*k+1)-lam*k*(k+1)*s+k*(k+1)*s)/(k+1)
private def hSlope2 (k lam D s : ℝ) : ℝ :=
  D*(lam+k)/(k+1)+(lam+k)*s
private def hSlope3 (k lam D s : ℝ) : ℝ :=
  D+(lam^2+k)*s

def varianceOne (k lam D s : ℝ) : ℝ :=
  let u := -k*D/(k+1)
  let v := D/(k+1)
  (lam-1)/(k+1)*u^2+2/(k+1)*u*hSlope1 k lam D s -
    (k+lam)/(k+1)*v^2+2*k/(k+1)*v*hSlope2 k lam D s+(D+k*s)^2

def varianceTwo (k lam D s : ℝ) : ℝ :=
  let u := -k*D/(k+1)
  let v := D/(k+1)
  2*(lam-1)/(k+1)*u*hSlope1 k lam D s+(hSlope1 k lam D s)^2/(k+1) -
    2*(k+lam)/(k+1)*v*hSlope2 k lam D s+k*(hSlope2 k lam D s)^2/(k+1) -
      2*(D+k*s)*hSlope3 k lam D s

def varianceThree (k lam D s : ℝ) : ℝ :=
  (lam-1)*(lam+k)*(-D+lam*s*(k+1))^2/(k+1)^2

def activeCorrection (k D s : ℝ) : ℝ :=
  -(k^2-1)*D^2/(k+1)^2-2*k*D*s

private theorem tightVariance_expand (k lam D s r : ℝ) (hk : 1 < k) :
    tightVariance k lam D s r = k*D^2/(k+1)^2+
      varianceOne k lam D s*r+varianceTwo k lam D s*r^2+
        varianceThree k lam D s*r^3 := by
  have hn : k+1 ≠ 0 := by linarith
  unfold tightVariance varianceOne varianceTwo varianceThree phaseP
    hSlope1 hSlope2 hSlope3
  dsimp
  field_simp [hn] <;> ring

/-- The actual literal one-outsider tight variance has the stated
unfactored lower and factored highest coefficients. Substituting it
and the active binary correction into the strict normalized margin
test gives exactly the algebraic phase threshold. This is a scalar
first-order criterion, not an assertion of a native analytic
finite-W asymptotic or of the compact separation lift. -/
theorem actual_first_outsider_phase_selector (k lam D s g : ℝ)
    (hk : 1 < k) (hlam : 0 < lam) :
    (∀ r : ℝ, tightVariance k lam D s r = k*D^2/(k+1)^2+
      varianceOne k lam D s*r+varianceTwo k lam D s*r^2+
        varianceThree k lam D s*r^3) ∧
    ((∃ B : ℝ, ∀ r : ℝ,0 ≤ r → r ≤ phaseR k lam →
      0 < phaseMargin k lam (activeCorrection k D s)
        (varianceOne k lam D s) (varianceTwo k lam D s)
        (varianceThree k lam D s) g B r) ↔
      phaseGamma k lam (activeCorrection k D s)
        (varianceOne k lam D s) (varianceTwo k lam D s)
        (varianceThree k lam D s) < g) := by
  exact ⟨fun r => tightVariance_expand k lam D s r hk,
    phase_selector k lam (activeCorrection k D s)
      (varianceOne k lam D s) (varianceTwo k lam D s)
      (varianceThree k lam D s) g hk hlam⟩

#print axioms actual_normalized_outsider_collapse
#print axioms actual_first_outsider_phase_selector
end
end D5.S3.Quantum.Recovery.Projection.SequentialOutsiderPhase
