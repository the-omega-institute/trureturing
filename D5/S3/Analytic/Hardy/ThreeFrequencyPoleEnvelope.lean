/- GID: D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope
   generality: G
   mirror-B: D5/B/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Real.Sqrt]
   utility: none
   digest: Constrained poles have an attainable three-frequency delay envelope. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope

/-- The pole lies at −offset + i width, hence in the closed left half of the upper plane. -/
structure Pole where
  offset : ℝ
  width : ℝ
  left : 0 ≤ offset
  above : 0 < width

/-- Negative phase slope of the single all-pass factor with respect to log frequency. -/
def delay (P : Pole) (x : ℝ) : ℝ :=
  2 * P.width * x / ((x + P.offset)^2 + P.width^2)

def reading (L : List Pole) (x : ℝ) : ℝ := (L.map (delay · x)).sum

def envelope (a : ℝ) : ℝ := (41/40) * a / (1 + (81/1600)*a^2)

private def outer (P : Pole) : ℝ := (delay P (4/5) + delay P (5/4))/2

private theorem average_fraction (a v w : ℝ) (hs : v-w ≠ 0) (hl : v+w ≠ 0)
    (hd : v^2-w^2 ≠ 0) : (a/(v-w)+a/(v+w))/2 = a*v/(v^2-w^2) := by
  field_simp; ring

private theorem single (P : Pole) :
    0 < delay P 1 ∧ delay P 1 ≤ 1 ∧ outer P ≤ envelope (delay P 1) ∧
      (P.offset = 0 → outer P = envelope (delay P 1)) := by
  obtain ⟨t,p,ht,hp⟩ := P
  let D := (1+t)^2 + p^2
  let a := 2*p/D
  let b := 2*t/D
  let m := (1-t^2-p^2)/D
  let v := (41-b)/40
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hA : a ≤ 1 := by
    apply (div_le_iff₀ hD).2
    dsimp [D]
    nlinarith [sq_nonneg (p-1), sq_nonneg t]
  have hB : b ≤ 1 := by
    apply (div_le_iff₀ hD).2
    dsimp [D]
    nlinarith [sq_nonneg t, sq_nonneg p]
  have hv : 0 < v := by dsimp [v]; linarith
  have link : m^2 = 1-a^2-2*b := by
    dsimp [m,a,b,D]; field_simp; ring
  have hm : m^2 ≤ 1 := by nlinarith [sq_nonneg a]
  have hsmall : 0 < v - 9/40*m := by
    dsimp [v]; nlinarith [sq_nonneg (m-1)]
  have hlarge : 0 < v + 9/40*m := by
    dsimp [v]; nlinarith [sq_nonneg (m+1)]
  have hden : 0 < v^2-(9/40*m)^2 := by
    nlinarith [mul_pos hsmall hlarge]
  have hpoly : (41/40)*(v^2-(9/40*m)^2) - v*(1+(81/1600)*a^2) =
      b/40*(2*(41/40)+1+(81/1600)*a^2+(41/1600)*b) := by
    dsimp [v]; nlinarith only [link]
  have hc : 0 < 1+(81/1600)*a^2 := by positivity
  have identity : outer ⟨t,p,ht,hp⟩ = a*v/(v^2-(9/40*m)^2) := by
    have h1 : delay ⟨t,p,ht,hp⟩ (4/5) = a/(v-9/40*m) := by
      change 2*p*(4/5)/((4/5+t)^2+p^2)=_
      apply (div_eq_div_iff (by positivity) hsmall.ne').2
      dsimp [a,v,b,m,D]; field_simp; ring
    have h2 : delay ⟨t,p,ht,hp⟩ (5/4) = a/(v+9/40*m) := by
      change 2*p*(5/4)/((5/4+t)^2+p^2)=_
      apply (div_eq_div_iff (by positivity) hlarge.ne').2
      dsimp [a,v,b,m,D]; field_simp; ring
    rw [outer,h1,h2]
    exact average_fraction a v _ hsmall.ne' hlarge.ne' hden.ne'
  have middle : delay ⟨t,p,ht,hp⟩ 1 = a := by simp [delay,a,D]
  rw [middle]
  refine ⟨ha,hA,?_,?_⟩
  · rw [identity]
    change a*v/(v^2-(9/40*m)^2) ≤ 41/40*a/(1+81/1600*a^2)
    apply (div_le_div_iff₀ hden hc).2
    have h : 0 ≤ b/40*(2*(41/40)+1+(81/1600)*a^2+(41/1600)*b) := by positivity
    nlinarith only [mul_nonneg ha.le (show 0 ≤ (41/40)*(v^2-(9/40*m)^2)-v*(1+81/1600*a^2) by linarith)]
  · intro hz
    change t = 0 at hz
    have hb0 : b = 0 := by simp [b,hz]
    rw [hb0] at hpoly
    rw [identity]
    change a*v/(v^2-(9/40*m)^2) = 41/40*a/(1+81/1600*a^2)
    apply (div_eq_div_iff hden.ne' hc.ne').2
    nlinarith only [congrArg (a * ·) hpoly]

private def slope (A : ℝ) := (41/40)*(1-(81/1600)*A^2)/(1+(81/1600)*A^2)^2

private theorem tangent {a A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hA1 : A ≤ 1) :
    envelope a ≤ envelope A + slope A * (a-A) := by
  have h1 : 0 < 1+(81/1600)*a^2 := by positivity
  have h2 : 0 < 1+(81/1600)*A^2 := by positivity
  have h3 : 0 ≤ 1-(81/1600)*A^2 := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hA1)]
  have hid : envelope A+slope A*(a-A)-envelope a =
      (41/40)*(81/1600)*(a-A)^2*(2*A+a*(1-(81/1600)*A^2))/
        ((1+(81/1600)*A^2)^2*(1+(81/1600)*a^2)) := by
    unfold envelope slope; field_simp; ring
  have hnon : 0 ≤ 2*A+a*(1-(81/1600)*A^2) := by positivity
  have : 0 ≤ envelope A+slope A*(a-A)-envelope a := by rw [hid]; positivity
  linarith

private theorem total (L : List Pole) {A : ℝ} (hA : 0 ≤ A) (hA1 : A ≤ 1) :
    (reading L (4/5)+reading L (5/4))/2 ≤
      L.length * envelope A + slope A*(reading L 1-L.length*A) := by
  induction L with
  | nil => simp [reading]
  | cons P tail ih =>
    obtain ⟨h,_,hs,_⟩ := single P
    have ht := tangent h.le hA hA1
    simp [reading, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    unfold outer at hs
    linarith

private def axis (p : ℝ) (hp : 0 < p) : Pole := ⟨0,p,le_rfl,hp⟩

private theorem pair {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) :
    ∃ P Q : Pole, delay P 1 = a ∧ delay Q 1 = a ∧
      delay P (4/5)+delay Q (4/5)=2*envelope a ∧
      delay P (5/4)+delay Q (5/4)=2*envelope a := by
  let r := Real.sqrt (1-a^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 1-a^2 := Real.sq_sqrt (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h1)])
  let p := (1+r)/a
  have hp : 0 < p := by dsimp [p]; positivity
  let P := axis p hp
  let Q := axis (1/p) (by positivity)
  have cp : delay P 1 = a := by
    change 2*p*1/((1+0)^2+p^2)=a
    apply (div_eq_iff (by positivity)).2
    dsimp [p]; field_simp; nlinarith only [hr2]
  have inv (x : ℝ) (hx : 0 < x) : delay Q x = delay P (1/x) := by
    dsimp [P,Q,axis,delay]
    field_simp; ring
  have cq : delay Q 1=a := by simpa using (inv 1 zero_lt_one).trans (by simpa using cp)
  have sum := (single P).2.2.2 rfl
  rw [cp] at sum
  unfold outer at sum
  refine ⟨P,Q,cp,cq,?_,?_⟩
  · rw [inv (4/5) (by norm_num)]
    norm_num at *
    linarith
  · rw [inv (5/4) (by norm_num)]
    norm_num at *
    linarith

private def copies (n : ℕ) (P Q : Pole) : List Pole :=
  (List.replicate n P) ++ (List.replicate n Q)

private theorem copies_reading (n : ℕ) (P Q : Pole) (x : ℝ) :
    reading (copies n P Q) x = n*(delay P x+delay Q x) := by
  simp [copies,reading,List.sum_replicate, nsmul_eq_mul, mul_add]

private def ninth (z : ℝ) := 80*z/(81+z^2)

private theorem central_pole {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) :
    ∃ P : Pole, delay P 1=z ∧ delay P (4/5)=ninth z ∧ delay P (5/4)=ninth z := by
  have ht : 0 ≤ (1-z^2)/(1+z^2) := by
    apply div_nonneg _ (by positivity); nlinarith [mul_nonneg hz.le (sub_nonneg.mpr h1)]
  let P : Pole := ⟨_,2*z/(1+z^2),ht,by positivity⟩
  refine ⟨P,?_,?_,?_⟩ <;> dsimp [P,delay,ninth] <;> field_simp <;> ring

private def nineOuter (z : ℝ) := ninth z + 8*envelope ((6-z)/8)

private theorem nine :
    ∃ L : List Pole, L.length=9 ∧ reading L (4/5)=6 ∧ reading L 1=6 ∧ reading L (5/4)=6 := by
  have cont : ContinuousOn nineOuter (Set.Icc (1/2) (3/4)) := by
    unfold nineOuter ninth envelope; fun_prop (disch := first | positivity | intro x _; positivity)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (1/2:ℝ)≤3/4) cont
    (show (6:ℝ) ∈ Set.Icc (nineOuter (1/2)) (nineOuter (3/4)) by norm_num [nineOuter,ninth,envelope])
  obtain ⟨W,hw,hl,hr⟩ := central_pole (show 0<z by linarith [hz.1]) (by linarith [hz.2])
  obtain ⟨P,Q,hp,hq,hl',hr'⟩ := pair (show 0<(6-z)/8 by linarith [hz.2]) (by linarith [hz.1])
  refine ⟨W :: copies 4 P Q,by simp [copies],?_,?_,?_⟩
  all_goals change delay W _ + reading (copies 4 P Q) _ = 6
  all_goals rw [copies_reading]; norm_num
  · rw [hl,hl']; unfold nineOuter at he; linarith
  · rw [hw,hp,hq]; ring
  · rw [hr,hr']; unfold nineOuter at he; linarith

/-- Uniform absolute error allowed on all three sampled group delays. -/
def Fits (L : List Pole) (e : ℝ) : Prop :=
  |reading L (4/5)-6|≤e ∧ |reading L 1-6|≤e ∧ |reading L (5/4)-6|≤e

private def residual (e : ℝ) := 8*envelope ((6+e)/8) - (6-e)

private theorem optimal_error :
    ∃ e : ℝ, e ∈ Set.Icc (1044/100000) (1045/100000) ∧
      residual e=0 ∧ IsLeast {d : ℝ | ∃ L : List Pole, L.length ≤ 8 ∧ Fits L d} e := by
  have cont : ContinuousOn residual (Set.Icc (1044/100000) (1045/100000)) := by
    unfold residual envelope; fun_prop (disch := first | positivity | intro x _; positivity)
  obtain ⟨e,he,hr⟩ := intermediate_value_Icc
    (by norm_num : (1044/100000:ℝ)≤1045/100000) cont
    (show (0:ℝ) ∈ Set.Icc (residual (1044/100000)) (residual (1045/100000)) by
      norm_num [residual,envelope])
  let A := (6+e)/8
  have hA : 0 < A := by dsimp [A]; linarith [he.1]
  have hA1 : A ≤ 1 := by dsimp [A]; linarith [he.2]
  have hE : 8*envelope A=6-e := by unfold residual at hr; linarith
  have hc : 8*A=6+e := by dsimp [A]; ring
  have he0 : 0 ≤ e := by linarith [he.1]
  refine ⟨e,he,hr,?_,?_⟩
  · obtain ⟨P,Q,hp,hq,hl,hr'⟩ := pair hA hA1
    refine ⟨copies 4 P Q,by simp [copies],?_⟩
    unfold Fits
    simp only [copies_reading,hp,hq,hl,hr',Nat.cast_ofNat]
    have ho : 4*(2*envelope A)-6 = -e := by linarith
    have hm : 4*(A+A)-6=e := by linarith
    simp [ho,hm,abs_of_nonneg he0]
  · rintro d ⟨L,hlen,hl,hm,hu⟩
    have hN : (L.length:ℝ) ≤ 8 := by exact_mod_cast hlen
    have hT := total L hA.le hA1
    have hs : 0 ≤ slope A := by
      unfold slope
      have : 0 ≤ 1-(81/1600)*A^2 := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hA1)]
      positivity
    have hI : 0 ≤ envelope A - slope A*A := by
      have h := tangent (show (0:ℝ)≤0 by norm_num) hA.le hA1
      simpa [envelope] using h
    have hM := (abs_le.mp hm).2
    have hL := (abs_le.mp hl).1
    have hU := (abs_le.mp hu).1
    by_contra! hbad
    have hlim : L.length*envelope A+slope A*(reading L 1-L.length*A) ≤
        8*envelope A+slope A*(reading L 1-8*A) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hN) hI]
    have hsign : slope A*(reading L 1-8*A) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hs
      linarith
    linarith

/-- Upper bound for every finite pole family and simultaneous attainment on both
    outer frequencies at every permissible positive centre for any even degree. -/
theorem sharp :
    (∀ (L : List Pole) (a : ℝ), 0 ≤ a → a ≤ 1 → reading L 1=L.length*a →
      (reading L (4/5)+reading L (5/4))/2 ≤ L.length*envelope a) ∧
    (∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1 → ∃ L : List Pole,
      L.length=2*n ∧ reading L 1=(2*n)*a ∧
      reading L (4/5)=(2*n)*envelope a ∧ reading L (5/4)=(2*n)*envelope a) ∧
    IsLeast {n : ℕ | ∃ L : List Pole, L.length=n ∧ Fits L 0} 9 ∧
    (∃ e : ℝ, e ∈ Set.Icc (1044/100000) (1045/100000) ∧
      8*envelope ((6+e)/8)=6-e ∧
      IsLeast {d : ℝ | ∃ L : List Pole, L.length≤8 ∧ Fits L d} e) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro L a h0 h1 h
    simpa [h] using total L h0 h1
  · intro n a h0 h1
    obtain ⟨P,Q,hp,hq,hl,hr⟩ := pair h0 h1
    refine ⟨copies n P Q, by simp [copies]; omega, ?_, ?_, ?_⟩
    · rw [copies_reading,hp,hq]; ring
    · rw [copies_reading,hl]; ring
    · rw [copies_reading,hr]; ring
  · obtain ⟨e,he,_,hem⟩ := optimal_error
    constructor
    · obtain ⟨L,len,h1,h2,h3⟩ := nine
      exact ⟨L,len,by simp [Fits,h1,h2,h3]⟩
    · rintro n ⟨L,hlen,hfit⟩
      by_contra! hlt
      have h := hem.2 (show 0 ∈ {d : ℝ | ∃ L : List Pole, L.length≤8 ∧ Fits L d} from
        ⟨L,by omega,hfit⟩)
      linarith [he.1]
  · obtain ⟨e,he,hr,h⟩ := optimal_error
    exact ⟨e,he,sub_eq_zero.mp hr,h⟩

end D5.S3.Analytic.Hardy.ThreeFrequencyPoleEnvelope
