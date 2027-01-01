/- GID: D5/S3/Arith/Primes/WSS/ComplementaryFieldRank
   generality: G
   mirror-B: D5/B/S3/Arith/Primes/WSS/ComplementaryFieldRank
   mirror-E: none(waiver:algebraically-proved)
   anchors: [D5/S3/Arith/Primes/WSS/ComplementaryDeterminant]
   utility: none
   digest: Exact finite field reduction of the complementary rational harmonic matrix and rectangular factorization under literal interval identities. -/
import D5.S3.Arith.Primes.WSS.ComplementaryDeterminant
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
open D5.S3.Arith.Primes.WSS.ComplementaryDeterminant

variable (p : ℕ) [Fact p.Prime]

def good (q : ℚ) : Prop := (q.den : ZMod p) ≠ 0

theorem good_of_dvd {a b : ℕ} (h : a ∣ b) (hb : (b : ZMod p) ≠ 0) :
    (a : ZMod p) ≠ 0 := by
  rcases h with ⟨c,rfl⟩
  intro ha
  exact hb (by simp [Nat.cast_mul,ha])

theorem good_nat (a : ℕ) : good p (a:ℚ) := by simp [good]
theorem good_int (a : ℤ) : good p (a:ℚ) := by simp [good]
theorem good_add {a b : ℚ} (ha : good p a) (hb : good p b) :
    good p (a+b) := by
  apply good_of_dvd p (Rat.add_den_dvd a b)
  simpa [Nat.cast_mul] using mul_ne_zero ha hb

theorem good_sub {a b : ℚ} (ha : good p a) (hb : good p b) :
    good p (a-b) := by
  apply good_of_dvd p (Rat.sub_den_dvd a b)
  simpa [Nat.cast_mul] using mul_ne_zero ha hb

theorem good_mul {a b : ℚ} (ha : good p a) (hb : good p b) :
    good p (a*b) := by
  apply good_of_dvd p (Rat.mul_den_dvd a b)
  simpa [Nat.cast_mul] using mul_ne_zero ha hb

theorem good_pow {a : ℚ} (ha : good p a) (n : ℕ) :
    good p (a^n) := by
  simpa [good, Rat.den_pow] using pow_ne_zero n ha

theorem good_inv_int (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    good p ((a:ℚ)⁻¹) := by
  have ha' : a≠0 := by
    intro hh
    exact ha (by simp [hh])
  rw [good, Rat.inv_intCast_den, ite_eq_right ha']
  exact fun hh => ha (by
    rcases Int.natAbs_eq a with h|h
    · exact (congrArg (fun z : ℤ => (z : ZMod p)) h).trans (by simpa only [Int.cast_natCast] using hh)
    · exact (congrArg (fun z : ℤ => (z : ZMod p)) h).trans (by simp only [Int.cast_neg,Int.cast_natCast,hh,neg_zero]))

theorem good_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i∈s, good p (f i)) : good p (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [good]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact good_add p (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i∈s, good p (f i)) :
    ((∑ i∈s, f i : ℚ) : ZMod p) = ∑ i∈s, ((f i : ℚ) : ZMod p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsa : ∀ i∈s, good p (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Rat.cast_add_of_ne_zero (h a (Finset.mem_insert_self _ _)) (good_sum p s f hsa), ih hsa]

def mag (d c j : ℤ) : ℤ := |d*j-c|

def fieldS (u : ℕ) (d c opp : ℤ) (ell : ℕ) : ZMod p :=
  ∑ j∈J u opp, ((d:ZMod p) * (mag d c j : ZMod p)⁻¹)^ell

theorem sum_term_eq (d c j : ℤ) (hd : 0<d) (ell : ℕ) :
    (|((j:ℤ):ℚ)-(c:ℚ)/(d:ℚ)|^ell)⁻¹ =
      ((d:ℚ)*((mag d c j : ℤ):ℚ)⁻¹)^ell := by
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  have he : ((j:ℚ)-(c:ℚ)/(d:ℚ))=((d:ℚ)*(j:ℚ)-c)/d := by field_simp [ne_of_gt hdQ]
  rw [he,abs_div,abs_of_pos hdQ, ← inv_pow, inv_div,div_eq_mul_inv]
  simp [mag, Int.cast_abs]

theorem good_S (u : ℕ) (d c opp : ℤ) (ell : ℕ)
    (hd : 0<d) (h : ∀ j∈J u opp, (mag d c j : ZMod p)≠0) :
    good p (S u ((c:ℚ)/d) opp ell) := by
  unfold S
  apply good_sum p
  intro j hj
  rw [sum_term_eq d c j hd]
  exact good_pow p (good_mul p (good_int p d) (good_inv_int p _ (h j hj))) ell

theorem cast_S (u : ℕ) (d c opp : ℤ) (ell : ℕ)
    (hd : 0<d) (h : ∀ j∈J u opp, (mag d c j : ZMod p)≠0) :
    ((S u ((c:ℚ)/d) opp ell : ℚ) : ZMod p) = fieldS p u d c opp ell := by
  unfold S fieldS
  rw [cast_sum p]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [sum_term_eq d c j hd, Rat.cast_pow,
      Rat.cast_mul_of_ne_zero (good_int p d) (good_inv_int p _ (h j hj))]
    simp
  · intro j hj
    rw [sum_term_eq d c j hd]
    exact good_pow p (good_mul p (good_int p d) (good_inv_int p _ (h j hj))) ell

def fieldD (u ell : ℕ) : ZMod p :=
    fieldS p u 3 1 0 ell - fieldS p u 5 2 1 ell

def admissibleUnits (u : ℕ) : Prop :=
    (∀ j∈J u 0, (mag 3 1 j : ZMod p)≠0) ∧
    (∀ j∈J u 1, (mag 5 2 j : ZMod p)≠0)

theorem good_D (u ell : ℕ) (hu : admissibleUnits p u) : good p (D u ell) := by
  unfold D
  exact good_sub p (by simpa using good_S p u 3 1 0 ell (by decide) hu.1)
    (by simpa using good_S p u 5 2 1 ell (by decide) hu.2)

theorem cast_D (u ell : ℕ) (hu : admissibleUnits p u) :
    ((D u ell : ℚ) : ZMod p) = fieldD p u ell := by
  unfold D fieldD
  have h1 := good_S p u 3 1 0 ell (by decide) hu.1
  have h2 := good_S p u 5 2 1 ell (by decide) hu.2
  rw [Rat.cast_sub_of_ne_zero (by simpa [good] using h1) (by simpa [good] using h2)]
  simpa using congrArg₂ (·-·) (cast_S p u 3 1 0 ell (by decide) hu.1)
    (cast_S p u 5 2 1 ell (by decide) hu.2)

def fieldCompanion (I : Finset ℕ) : Matrix I I (ZMod p) := fun a b =>
  if a=b then fieldD p a 2 else
    2*(a.val:ZMod p)*(fieldD p a 1-fieldD p b 1)/((b.val:ZMod p)^2-(a.val:ZMod p)^2)

def gap (a b : ℕ) : ℤ := (b:ℤ)^2-(a:ℤ)^2

theorem cast_companion (I : Finset ℕ) (a b : I)
    (ha : admissibleUnits p a) (hb : admissibleUnits p b)
    (hgap : a≠b → (gap a b : ZMod p)≠0) :
    ((companionMatrix I a b : ℚ) : ZMod p) = fieldCompanion p I a b := by
  unfold companionMatrix fieldCompanion
  by_cases hab : a=b
  · simpa [hab] using cast_D p a 2 ha
  · rw [ite_eq_right hab,ite_eq_right hab]
    have h := hgap hab
    have hr : (((b.val:ℚ)^2-(a.val:ℚ)^2)) = ((gap a b : ℤ):ℚ) := by simp [gap]
    rw [hr,div_eq_mul_inv]
    have hnum : good p (2*(a.val:ℚ)*(D a 1-D b 1)) :=
      good_mul p (good_mul p (good_nat p 2) (good_nat p _)) (good_sub p (good_D p a 1 ha) (good_D p b 1 hb))
    rw [Rat.cast_mul_of_ne_zero hnum (good_inv_int p _ h),
      Rat.cast_mul_of_ne_zero (p:=2*(a.val:ℚ)) (q:=D a 1-D b 1) (good_mul p (good_nat p 2) (good_nat p _))
        (good_sub p (good_D p a 1 ha) (good_D p b 1 hb)),
      Rat.cast_mul_of_ne_zero (p:=2) (q:=(a.val:ℚ)) (good_nat p 2) (good_nat p _),
      Rat.cast_sub_of_ne_zero (good_D p a 1 ha) (good_D p b 1 hb),
      cast_D p a 1 ha,cast_D p b 1 hb]
    rw [Rat.cast_inv_int]
    simp [gap,div_eq_mul_inv]

def E (u : ℕ) (m : ℤ) : ZMod p :=
  ((m:ZMod p)+(u:ZMod p))⁻¹ - ((m:ZMod p)-(u:ZMod p))⁻¹

def O (u ell : ℕ) (m : ℤ) : ZMod p :=
  (((m:ZMod p)+(u:ZMod p))^ell)⁻¹ -
  (-1:ZMod p)^ell * (((m:ZMod p)-(u:ZMod p))^ell)⁻¹

theorem EO_diag (a : ℕ) (m : ℤ) :
    E p a m * O p a 1 m = O p a 2 m := by
  simp only [E,O,pow_one,neg_one_mul,sub_neg_eq_add,neg_one_sq,one_mul,← inv_pow]
  ring

theorem EO_offdiag (a b : ℕ) (m : ℤ)
    (ha₁ : (m:ZMod p)+(a:ZMod p)≠0)
    (ha₂ : (m:ZMod p)-(a:ZMod p)≠0)
    (hb₁ : (m:ZMod p)+(b:ZMod p)≠0)
    (hb₂ : (m:ZMod p)-(b:ZMod p)≠0)
    (hg : (b:ZMod p)^2-(a:ZMod p)^2≠0) :
    E p a m * O p b 1 m =
      2*(a:ZMod p)*(O p a 1 m-O p b 1 m)/((b:ZMod p)^2-(a:ZMod p)^2) := by
  simp only [E,O,pow_one,neg_one_mul,sub_neg_eq_add]
  field_simp [ha₁,ha₂,hb₁,hb₂,hg]
  ring

def Tsplit (p : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (p:ℤ)).filter fun m => m%2=0 ∧ (p:ℤ)<3*m ∧ 5*m<3*(p:ℤ)
def Tinert (p : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (p:ℤ)).filter fun m => m%2=0 ∧ (p:ℤ)<5*m ∧ 3*m<(p:ℤ)

def harmonic (T : Finset ℤ) : ZMod p :=
  ∑ m∈T, (m:ZMod p)⁻¹

def Lfactor (I : Finset ℕ) (T : Finset ℤ) (sgn : ZMod p) :
    Matrix I T (ZMod p) := fun a m => sgn * E p a m

def Rfactor (I : Finset ℕ) (T : Finset ℤ) : Matrix T I (ZMod p) :=
  fun m b => O p b 1 m

/-- The exact field-rank step, with the boundary-sum identities and the common
harmonic correction made explicit. No factorization is assumed. -/
theorem actual_field_factorization (I : Finset ℕ) (T : Finset ℤ)
    (sgn hcorr : ZMod p) (hs : sgn^2=1)
    (hunit : ∀ a∈I, ∀ m∈T, (m:ZMod p)+(a:ZMod p)≠0 ∧
      (m:ZMod p)-(a:ZMod p)≠0)
    (hgap : ∀ a b : I, a≠b → (b.val:ZMod p)^2-(a.val:ZMod p)^2≠0)
    (h1 : ∀ a∈I, ∑ m∈T,O p a 1 m = sgn*fieldD p a 1+hcorr)
    (h2 : ∀ a∈I, ∑ m∈T,O p a 2 m = sgn*fieldD p a 2) :
    fieldCompanion p I = Lfactor p I T sgn * Rfactor p I T := by
  ext a b
  simp only [fieldCompanion,Matrix.mul_apply,Lfactor,Rfactor,mul_assoc]
  rw [← Finset.mul_sum, show (Finset.univ : Finset T) = T.attach by ext i; simp, Finset.sum_attach T (fun m : ℤ => E p a.val m * O p b.val 1 m)]
  change _ = sgn * ∑ m∈T,E p a.val m * O p b.val 1 m
  by_cases hab : a=b
  · subst b
    simp only [ite_true]
    rw [Finset.sum_congr rfl (fun m _ => EO_diag p a m), h2 a a.property]
    rw [← mul_assoc, ← pow_two, hs, one_mul]
  · rw [ite_eq_right hab]
    rw [Finset.sum_congr rfl (fun m hm =>
      EO_offdiag p a b m (hunit a a.property m hm).1
        (hunit a a.property m hm).2 (hunit b b.property m hm).1
        (hunit b b.property m hm).2 (hgap a b hab))]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, h1 a a.property, h1 b b.property]
    rw [show sgn*fieldD p a 1+hcorr-(sgn*fieldD p b 1+hcorr) =
      sgn*(fieldD p a 1-fieldD p b 1) by ring]
    calc
      _ = sgn^2*(2*(a.val:ZMod p)*(fieldD p a 1-fieldD p b 1)*
        ((b.val:ZMod p)^2-(a.val:ZMod p)^2)⁻¹) := by rw [hs,one_mul]; ring
      _ = _ := by ring

theorem actual_field_factor_rank (I : Finset ℕ) (T : Finset ℤ)
    (sgn hcorr : ZMod p) (hs : sgn^2=1)
    (hunit : ∀ a∈I, ∀ m∈T, (m:ZMod p)+(a:ZMod p)≠0 ∧
      (m:ZMod p)-(a:ZMod p)≠0)
    (hgap : ∀ a b : I, a≠b → (b.val:ZMod p)^2-(a.val:ZMod p)^2≠0)
    (h1 : ∀ a∈I, ∑ m∈T,O p a 1 m = sgn*fieldD p a 1+hcorr)
    (h2 : ∀ a∈I, ∑ m∈T,O p a 2 m = sgn*fieldD p a 2) :
    (fieldCompanion p I).rank ≤ T.card := by
  rw [actual_field_factorization p I T sgn hcorr hs hunit hgap h1 h2]
  simpa using (Matrix.rank_mul_le_left (Lfactor p I T sgn) (Rfactor p I T)).trans
    (Matrix.rank_le_card_width (Lfactor p I T sgn))

/-- Actual rational matrix reduction, not a rank assertion on a surrogate. -/
theorem actual_reduced_rank (I : Finset ℕ) (T : Finset ℤ)
    (sgn hcorr : ZMod p) (hs : sgn^2=1)
    (hadm : ∀ a∈I, admissibleUnits p a)
    (hunit : ∀ a∈I, ∀ m∈T, (m:ZMod p)+(a:ZMod p)≠0 ∧
      (m:ZMod p)-(a:ZMod p)≠0)
    (hgap : ∀ a b : I, a≠b → (b.val:ZMod p)^2-(a.val:ZMod p)^2≠0)
    (h1 : ∀ a∈I, ∑ m∈T,O p a 1 m = sgn*fieldD p a 1+hcorr)
    (h2 : ∀ a∈I, ∑ m∈T,O p a 2 m = sgn*fieldD p a 2) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank ≤ T.card := by
  have he : (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))) =
      fieldCompanion p I := by
    ext a b
    apply cast_companion p I a b (hadm a a.property) (hadm b b.property)
    intro h
    simpa [gap] using hgap a b h
  rw [he]
  exact actual_field_factor_rank p I T sgn hcorr hs hunit hgap h1 h2

def splitOK (p u : ℕ) : Prop := 0<u ∧
  (if u%2=0 then 3*u<p else 5*u<2*p)
def inertOK (p u : ℕ) : Prop := 0<u ∧
  (if u%2=0 then 5*u<p else 3*u<2*p)

theorem mag_pos_bound (d c : ℤ) (u : ℕ) (j : ℤ) (opp : ℤ)
    (hd : 0<d) (hc : 0<c ∧ c<d) (hj : j∈J u opp) :
    0 < mag d c j ∧ mag d c j < d*(u:ℤ) := by
  have hb : -(u:ℤ)+1 ≤ j ∧ j≤(u:ℤ) := by simpa [J] using (Finset.mem_filter.mp hj).1
  unfold mag
  have hn : d*j-c≠0 := by
    intro h
    by_cases hp : j≤0
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le hp]
    · have h1 : 1≤j := by omega
      nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
  constructor
  · exact abs_pos.mpr hn
  · apply abs_lt.mpr
    have H1 := mul_le_mul_of_nonneg_left hb.1 hd.le
    have H2 := mul_le_mul_of_nonneg_left hb.2 hd.le
    constructor <;> nlinarith

theorem mag_mod (d c j : ℤ) :
    (mag d c j)%2 = (d*j-c)%2 := by
  unfold mag
  rcases le_total 0 (d*j-c) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    omega

theorem mag_residue (d c j : ℤ) (_hd : 0<d) :
    (mag d c j)%d = c%d ∨ (mag d c j)%d = (-c)%d := by
  unfold mag
  rcases le_total 0 (d*j-c) with h|h
  · right
    rw [abs_of_nonneg h, Int.sub_emod, Int.mul_emod]
    simp
    simpa only [Int.zero_sub, Int.zero_emod] using (Int.sub_emod 0 c d).symm
  · left
    rw [abs_of_nonpos h, neg_sub, Int.sub_emod, Int.mul_emod]
    simp

theorem mag_divisor_quotient (d c : ℤ) (u : ℕ) (j opp : ℤ)
    (hd : 0<d) (hc : 0<c ∧ c<d) (hj : j∈J u opp)
    (hzero : (mag d c j : ZMod p)=0) :
    ∃ q:ℤ, 0<q ∧ mag d c j=(p:ℤ)*q ∧ (p:ℤ)*q<d*(u:ℤ) := by
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hmag := mag_pos_bound d c u j opp hd hc hj
  have hp : (0:ℤ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨q,?_,hq,?_⟩
  · by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hp.le h
    rw [← hq] at hn
    omega
  · rw [← hq]; exact hmag.2

theorem prime_odd (hp : 7≤p) : ((p:ℤ)%2)=1 := by
  have hn : p≠2 := by omega
  have ho := (Fact.out : p.Prime).odd_of_ne_two hn
  obtain ⟨k,hk⟩ := ho
  omega

theorem beta_units (u : ℕ) (hp : 7≤p)
    (hb : (if u%2=0 then 3*u<p else 3*u<2*p)) :
    ∀ j∈J u 0, (mag 3 1 j : ZMod p)≠0 := by
  intro j hj hz
  obtain ⟨q,hq,hqeq,hqbd⟩ := mag_divisor_quotient p 3 1 u j 0 (by decide) (by decide) hj hz
  have hpar : j%2=(u:ℤ)%2 := by simpa [J] using (Finset.mem_filter.mp hj).2
  have hqm := mag_mod 3 1 j
  rw [hqeq, Int.mul_emod,prime_odd p hp, one_mul,Int.emod_emod] at hqm
  have hp0 : (0:ℤ)<p := by omega
  by_cases hu : u%2=0
  · rw [ite_eq_left hu] at hb
    have hh := mul_le_mul_of_nonneg_left (show 1≤q by omega) hp0.le
    nlinarith
  · rw [ite_eq_right hu] at hb
    have he : q%2=0 := by omega
    have hh := mul_le_mul_of_nonneg_left (show 2≤q by omega) hp0.le
    nlinarith

theorem alpha_split_units (u : ℕ) (hp : 7≤p)
    (hres : p%5=1 ∨ p%5=4)
    (hb : (if u%2=0 then 3*u<p else 5*u<2*p)) :
    ∀ j∈J u 1, (mag 5 2 j : ZMod p)≠0 := by
  intro j hj hz
  obtain ⟨q,hq,hqeq,hqbd⟩ := mag_divisor_quotient p 5 2 u j 1 (by decide) (by decide) hj hz
  have hpar : j%2=((u:ℤ)+1)%2 := (Finset.mem_filter.mp hj).2
  have hqm := mag_mod 5 2 j
  rw [hqeq, Int.mul_emod,prime_odd p hp, one_mul,Int.emod_emod] at hqm
  have hp0 : (0:ℤ)<p := by omega
  by_cases hu : u%2=0
  · rw [ite_eq_left hu] at hb
    have he : q%2=1 := by omega
    have hneq : q≠1 := by
      intro h
      have hr := mag_residue 5 2 j (by decide)
      rw [hqeq,h,mul_one] at hr
      omega
    have hh := mul_le_mul_of_nonneg_left (show 3≤q by omega) hp0.le
    nlinarith
  · rw [ite_eq_right hu] at hb
    have he : q%2=0 := by omega
    have hh := mul_le_mul_of_nonneg_left (show 2≤q by omega) hp0.le
    nlinarith

theorem alpha_inert_units (u : ℕ) (hp : 7≤p)
    (hres : p%5=2 ∨ p%5=3)
    (hb : (if u%2=0 then 5*u<p else 3*u<2*p)) :
    ∀ j∈J u 1, (mag 5 2 j : ZMod p)≠0 := by
  intro j hj hz
  obtain ⟨q,hq,hqeq,hqbd⟩ := mag_divisor_quotient p 5 2 u j 1 (by decide) (by decide) hj hz
  have hpar : j%2=((u:ℤ)+1)%2 := (Finset.mem_filter.mp hj).2
  have hqm := mag_mod 5 2 j
  rw [hqeq, Int.mul_emod,prime_odd p hp, one_mul,Int.emod_emod] at hqm
  have hp0 : (0:ℤ)<p := by omega
  by_cases hu : u%2=0
  · rw [ite_eq_left hu] at hb
    have hh := mul_le_mul_of_nonneg_left (show 1≤q by omega) hp0.le
    nlinarith
  · rw [ite_eq_right hu] at hb
    have he : q%2=0 := by omega
    have hneq : q≠2 := by
      intro h
      have hr := mag_residue 5 2 j (by decide)
      rw [hqeq,h] at hr
      omega
    have hh := mul_le_mul_of_nonneg_left (show 4≤q by omega) hp0.le
    nlinarith

theorem split_units (u : ℕ) (hp : 7≤p)
    (hres : p%5=1 ∨ p%5=4) (hu : splitOK p u) :
    admissibleUnits p u := by
  refine ⟨beta_units p u hp ?_, alpha_split_units p u hp hres hu.2⟩
  have hh := hu.2
  by_cases he : u%2=0 <;> simp [he] at hh ⊢ <;> omega

theorem inert_units (u : ℕ) (hp : 7≤p)
    (hres : p%5=2 ∨ p%5=3) (hu : inertOK p u) :
    admissibleUnits p u := by
  refine ⟨beta_units p u hp ?_, alpha_inert_units p u hp hres hu.2⟩
  have hh := hu.2
  by_cases he : u%2=0 <;> simp [he] at hh ⊢ <;> omega

theorem int_unit_small (x : ℤ) (hp : 0<p) (hlo : -(p:ℤ)<x) (hhi : x<(p:ℤ)) (hx : x≠0) :
    (x:ZMod p)≠0 := by
  intro h
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have hp2 : (0:ℤ)≤p := by omega
  by_cases hq1 : q≥1
  · have hh := mul_le_mul_of_nonneg_left hq1 hp2
    rw [← hq] at hh
    omega
  · by_cases hq2 : q≤-1
    · have hh := mul_le_mul_of_nonneg_left hq2 hp2
      rw [← hq] at hh
      omega
    · have hq0 : q=0 := by omega
      exact hx (by simp [hq,hq0])

theorem int_unit_even (x : ℤ) (hp : 7≤p) (hlo : 0<x) (hhi : x<2*(p:ℤ)) (hx : x%2=0) :
    (x:ZMod p)≠0 := by
  intro h
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have hp2 : (0:ℤ)≤p := by omega
  have hq1 : 1≤q := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hp2 (show q≤0 by omega)
    rw [← hq] at hh
    omega
  have hq2 : q<2 := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn hp2
    rw [← hq] at hh
    omega
  have hq0 : q=1 := by omega
  rw [hq,hq0,mul_one,prime_odd p hp] at hx
  omega

theorem split_interval_units (u : ℕ) (m : ℤ) (hp : 7≤p)
    (hu : splitOK p u) (hm : m∈Tsplit p) :
    (m:ZMod p)+(u:ZMod p)≠0 ∧ (m:ZMod p)-(u:ZMod p)≠0 := by
  have hb := (Finset.mem_filter.mp hm).2
  have ha := hu.1
  have hh := hu.2
  constructor
  · have H : ((m+(u:ℤ):ℤ):ZMod p)≠0 := by
      apply int_unit_small p _ (by omega) <;>
        by_cases he : u%2=0 <;> simp [he] at hh <;> omega
    simpa using H
  · have H : ((m-(u:ℤ):ℤ):ZMod p)≠0 := by
      apply int_unit_small p _ (by omega) <;>
        by_cases he : u%2=0 <;> simp [he] at hh <;> omega
    simpa using H

theorem inert_interval_units (u : ℕ) (m : ℤ) (hp : 7≤p)
    (hu : inertOK p u) (hm : m∈Tinert p) :
    (m:ZMod p)+(u:ZMod p)≠0 ∧ (m:ZMod p)-(u:ZMod p)≠0 := by
  have hb := (Finset.mem_filter.mp hm).2
  have ha := hu.1
  have hh := hu.2
  constructor
  · have H : ((m+(u:ℤ):ℤ):ZMod p)≠0 := by
      apply int_unit_small p _ (by omega) <;>
        by_cases he : u%2=0 <;> simp [he] at hh <;> omega
    simpa using H
  · have H : ((m-(u:ℤ):ℤ):ZMod p)≠0 := by
      apply int_unit_small p _ (by omega) <;>
        by_cases he : u%2=0 <;> simp [he] at hh <;> omega
    simpa using H

theorem split_gap_unit (a b : ℕ) (hp : 7≤p) (ha : splitOK p a)
    (hb : splitOK p b) (hab : a≠b) : (b:ZMod p)^2-(a:ZMod p)^2≠0 := by
  have h1 := ha.2
  have h2 := hb.2
  have hdiff : (((b:ℤ)-(a:ℤ):ℤ):ZMod p)≠0 := by
    apply int_unit_small p _ (by omega) <;>
      by_cases hA : a%2=0 <;> by_cases hB : b%2=0 <;> simp [hA,hB] at h1 h2 <;> omega
  have hsum : (((b:ℤ)+(a:ℤ):ℤ):ZMod p)≠0 := by
    by_cases hA : a%2=0 <;> by_cases hB : b%2=0 <;> simp [hA,hB] at h1 h2
    · apply int_unit_small p _ (by omega) <;> omega
    · apply int_unit_small p _ (by omega) <;> omega
    · apply int_unit_small p _ (by omega) <;> omega
    · apply int_unit_even p _ hp <;> omega
  have he : (b:ZMod p)^2-(a:ZMod p)^2 =
    (((b:ℤ)-(a:ℤ):ℤ):ZMod p) * (((b:ℤ)+(a:ℤ):ℤ):ZMod p) := by push_cast; ring
  rw [he]
  exact mul_ne_zero hdiff hsum

theorem inert_gap_unit (a b : ℕ) (hp : 7≤p) (ha : inertOK p a)
    (hb : inertOK p b) (hab : a≠b) : (b:ZMod p)^2-(a:ZMod p)^2≠0 := by
  have h1 := ha.2
  have h2 := hb.2
  have hdiff : (((b:ℤ)-(a:ℤ):ℤ):ZMod p)≠0 := by
    apply int_unit_small p _ (by omega) <;>
      by_cases hA : a%2=0 <;> by_cases hB : b%2=0 <;> simp [hA,hB] at h1 h2 <;> omega
  have hsum : (((b:ℤ)+(a:ℤ):ℤ):ZMod p)≠0 := by
    by_cases hA : a%2=0 <;> by_cases hB : b%2=0 <;> simp [hA,hB] at h1 h2
    · apply int_unit_small p _ (by omega) <;> omega
    · apply int_unit_small p _ (by omega) <;> omega
    · apply int_unit_small p _ (by omega) <;> omega
    · apply int_unit_even p _ hp <;> omega
  have he : (b:ZMod p)^2-(a:ZMod p)^2 =
    (((b:ℤ)-(a:ℤ):ℤ):ZMod p) * (((b:ℤ)+(a:ℤ):ℤ):ZMod p) := by push_cast; ring
  rw [he]
  exact mul_ne_zero hdiff hsum

theorem split_rank (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=1 ∨ p%5=4) (hI : ∀ u∈I, splitOK p u) (hcorr : ZMod p)
    (h1 : ∀ u∈I, ∑ m∈Tsplit p,O p u 1 m = -fieldD p u 1+hcorr)
    (h2 : ∀ u∈I, ∑ m∈Tsplit p,O p u 2 m = -fieldD p u 2) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank ≤ (Tsplit p).card := by
  apply actual_reduced_rank p I (Tsplit p) (-1) hcorr (by norm_num)
    (fun u hu => split_units p u hp hres (hI u hu))
    (fun u hu m hm => split_interval_units p u m hp (hI u hu) hm)
    (fun a b h => split_gap_unit p a b hp (hI a a.property) (hI b b.property) (fun e => h (Subtype.ext e)))
  · simpa using h1
  · simpa using h2

theorem inert_rank (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=2 ∨ p%5=3) (hI : ∀ u∈I, inertOK p u) (hcorr : ZMod p)
    (h1 : ∀ u∈I, ∑ m∈Tinert p,O p u 1 m = fieldD p u 1+hcorr)
    (h2 : ∀ u∈I, ∑ m∈Tinert p,O p u 2 m = fieldD p u 2) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank ≤ (Tinert p).card := by
  apply actual_reduced_rank p I (Tinert p) 1 hcorr (by norm_num)
    (fun u hu => inert_units p u hp hres (hI u hu))
    (fun u hu m hm => inert_interval_units p u m hp (hI u hu) hm)
    (fun a b h => inert_gap_unit p a b hp (hI a a.property) (hI b b.property) (fun e => h (Subtype.ext e)))
  · simpa using h1
  · simpa using h2

end D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
