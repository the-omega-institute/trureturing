/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATDataPrecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATDataPrecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Perturbations of the individual signed unit data cells change the angular readout by at most q times q! times the maximum cell error. An explicit dyadic input precision preserves the matching-count algorithm. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAngularSignReadout

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATDataPrecision
set_option autoImplicit false

open KleinOctantSATMatrixReadout Finset
variable {q : ℕ}

/-- Relative to a common scale B, entrywise perturbations of at most B*ε cost
at most one ε per factor after dividing the product by B^n. -/
theorem product_bound {ι : Type*} (s : Finset ι) (f g : ι → ℚ) {B ε : ℚ}
    (hB : 0≤B) (hε : 0≤ε)
    (hf : ∀ i, |f i|≤B) (hg : ∀ i, |g i|≤B) (hd : ∀ i, |f i-g i|≤B*ε) :
    |(∏ i∈s, f i)-(∏ i∈s, g i)| ≤ s.card*B^s.card*ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s fresh ih =>
    rw [prod_insert fresh,prod_insert fresh,card_insert_of_notMem fresh]
    have pg : |∏ j∈s, g j|≤B^s.card := by
      rw [Finset.abs_prod]
      simpa using (Finset.prod_le_prod₀ (fun j _ => abs_nonneg (g j)) (fun j _ => hg j) :
        (∏ j∈s, |g j|)≤∏ _∈s, B)
    calc
      _ = |f i*((∏ j∈s, f j)-(∏ j∈s, g j)) + (f i-g i)*(∏ j∈s, g j)| := by congr 1; ring
      _ ≤ _ := abs_add_le ..
      _ ≤ B*(s.card*B^s.card*ε)+(B*ε)*B^s.card := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) hB)
          (mul_le_mul (hd i) pg (abs_nonneg _) (mul_nonneg hB hε))
      _ = _ := by rw [pow_succ,Nat.cast_add_one]; ring

theorem permanent_bound (A B : Board q) {ε : ℚ} (hε : 0≤ε)
    (ha : ∀ i j, |A i j|≤1) (hb : ∀ i j, |B i j|≤1) (dist : ∀ i j, |A i j-B i j|≤ε) :
    |value A-value B|≤q.factorial*q*ε := by
  rw [permanent,permanent,Matrix.permanent,Matrix.permanent,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin q), (q:ℚ)*ε := by
      apply sum_le_sum
      intro p _
      simpa using product_bound univ (fun j => A (p j) j) (fun j => B (p j) j)
        (B:=1) zero_le_one hε (fun j => ha (p j) j) (fun j => hb (p j) j)
        (fun j => by simpa using dist (p j) j)
    _ = _ := by simp [Fintype.card_perm,mul_assoc]

/-- A uniform number of fractional bits that works even when forbidden cells
leak a small signed weight inside the unit cube. -/
def bits (q : ℕ) := (q.factorial*q).size+2
def tolerance (q : ℕ) : ℚ := 1/(2:ℚ)^bits q

theorem bits_bound (q : ℕ) : bits q≤2*q*q+3 := by
  apply Nat.add_le_add_right (Nat.size_le.mpr ?_) 2
  have fac := KleinOctantSATOneEdgeCancellation.binary_bound (le_refl q.factorial)
  have small := Nat.lt_two_pow_self (n:=q)
  have a := Nat.mul_lt_mul_of_lt_of_le fac small.le (by positivity : 0<2^q)
  have b : q*q+1+q≤2*q*q+1 := by nlinarith [Nat.le_mul_self q]
  rw [←pow_add] at a
  exact a.trans_le (Nat.pow_le_pow_right (by decide) b)

theorem quarter (q : ℕ) : (q.factorial:ℚ)*q*tolerance q≤1/4 := by
  have lim : (q.factorial:ℚ)*q<2^(q.factorial*q).size := by exact_mod_cast Nat.lt_size_self (q.factorial*q)
  unfold tolerance bits
  rw [pow_add]
  have d : 0<(2:ℚ)^(q.factorial*q).size := by positivity
  rw [mul_one_div,div_le_iff₀ (by positivity)]
  linarith

noncomputable def perturbed (B : KleinOctantSATRootOracle.Query q → ℚ → Board q) (x : KleinOctantSATRootOracle.Query q) (s : ℚ) :=
  GridPortPartition.partition (fun c : GridIncidence.Cell q => B x s c.1 c.2)

theorem count_stable (B : KleinOctantSATRootOracle.Query q → ℚ → Board q)
    (unit : ∀ (p : KleinOctantSATSignCounting.Probe q) i j, |B p.input (KleinOctantSATDyadicSign.dyadic p) i j|≤1)
    (dist : ∀ (p : KleinOctantSATSignCounting.Probe q) i j,
      |B p.input (KleinOctantSATDyadicSign.dyadic p) i j-
        KleinOctantSATUnitColumn.column p.input (KleinOctantSATDyadicSign.dyadic p) i j|≤tolerance q)
    (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (KleinOctantSATSignCounting.count (KleinOctantSATDyadicSign.measured (perturbed B)) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  apply KleinOctantSATDyadicSign.measured_count
  intro p
  rw [perturbed,GridEdgePermanent.partition_eq_permanent,←permanent]
  exact (permanent_bound _ _ (by unfold tolerance; positivity) (unit p)
    (fun i j => abs_le.mpr (KleinOctantSATUnitColumn.unit_weights _ (KleinOctantSATDyadicSign.unit p).1
      (KleinOctantSATDyadicSign.unit p).2 i j)) (dist p)).trans (quarter q)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATDataPrecision
