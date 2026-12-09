/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRawPortPrecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRawPortPrecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent perturbations of all table entries or all exported angular edge scalars preserve the total port partition within a quarter at a sufficient quadratic-in-order fractional precision. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCouplingPrecision

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRawPortPrecision
set_option autoImplicit false

open TwoSquareTransfer GridIncidence GridPortPartition GridEdgeProjection
open KleinOctantSATCouplingPrecision Finset
open scoped Classical
variable {q : ℕ}

def vertices (q : ℕ) := 89*(9450*(10*q^2+6*q))+2*q^2
def edges (q : ℕ) := 850500*(10*q^2+6*q)+q^2
noncomputable def digits (q : ℕ) := 6*vertices q+(scalarBits+1)*edges q+2
noncomputable def radius (q : ℕ) : ℚ := 1/(2:ℚ)^digits q

abbrev Table (q : ℕ) := EdgeId q → Address → Address → ℚ

noncomputable def evaluate (T : Table q) : ℚ :=
  ∑ h : Active q → Address, ∏ e : EdgeId q,
    T e (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)

def ideal (X : Cell q → ℚ) : Table q := fun e => coupling (parameter X e)

theorem exact (X : Cell q → ℚ) : evaluate (ideal X)=partition X := (partition_records X).symm

private theorem budget (q : ℕ) :
    64^Fintype.card (Active q)*Fintype.card (EdgeId q)*(2^scalarBits)^Fintype.card (EdgeId q)≤
      2^(6*vertices q+(scalarBits+1)*edges q) := by
  let v := Fintype.card (Active q)
  let e := Fintype.card (EdgeId q)
  have hv : v≤vertices q := vertex_bound q
  have he : e≤edges q := edge_bound q
  change 64^v*e*(2^scalarBits)^e≤_
  calc
    _ ≤ ((2^6)^v*2^e)*(2^scalarBits)^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=e)).le)
    _ = 2^(6*v+(scalarBits+1)*e) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.add_le_add (Nat.mul_le_mul_left _ hv)
      (Nat.mul_le_mul_left _ he))

theorem quarter (X : Cell q → ℚ) (unit : ∀ c, |X c|≤1) (T : Table q)
    (err : ∀ e i j, |T e i j-ideal X e i j|≤radius q) : |evaluate T-partition X|≤1/4 := by
  let B : ℚ := 2^scalarBits
  let ε := radius q
  have b : 1≤B := one_le_pow₀ (by norm_num)
  have small : ε≤1 := by exact (div_le_one (by positivity : 0<(2:ℚ)^digits q)).mpr (one_le_pow₀ (by norm_num))
  have nn : 0≤ε := by dsimp [ε,radius]; positivity
  have factor (e i j) : |ideal X e i j|+1≤B := factor_bound X unit e i j
  have near (e i j) : |T e i j|≤B := by
    have tri := abs_sub_le (T e i j) (ideal X e i j) 0
    simp only [sub_zero] at tri
    have h : |T e i j-ideal X e i j|≤ε := err e i j
    linarith [factor e i j]
  let E := Fintype.card (EdgeId q)
  let V := Fintype.card (Active q)
  rw [←exact X,evaluate,evaluate,←Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Active q → Address, (E:ℚ)*B^E*ε := by
      apply Finset.sum_le_sum
      intro h _
      let f := fun e : EdgeId q => T e (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)
      let g := fun e : EdgeId q => ideal X e (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)
      simpa only [Finset.card_univ] using KleinOctantSATDataPrecision.product_bound univ f g
        (zero_le_one.trans b) nn (fun e => near _ _ _) (fun e => by
          have le := factor e (addressAt h (recordEnds e).1) (addressAt h (recordEnds e).2)
          dsimp only [g]
          linarith)
        (fun e => (err e _ _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right b nn))
    _ = (64^V*E*B^E)*ε := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      change (64:ℚ)^V*(E*B^E*ε)=_
      ring
    _ ≤ _ := by
      let k := 6*vertices q+(scalarBits+1)*edges q
      have cap : (64:ℚ)^V*E*B^E≤2^k := by
        dsimp only [B,E,V,k]
        exact_mod_cast budget q
      have h := mul_le_mul_of_nonneg_right cap nn
      apply h.trans
      change (2:ℚ)^k*(1/2^(k+2))≤1/4
      rw [pow_add (2:ℚ) k 2,mul_one_div]
      have pos : 0<(2:ℚ)^k := by positivity
      rw [div_le_iff₀ (by positivity)]
      linarith

/-- Applies also when every exported scalar, including fixed gadget coefficients,
is perturbed independently before its 64-by-64 coupling table is formed. -/
theorem parameter_quarter (X : Cell q → ℚ) (unit : ∀ c, |X c|≤1) (Y : EdgeId q → ℚ)
    (err : ∀ e, |Y e-parameter X e|≤radius q) :
    |evaluate (fun e => coupling (Y e))-partition X|≤1/4 :=
  quarter X unit _ fun e i j => (coupling_dist _ _ i j).trans (err e)

open KleinOctantSATRootOracle KleinOctantSATSignCounting KleinOctantSATDyadicSign KleinOctantSATUnitColumn

/-- Use the direct signed column readout of each probe as the ideal data labels. -/
def data (x : Query q) (s : ℚ) (c : Cell q) := column x s c.1 c.2

theorem count_from_ports (Y : Query q → ℚ → EdgeId q → ℚ)
    (err : ∀ (p : Probe q) e, |Y p.input (dyadic p) e-parameter (data p.input (dyadic p)) e|≤radius q)
    (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => evaluate (fun e => coupling (Y x s e)))) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  apply measured_count
  intro p
  have h := parameter_quarter (data p.input (dyadic p))
    (fun c => abs_le.mpr (unit_weights p.input (unit p).1 (unit p).2 c.1 c.2)) _ (err p)
  rwa [show partition (data p.input (dyadic p))=KleinOctantSATMatrixReadout.value (column p.input (dyadic p)) by
    rw [KleinOctantSATMatrixReadout.permanent]; exact GridEdgePermanent.partition_eq_permanent _] at h

/-- A common dyadic denominator works also for the fixed rational coefficients
of the port gadgets. Choosing the integer numerator needs no exact root oracle. -/
noncomputable def rounded (q : ℕ) (w : ℚ) : ℚ := (⌊w*(2:ℚ)^digits q⌋:ℚ)/(2:ℚ)^digits q

theorem rounded_error (q : ℕ) (w : ℚ) : |rounded q w-w|≤radius q := by
  have pos : 0<(2:ℚ)^digits q := by positivity
  have le : rounded q w≤w := (div_le_iff₀ pos).2 (Int.floor_le _)
  rw [abs_of_nonpos (sub_nonpos.mpr le),radius]
  apply (le_div_iff₀ pos).2
  have h := Int.lt_floor_add_one (w*(2:ℚ)^digits q)
  rw [neg_sub,sub_mul,rounded,div_mul_cancel₀ _ pos.ne']
  linarith

theorem rounded_count (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => evaluate (fun e => coupling (rounded q (parameter (data x s) e))))) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card :=
  count_from_ports (fun x s e => rounded q (parameter (data x s) e)) (fun _ _ => rounded_error _ _) E


end D5.S3.Geometry.AngularReadouts.KleinOctantSATRawPortPrecision
