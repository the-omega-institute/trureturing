/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallMajority
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict comparison of the full rational Hall polynomial equals strict majority of a fixed-width verifier. One branch reads 2n vertex bits and an unsigned fixed-width integer and computes a single rectangle charge. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedCount
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWitness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallMajority
set_option autoImplicit false

open Finset KleinOctantSATHallRectangles KleinOctantSATHallOracleEncoding KleinOctantSATHallSignedCount
open KleinOctantSATHallWitness
variable {n : ℕ}

abbrev Choices (n L : ℕ) := (Fin (n+n) → Bool) × Fin (2^(width n L+1))

def accepts (p : Num n) (q : Den n) (a : ℤ) (b L : ℕ) (w : Choices n L) : Bool :=
  let r : Rect n := (univ.filter fun i => w.1 (Fin.castAdd n i),univ.filter fun j => w.1 (Fin.natAdd n j))
  decide ((w.2.val:ℤ)<(2:ℤ)^(width n L)+charge p q a b r)

theorem branches (n L : ℕ) : Fintype.card (Choices n L) = 2^(n+n+width n L+1) := by
  simp only [Choices,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [←pow_add]
  congr 1

private theorem initial_segment {m k : ℕ} (hk : k ≤ m) :
    (univ.filter (fun j : Fin m => j.val<k)).card=k := by
  by_cases eq : k=m
  · subst k; simp [Fin.is_lt]
  · let j : Fin m := ⟨k,by omega⟩
    have same : univ.filter (fun i : Fin m => i.val<k)=Iio j := by ext i; simp [j,Fin.lt_def]
    rw [same,Fin.card_Iio]

private theorem fiber (W : ℕ) (z : ℤ) (bound : z.natAbs≤2^W) :
    (∑ j : Fin (2^(W+1)), if (j.val:ℤ)<(2:ℤ)^W+z then (1:ℤ) else 0)=(2:ℤ)^W+z := by
  have size : ((2^W:ℕ):ℤ)=(2:ℤ)^W := by norm_cast
  have both (m : ℕ) (v : ℤ) (h : v.natAbs ≤ m) : -(m:ℤ)≤v ∧ v≤(m:ℤ) := by
    cases v <;> simp_all
    omega
  have interval := both _ _ bound
  let k := ((2:ℤ)^W+z).toNat
  have val : (k:ℤ)=(2:ℤ)^W+z := Int.toNat_of_nonneg (by omega)
  have lim : k≤2^(W+1) := by rw [pow_succ]; omega
  rw [←val]
  simp only [Int.ofNat_lt,sum_boole,initial_segment lim]

theorem count (p : Num n) (q : Den n) (a : ℤ) (b L : ℕ)
    (hp : ∀ c,(p c).natAbs≤2^L) (hq : ∀ c,q c≤2^L) (ha : a.natAbs≤2^L) (hb : b≤2^L) :
    ((univ.filter fun w : Choices n L => accepts p q a b L w=true).card : ℤ) =
      (2:ℤ)^(n+n+width n L)+∑ r : Rect n,charge p q a b r := by
  rw [←sum_boole,Fintype.sum_prod_type]
  have each (e : Fin (n+n) → Bool) :
      (∑ j, if accepts p q a b L (e,j)=true then (1:ℤ) else 0) =
        (2:ℤ)^(width n L)+charge p q a b ((encode n).symm e) := by
    have rect : (encode n).symm e=(univ.filter fun i => e (Fin.castAdd n i),univ.filter fun j => e (Fin.natAdd n j)) := by
      ext <;> simp [encode]
    simpa only [accepts,decide_eq_true_eq,rect] using
      fiber (width n L) (charge p q a b ((encode n).symm e)) (charge_bound p q a b L _ hp hq ha hb)
  simp_rw [each]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,pow_add (2:ℤ) (n+n) (width n L),Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  exact (encode n).symm.sum_comp _

theorem majority (p : Num n) (q : Den n) (a : ℤ) (b L : ℕ)
    (qp : ∀ c,0<q c) (bp : 0<b)
    (hp : ∀ c,(p c).natAbs≤2^L) (hq : ∀ c,q c≤2^L) (ha : a.natAbs≤2^L) (hb : b≤2^L) :
    (a:ℚ)/b < value p q ↔ Fintype.card (Choices n L) <
      2*(univ.filter fun w : Choices n L => accepts p q a b L w=true).card := by
  have eq := count p q a b L hp hq ha hb
  rw [strict p q qp a b bp,branches,pow_succ]
  have cast : ((2^(n+n+width n L):ℕ):ℤ)=(2:ℤ)^(n+n+width n L) := by norm_cast
  omega


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallMajority
