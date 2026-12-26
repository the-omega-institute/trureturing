/- GID: D5/S3/Arith/CyclotomicFields/DeepAntiDeckControl
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/DeepAntiDeckControl
   mirror-E: none(waiver:actual-high-tilted-deck-control)
   anchors: []
   utility: none
   digest: Exact square-zero rotation and normalized norm-kernel quotient in the deep ordinary anti class layer. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.DeepAntiDeckControl
open OrdinaryGoldenGenus
set_option autoImplicit false

variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private theorem power_of_delta_square_zero (S : A →+ A)
    (h : ∀ x, delta S (delta S x)=0) (n : ℕ) (x : A) :
    power S n x=x+n • delta S x := by
  have hfix : S (delta S x)=delta S x := by
    have hx := h x
    change S (delta S x)-delta S x=0 at hx
    exact sub_eq_zero.mp hx
  have hstep : S x=x+delta S x := by
    change S x=x+(S x-x)
    abel
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power,ih,map_add,map_nsmul,hfix,hstep,succ_nsmul]
    abel

private theorem odd_potential_delta (S : A →+ A)
    (h : ∀ n : ℕ, ∀ x : A,delta S (trace S n x)=n • delta S x)
    (m : ℕ) (x : A) :
    delta S (potential S (2*m+1) x)=m • ((2*m+1) • delta S x) := by
  induction m with
  | zero => simp [potential,trace]
  | succ m ih =>
    have hidx : 2*(m+1)+1=((2*m+1)+1)+1 := by omega
    calc
      _ = delta S
        (potential S (2*m+1) x+trace S (2*m+1) x+
          trace S ((2*m+1)+1) x) := by
        rw [hidx,potential,potential]
      _ = m • ((2*m+1) • delta S x)+(2*m+1) • delta S x+
          ((2*m+1)+1) • delta S x := by
        rw [map_add,map_add,ih,h,h]
      _ = (m+1) • ((2*(m+1)+1) • delta S x) := by
        simp only [smul_smul]
        rw [←add_nsmul,←add_nsmul]
        have he : m*(2*m+1)+(2*m+1)+((2*m+1)+1) =
            (m+1)*(2*(m+1)+1) := by ring
        rw [he]

/-- Actual deep norm/coinvariant data for the ordinary anti layer.
The supplied norm has kernel equal to the literal deck difference,
that kernel is killed by the odd relative modulus, and the ambient
modulus-torsion lies in the modulus multiples. These are the
arithmetic hypotheses provided by the written compatible tilted
class theorem. The relative trace is the protected actual rotation
trace, not an independent formal operation. -/
theorem actual_deep_anti_deck
    (σ : A →ₗ[R] A) (N : A →ₗ[R] B) (j : B →ₗ[R] A)
    (q m : ℕ) (hodd : q=2*m+1) (hN : Function.Surjective N)
    (hcoinv : LinearMap.range (σ-LinearMap.id) = LinearMap.ker N)
    (hkill : ∀ x, N x=0 → q • x=0)
    (hdeep : ∀ x : A,q • x=0 → ∃ y : A,x=q • y)
    (htr : ∀ x : A,trace σ.toAddMonoidHom q x=j (N x)) :
    let D : A →ₗ[R] A := σ-LinearMap.id
    let P := LinearMap.range (q • (LinearMap.id : A →ₗ[R] A))
    let K := LinearMap.ker N
    (∀ x : A,D (D x)=0) ∧
    (∀ x : A,q • D x=0) ∧
    (∀ n : ℕ,∀ x : A,power σ.toAddMonoidHom n x=x+n • D x) ∧
    (∀ x : A,trace σ.toAddMonoidHom q x=q • x) ∧
    (∀ x : A,j (N x)=q • x) ∧
    LinearMap.range j=P ∧
    (∀ z : B,j z=0 ↔ ∃ x : A,q • x=0 ∧ N x=z) ∧
    (∀ n : ℕ,∀ x : A,
      (∃ y : A,power σ.toAddMonoidHom n y-y=x) ↔
        ∃ y : A,N y=0 ∧ n • y=x) ∧
    (∃ L : (A ⧸ P) →ₗ[R] K,Function.Surjective L ∧
      (∀ x : A,((L (P.mkQ x)):A)=D x) ∧
      (∀ x : A,L (P.mkQ x)=0 ↔ σ x=x)) := by
  let D : A →ₗ[R] A := σ-LinearMap.id
  let P := LinearMap.range (q • (LinearMap.id : A →ₗ[R] A))
  let K := LinearMap.ker N
  have hd (x : A) : delta σ.toAddMonoidHom x=D x := rfl
  have hmem (x : A) : D x∈K := by
    change D x∈LinearMap.ker N
    rw [←hcoinv]
    exact ⟨x,rfl⟩
  have hqD (x : A) : q • D x=0 :=
    hkill _ (LinearMap.mem_ker.mp (hmem x))
  have hDq (x : A) : D (q • x)=0 := by
    rw [map_nsmul,hqD]
  have hsq (x : A) : D (D x)=0 := by
    obtain ⟨y,hy⟩ := hdeep _ (hqD x)
    rw [hy,hDq]
  have hδsq (x : A) :
      delta σ.toAddMonoidHom (delta σ.toAddMonoidHom x)=0 := by
    simpa only [hd] using hsq x
  have hp (n : ℕ) (x : A) :
      power σ.toAddMonoidHom n x=x+n • D x := by
    rw [←hd]
    exact power_of_delta_square_zero σ.toAddMonoidHom hδsq n x
  have htδ (n : ℕ) (x : A) :
      delta σ.toAddMonoidHom (trace σ.toAddMonoidHom n x)=
        n • delta σ.toAddMonoidHom x := by
    rw [trace_is_difference,hp,hd]
    abel
  have ht (x : A) : trace σ.toAddMonoidHom q x=q • x := by
    calc
      _ = q • x+delta σ.toAddMonoidHom
          (potential σ.toAddMonoidHom q x) :=
        trace_augmentation σ.toAddMonoidHom q x
      _ = q • x+m • (q • D x) := by
        rw [hodd,odd_potential_delta σ.toAddMonoidHom htδ m x,hd]
      _ = _ := by rw [hqD,smul_zero,add_zero]
  have hjN (x : A) : j (N x)=q • x := (htr x).symm.trans (ht x)
  have hjP : LinearMap.range j=P := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := hN z
      refine ⟨y,?_⟩
      change q • y=j (N y)
      exact (hjN y).symm
    · rintro ⟨y,hy⟩
      change q • y=x at hy
      exact ⟨N y,(hjN y).trans hy⟩
  have hcap (z : B) : j z=0 ↔ ∃ x : A,q • x=0 ∧ N x=z := by
    constructor
    · intro hz
      obtain ⟨x,rfl⟩ := hN z
      exact ⟨x,(hjN x).symm.trans hz,rfl⟩
    · rintro ⟨x,hqx,rfl⟩
      exact (hjN x).trans hqx
  have himage (n : ℕ) (x : A) :
      (∃ y : A,power σ.toAddMonoidHom n y-y=x) ↔
        ∃ y : A,N y=0 ∧ n • y=x := by
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨D y,LinearMap.mem_ker.mp (hmem y),?_⟩
      rw [hp] at hy
      calc
        _ = y+n • D y-y := by abel
        _ = _ := hy
    · rintro ⟨y,hy,hxy⟩
      have hm : y∈LinearMap.range D := by
        change y∈LinearMap.range (σ-LinearMap.id)
        rw [hcoinv,LinearMap.mem_ker]
        exact hy
      obtain ⟨w,rfl⟩ := hm
      refine ⟨w,?_⟩
      rw [hp]
      calc
        _ = n • D w := by abel
        _ = _ := hxy
  let Dc : A →ₗ[R] K := D.codRestrict K hmem
  have hPker : P≤LinearMap.ker Dc := by
    rintro x ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change D (q • y)=0
    exact hDq y
  let L : (A ⧸ P) →ₗ[R] K := P.liftQ Dc hPker
  have hL (x : A) : ((L (P.mkQ x)):A)=D x := by
    change ((P.liftQ Dc hPker (Submodule.Quotient.mk x)):A)=D x
    rw [Submodule.liftQ_apply]
    rfl
  have hLs : Function.Surjective L := by
    intro y
    have hy : (y:A)∈LinearMap.range D := by
      change (y:A)∈LinearMap.range (σ-LinearMap.id)
      rw [hcoinv]
      exact y.property
    obtain ⟨x,hx⟩ := hy
    refine ⟨P.mkQ x,?_⟩
    apply Subtype.ext
    exact (hL x).trans hx
  have hLker (x : A) : L (P.mkQ x)=0 ↔ σ x=x := by
    constructor
    · intro h
      have hz : D x=0 := by
        calc
          D x=((L (P.mkQ x)):A) := (hL x).symm
          _=0 := by rw [h] <;> rfl
      change σ x-x=0 at hz
      exact sub_eq_zero.mp hz
    · intro h
      apply Subtype.ext
      rw [hL]
      change σ x-x=0
      rw [h,sub_self]
  exact ⟨hsq,hqD,hp,ht,hjN,hjP,hcap,himage,⟨L,hLs,hL,hLker⟩⟩

#print axioms actual_deep_anti_deck
end D5.S3.Arith.CyclotomicFields.DeepAntiDeckControl
