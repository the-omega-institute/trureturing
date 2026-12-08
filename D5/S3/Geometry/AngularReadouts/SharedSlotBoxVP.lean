/- GID: D5/S3/Geometry/AngularReadouts/SharedSlotBoxVP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SharedSlotBoxVP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomial variable and degree bounds suffice for nonuniform rational VP of a native box family with one shared monomial slot table, using its actual coefficients as circuit constants. -/
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxSupport
import D5.S3.Combinatorics.AlgebraicComplexity.Statement
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Final.CClasses

namespace D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP
open BoxCoefficientTickets RunCoefficientWitness IntervalSlotReader IntervalTape MvPolynomial
set_option autoImplicit false
variable {v : ℕ}

private theorem powerSize {ι : Type} (i : ι) (n : ℕ) :
    Nc.CSize ((X i : MvPolynomial ι ℚ)^n) (2*n+1) n := by
  induction n with
  | zero => simpa using Nc.CSize.const (X := ι) (1 : ℚ)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul (Nc.CSize.var i)).mono (by omega) le_rfl

private theorem monomialSize {ι : Type} [Fintype ι] (m : ι →₀ ℕ) (q : ℚ) (D : ℕ) (h : ∀ i, m i≤D) :
    Nc.CSize (monomial m q) (Fintype.card ι*(2*D+2)+3) (Fintype.card ι*D) := by
  classical
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have p := Nc.CSize.prod Finset.univ (fun i _ => (powerSize i (m i)).mono
    (s' := 2*D+1) (by have := h i; omega) (h i))
  rw [show Fintype.card ι*(2*D+2)+3=1+(Fintype.card ι*(2*D+1+1)+1)+1 by ring]
  simpa only [Finset.card_univ,Nat.zero_add] using (Nc.CSize.const q).mul p

def gates (v D : ℕ) := (D+1)^36*(v*(2*D+2)+4)+1

theorem sparse_size {ι : Type} [Fintype ι] (p : MvPolynomial ι ℚ) (D : ℕ)
    (hd : p.totalDegree≤D) (card : p.support.card≤(D+1)^36) :
    Nc.CSize p (gates (Fintype.card ι) D) D := by
  classical
  have terms := Nc.CSize.sum p.support (fun m hm => monomialSize m (p.coeff m) D
    (fun i => degreeOf_le_iff.mp ((degreeOf_le_totalDegree p i).trans hd) m hm))
  rw [← p.as_sum] at terms
  exact ⟨terms.1.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ card) 1),hd⟩

theorem size (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (D : ℕ) (hd : (polynomial cap depth c ws row).totalDegree≤D) :
    Nc.CSize (polynomial cap depth c ws row) (gates v D) D := by
  simpa only [Fintype.card_fin] using sparse_size _ D hd (SharedSlotBoxSupport.support_bound cap depth c ws row D hd)

noncomputable def family (vars cap depth : ℕ → ℕ) (offset : ℕ → Fin 3) (ws : ℕ → List Window)
    (row : (k : ℕ) → Slot → Entry (vars k)) : Statement.Family ℚ where
  vars k := Fin (vars k)
  poly k := polynomial (cap k) (depth k) (offset k) (ws k) (row k)

private theorem envelope (v D : ℕ) : gates v D ≤ (v+D+4)^40 := by
  let u := v+D+4
  have h : v*(2*D+2)+4≤u^3 := by dsimp [u]; ring_nf; omega
  have prod := Nat.mul_le_mul (Nat.pow_le_pow_left (by dsimp [u]; omega : D+1≤u) 36) h
  rw [← pow_add] at prod
  change (D+1)^36*(v*(2*D+2)+4)≤u^39 at prod
  have pos : 0<u^39 := pow_pos (by dsimp [u]; omega) _
  have two := Nat.mul_le_mul_left (u^39) (show 2≤u by dsimp [u]; omega)
  change _ ≤ u^40
  rw [show (40:ℕ)=39+1 by decide,pow_succ]
  unfold gates
  omega

/-- Absorb a fixed power of a polynomially bounded family parameter into the VP size convention. -/
theorem power_envelope (e a k u : ℕ) (hk : u≤k^a+a+4) :
    let K := max (e*(a+5)) ((a+5)^e)
    u^e≤k^K+K := by
  let K := max (e*(a+5)) ((a+5)^e)
  by_cases small : k≤1
  · have ka : k^a≤1 := (Nat.pow_le_pow_left small _).trans (by simp)
    have hu : u≤a+5 := by omega
    exact (Nat.pow_le_pow_left hu e).trans ((le_max_right _ _).trans (Nat.le_add_left _ _))
  · have lo : 2≤k := by omega
    have ha := (Nat.lt_two_pow_self (n := a)).trans_le (Nat.pow_le_pow_left lo a)
    have five : 32≤k^5 := by simpa using Nat.pow_le_pow_left lo 5
    have prod := Nat.mul_le_mul_left (k^a) five
    have hu : u≤k^(a+5) := by rw [pow_add]; omega
    have up := Nat.pow_le_pow_left hu e
    rw [← pow_mul,Nat.mul_comm (a+5)] at up
    exact up.trans ((Nat.pow_le_pow_right (by omega) (le_max_left _ _)).trans (Nat.le_add_right _ _))

theorem sparse_family (F : Statement.Family ℚ)
    (card : ∀ k, (F.poly k).support.card≤((F.poly k).totalDegree+1)^36)
    (bounded : ∃ a : ℕ, ∀ k, Fintype.card (F.vars k)+(F.poly k).totalDegree≤k^a+a) :
    F ∈ Statement.VP ℚ := by
  obtain ⟨a,lim⟩ := bounded
  let K := max (40*(a+5)) ((a+5)^40)
  refine ⟨K,fun k => ?_⟩
  let p := F.poly k
  let u := Fintype.card (F.vars k)+p.totalDegree+4
  have hk : Fintype.card (F.vars k)+p.totalDegree≤k^a+a := lim k
  have major : u^40≤k^K+K := power_envelope 40 a k u (by dsimp [u]; omega)
  have small := (sparse_size p p.totalDegree le_rfl (card k)).1
  have base : u≤u^40 := by simpa using Nat.pow_le_pow_right (show 0<u by dsimp [u]; omega) (show 1≤40 by decide)
  have total := base.trans major
  change Fintype.card (F.vars k)≤_ ∧ p.totalDegree≤_ ∧ _
  exact ⟨by dsimp [u] at total; omega,by dsimp [u] at total; omega,
    small.mono ((envelope ..).trans major)⟩

theorem member (vars cap depth : ℕ → ℕ) (offset : ℕ → Fin 3) (ws : ℕ → List Window)
    (row : (k : ℕ) → Slot → Entry (vars k))
    (bounded : ∃ a : ℕ, ∀ k, vars k + (polynomial (cap k) (depth k) (offset k) (ws k) (row k)).totalDegree ≤ k^a+a) :
    family vars cap depth offset ws row ∈ Statement.VP ℚ := by
  apply sparse_family
  · intro k
    exact SharedSlotBoxSupport.support_bound _ _ _ _ _ _ le_rfl
  · obtain ⟨a,h⟩ := bounded
    refine ⟨a,fun k => ?_⟩
    change Fintype.card (Fin (vars k))+_ ≤ _
    rw [Fintype.card_fin]
    exact h k

end D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP
