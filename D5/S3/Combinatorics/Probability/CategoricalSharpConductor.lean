/- GID: D5/S3/Combinatorics/Probability/CategoricalSharpConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalSharpConductor
   mirror-E: none(waiver:sharp-positive-conductor-family)
   anchors: []
   utility: none
   digest: Sharp consecutive-coin positive-conductor family at arbitrary nullity. -/
import D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
import D5.S3.Combinatorics.Probability.CategoricalCycleConductor

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalSharpConductor
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel

/-- Last gap for two consecutive positive coefficients. -/
theorem consecutive_last_gap (a u v : ℤ) (ha : 2≤a) (hu : 0≤u) (hv : 0≤v) :
    a*u+(a+1)*v ≠ a*(a-1)-1 := by
  intro h
  have hs : u+v≤a-2 := by
    by_contra! H
    have hm := Int.mul_le_mul_of_nonneg_left (show a-1≤u+v by omega) (show 0≤a by omega)
    nlinarith
  have hm := Int.mul_le_mul_of_nonneg_left hs (show 0≤a by omega)
  nlinarith

abbrev Columns (k : ℕ) := Option (Fin (k+1))

/-- Rank-one intrinsic row, with an arbitrary number of repeated smaller
coefficient columns and one larger consecutive coefficient. -/
def sharpRow (a k : ℕ) : Matrix (Fin 1) (Columns k) ℤ :=
  Matrix.of fun _ j => if j.isNone then (a:ℤ)+1 else a

theorem sharpRow_surjective (a k : ℕ) : Function.Surjective (sharpRow a k).mulVec := by
  intro y
  let z : Columns k→ℤ := fun j => if j=none then y 0 else if j=some 0 then -y 0 else 0
  refine ⟨z,?_⟩
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  simp [sharpRow,mulVec,dotProduct,Fintype.sum_option,z,Finset.sum_ite_eq',Finset.sum_ite_eq]
  ring

theorem sharpRow_full_minor_cap (a k : ℕ) (f : Fin 1→Columns k) :
    (Matrix.of (fun i j => sharpRow a k i (f j)) : Matrix (Fin 1) (Fin 1) ℤ).det.natAbs≤a+1 := by
  rw [Matrix.det_fin_one]
  cases hf : f 0 <;> simp [sharpRow,hf] <;> omega

theorem sharpRow_exact_minor (a k : ℕ) :
    (Matrix.of (fun i (_j : Fin 1) => sharpRow a k i none) : Matrix (Fin 1) (Fin 1) ℤ).det.natAbs=a+1 := by
  rw [Matrix.det_fin_one]
  simp [sharpRow]
  omega

/-- All actual real coordinates can be strictly between zero and the unit
cap at the signed target one. -/
theorem sharpRow_strict_real (a k : ℕ) (ha : 2≤a) :
    ∃ x : Columns k→ℝ,
      (sharpRow a k).map (Int.castRingHom ℝ) *ᵥ x=(fun _=>1) ∧
      ∀ j,0<x j ∧ x j<1 := by
  let n : ℝ := (a:ℝ)+1+(k+1:ℝ)*a
  have hA : (2:ℝ)≤a := by exact_mod_cast ha
  have hn : 1<n := by dsimp [n]; nlinarith
  refine ⟨fun _=>1/n,?_,fun _ => ⟨by positivity,(div_lt_one (by linarith)).2 hn⟩⟩
  funext i
  simp [sharpRow,mulVec,dotProduct,Fintype.sum_option,← add_div,← mul_div_assoc,n]
  field_simp

theorem sharpRow_integer_last_gap (a k : ℕ) (ha : 2≤a) :
    ¬ ∃ z : Columns k→ℤ, (∀ j,0≤z j) ∧ sharpRow a k *ᵥ z=(fun _=>(a:ℤ)*((a:ℤ)-1)-1) := by
  rintro ⟨z,hz,h⟩
  have H := congrFun h (0:Fin 1)
  simp [sharpRow,mulVec,dotProduct,Fintype.sum_option,← Finset.mul_sum] at H
  have hU : 0≤∑ j : Fin (k+1),z (some j) := Finset.sum_nonneg fun _ _ =>hz _
  apply consecutive_last_gap (a:ℤ) _ _ (by exact_mod_cast ha) hU (hz none)
  linarith

/-- Universal positive conductor is attained by the row family, including
all nullities at least one: every integer scale above the exact threshold
has a nonnegative unit-cap table and the previous scale does not. -/
theorem sharpRow_conductor (a k : ℕ) (ha : 2≤a) (m : ℤ) (hm : (a:ℤ)*((a:ℤ)-1)≤m) :
    ∃ z : Columns k→ℤ, (∀ j,0≤z j ∧ z j≤m) ∧ sharpRow a k *ᵥ z=(fun _=>m) := by
  obtain ⟨x,hx,hpos⟩ := sharpRow_strict_real a k ha
  have hcard : Fintype.card (Columns k)=1+(k+1) := by simp [Nat.add_comm]
  have hA : (2:ℤ)≤a := by exact_mod_cast ha
  have hP : positiveConductor (a+1)≤m := by
    unfold positiveConductor
    simp only [Nat.cast_add,Nat.cast_one]
    apply max_le
    · nlinarith
    · nlinarith
  obtain ⟨z,hz,he⟩ := own_lattice_positive_box_conductor (sharpRow a k) hcard
    (sharpRow_surjective a k) (a+1) (by omega) (sharpRow_full_minor_cap a k)
    (fun _=>1) (fun _=>1) x (by simpa using hx) (by simpa using hpos) m hP
  refine ⟨z,by simpa using hz,?_⟩
  funext i
  simpa using congrFun he i

#print axioms sharpRow_conductor
#print axioms consecutive_last_gap
#print axioms sharpRow_surjective
#print axioms sharpRow_full_minor_cap
#print axioms sharpRow_exact_minor
#print axioms sharpRow_strict_real
#print axioms sharpRow_integer_last_gap

open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open D5.S3.Combinatorics.Probability.CategoricalCycleConductor (LocalCell localTable table_uniform local_uniform_repr)

/-- Arbitrarily many literal disjoint even cycles with one shared binary
owner, so all components communicate through their common owner labels. -/
def cycleSizes (a k : ℕ) : Columns k→ℕ := fun j=> if j.isNone then a else a-1
abbrev MultiCells (a k : ℕ) := Σ j : Columns k, LocalCell (cycleSizes a k j)
abbrev MultiVertices (a k : ℕ) := Σ j : Columns k, Fin 1 × Local (cycleSizes a k j)
def multiFirst (a k : ℕ) (p : MultiCells a k) : MultiVertices a k := ⟨p.1,first p.2⟩
def multiSecond (a k : ℕ) (p : MultiCells a k) : MultiVertices a k := ⟨p.1,second p.2⟩
def multiBinary (a k : ℕ) (p : MultiCells a k) : Bool := p.2.2.2
def multiTarget (a k : ℕ) (P n : ℤ) (x : MultiCells a k→ℤ) : Prop :=
  (∀ v,marginal (multiFirst a k) x v=P) ∧
  (∀ v,marginal (multiSecond a k) x v=P) ∧ marginal (multiBinary a k) x true=n

def multiTable (a k : ℕ) (P : ℤ) (t : Columns k→ℤ) : MultiCells a k→ℤ :=
  fun p => localTable _ P (t p.1) p.2

private theorem multi_sigma_marginal (a k : ℕ)
    (f : ∀ i : Columns k, LocalCell (cycleSizes a k i) → Fin 1 × Local (cycleSizes a k i))
    (x : MultiCells a k → ℤ) (i : Columns k) (v : Fin 1 × Local (cycleSizes a k i)) :
    marginal (fun p : MultiCells a k => (⟨p.1,f p.1 p.2⟩ : MultiVertices a k)) x ⟨i,v⟩ =
    marginal (f i) (fun p => x ⟨i,p⟩) v := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro q _
    have H : (⟨j,f j q⟩ : MultiVertices a k) ≠ ⟨i,v⟩ := fun h =>hj (congrArg Sigma.fst h)
    simp [H]
  · simp

/-- The two vertex-margin families give exactly one alternating parameter
on each literal cycle; this reuses the protected cyclic-constant theorem. -/
theorem multi_target_repr (a k : ℕ) (P n : ℤ) (x : MultiCells a k→ℤ)
    (h : multiTarget a k P n x) :
    x=multiTable a k P (fun i=>x ⟨i,(0,0,true)⟩) := by
  have ht (i : Columns k) : (fun p : LocalCell (cycleSizes a k i) => x ⟨i,p⟩) =
      localTable (cycleSizes a k i) P (x ⟨i,(0,0,true)⟩) := by
    apply local_uniform_repr
    constructor
    · intro v
      rw [← multi_sigma_marginal a k (fun _ =>first)]
      exact h.1 ⟨i,v⟩
    · intro v
      rw [← multi_sigma_marginal a k (fun _ =>second)]
      exact h.2.1 ⟨i,v⟩
  funext p
  rcases p with ⟨i,p⟩
  exact congrFun (ht i) p

/-- Shared binary marginal is the exact consecutive-coin row for every
literal multicycle table, not a surrogate observation. -/
theorem multi_binary_table (a k : ℕ) (ha : 1≤a) (P : ℤ) (t : Columns k→ℤ) :
    marginal (multiBinary a k) (multiTable a k P t) true=(sharpRow a k *ᵥ t) 0 := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  unfold mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i _
  have H : ((cycleSizes a k i:ℕ):ℤ)+1=sharpRow a k 0 i := by
    cases i <;> simp [cycleSizes,sharpRow] <;> omega
  change (∑ p : Fin 1 × Fin (cycleSizes a k i+1) × Bool,
      if p.2.2=true then (if p.2.2 then t i else P-t i) else 0)=_
  change _=sharpRow a k 0 i*t i
  rw [← H]
  simp [Fintype.sum_prod_type,add_mul]

/-- The omitted default binary margin follows from the literal vertex
margins, so the target actually fixes every owner value. -/
theorem multi_default_margin (a k : ℕ) (ha : 1≤a) (P n : ℤ)
    (x : MultiCells a k→ℤ) (h : multiTarget a k P n x) :
    marginal (multiBinary a k) x false=((a:ℤ)+1+(k+1:ℤ)*a)*P-n := by
  classical
  have htot : (∑ v,marginal (multiFirst a k) x v)=∑ p,x p := by
    unfold marginal
    rw [Finset.sum_comm]
    simp
  simp_rw [h.1] at htot
  rw [Fintype.sum_sigma] at htot
  have hc (i : Columns k) : (∑ _v : Fin 1 × Local (cycleSizes a k i),P)=
      ((cycleSizes a k i:ℤ)+1)*P := by simp [Fintype.sum_prod_type,add_mul]
  simp_rw [hc] at htot
  rw [Fintype.sum_option] at htot
  simp [cycleSizes] at htot
  have ha' : ((a-1:ℕ):ℤ)+1=a := by omega
  rw [ha'] at htot
  have hb : marginal (multiBinary a k) x false+marginal (multiBinary a k) x true=∑ p,x p := by
    unfold marginal
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    cases multiBinary a k p <;> simp
  rw [h.2.2,← htot] at hb
  linarith

/-- Every signed parameter vector gives the corresponding actual target. -/
theorem multi_target_table (a k : ℕ) (ha : 1≤a) (P : ℤ) (t : Columns k→ℤ) :
    multiTarget a k P ((sharpRow a k *ᵥ t) 0) (multiTable a k P t) := by
  refine ⟨?_,?_,multi_binary_table a k ha P t⟩
  · rintro ⟨i,v⟩
    change marginal (fun p : MultiCells a k=>(⟨p.1,first p.2⟩ : MultiVertices a k)) _ ⟨i,v⟩=_
    rw [multi_sigma_marginal a k (fun _=>first)]
    exact (table_uniform (cycleSizes a k i) P (t i)).1 v
  · rintro ⟨i,v⟩
    change marginal (fun p : MultiCells a k=>(⟨p.1,second p.2⟩ : MultiVertices a k)) _ ⟨i,v⟩=_
    rw [multi_sigma_marginal a k (fun _=>second)]
    exact (table_uniform (cycleSizes a k i) P (t i)).2 v

/-- Actual multicycle nonnegative fibre is exactly the bounded coin box. -/
theorem multi_actual_coin_iff (a k : ℕ) (ha : 1≤a) (P n : ℤ) :
    (∃ x,multiTarget a k P n x ∧ ∀ p,0≤x p) ↔
    ∃ t : Columns k→ℤ, (∀ i,0≤t i ∧ t i≤P) ∧ (sharpRow a k *ᵥ t) 0=n := by
  constructor
  · rintro ⟨x,h,hx⟩
    let t : Columns k→ℤ := fun i=>x ⟨i,(0,0,true)⟩
    have HE : x=multiTable a k P t := multi_target_repr a k P n x h
    refine ⟨t,fun i=>⟨hx _,?_⟩,?_⟩
    · have H := hx ⟨i,(0,0,false)⟩
      rw [HE] at H
      simpa [multiTable,localTable] using H
    · rw [← multi_binary_table a k ha P t,← HE]
      exact h.2.2
  · rintro ⟨t,ht,h⟩
    refine ⟨multiTable a k P t,?_,?_⟩
    · rw [← h]; exact multi_target_table a k ha P t
    · rintro ⟨i,j,l,b⟩
      cases b
      · exact sub_nonneg.mpr (ht i).2
      · exact (ht i).1

/-- Signed integral target one lies in the actual image lattice. -/
theorem multi_signed_target (a k : ℕ) (ha : 1≤a) :
    ∃ x,multiTarget a k 1 1 x := by
  obtain ⟨t,ht⟩ := sharpRow_surjective a k (fun _=>1)
  refine ⟨multiTable a k 1 t,?_⟩
  have h0 : (sharpRow a k *ᵥ t) 0=1 := congrFun ht 0
  simpa only [h0] using multi_target_table a k ha 1 t

/-- An exact common-denominator witness to strict positive feasibility at
the signed target one, with every literal edge mass between zero and one
after dividing by the positive denominator. -/
theorem multi_positive_target_denominator (a k : ℕ) (ha : 2≤a) :
    ∃ Q : ℤ, 1<Q ∧ ∃ x, multiTarget a k Q Q x ∧ ∀ p,0<x p ∧ x p<Q := by
  let Q : ℤ := (a:ℤ)+1+(k+1:ℤ)*a
  have hA : (2:ℤ)≤a := by exact_mod_cast ha
  have hQ : 1<Q := by dsimp [Q]; nlinarith
  have H : (sharpRow a k *ᵥ (fun _=>1)) 0=Q := by
    simp [sharpRow,mulVec,dotProduct,Fintype.sum_option,Q]
  refine ⟨Q,hQ,multiTable a k Q (fun _=>1),?_,?_⟩
  · simpa only [H] using multi_target_table a k (by omega) Q (fun _=>1)
  · rintro ⟨i,j,l,b⟩
    cases b <;> simp [multiTable,localTable] <;> omega

/-- All scales above the sharp threshold are feasible on the actual
connected multicycle carrier, not merely the intrinsic row. -/
theorem multi_actual_conductor (a k : ℕ) (ha : 2≤a) (m : ℤ)
    (hm : (a:ℤ)*((a:ℤ)-1)≤m) :
    ∃ x,multiTarget a k m m x ∧ ∀ p,0≤x p := by
  obtain ⟨t,ht,h⟩ := sharpRow_conductor a k ha m hm
  exact (multi_actual_coin_iff a k (by omega) _ _).mpr ⟨t,ht,congrFun h 0⟩

/-- The actual common-owner cycle family retains the last Frobenius gap
for every child multiplicity, not just two cycles. -/
theorem multi_actual_last_gap (a k : ℕ) (ha : 2≤a) :
    ¬ ∃ x, multiTarget a k ((a:ℤ)*((a:ℤ)-1)-1) ((a:ℤ)*((a:ℤ)-1)-1) x ∧
      ∀ p,0≤x p := by
  intro h
  obtain ⟨t,ht,he⟩ := (multi_actual_coin_iff a k (by omega) _ _).mp h
  apply sharpRow_integer_last_gap a k ha
  refine ⟨t,fun i=>(ht i).1,?_⟩
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  simpa [hi] using he


def sharesMultiOwner (a k : ℕ) (p q : MultiCells a k) : Prop :=
  multiFirst a k p=multiFirst a k q ∨ multiSecond a k p=multiSecond a k q ∨
    multiBinary a k p=multiBinary a k q

/-- The literal categorical incidence carrier is connected through its
shared binary owner and the alternate edge at the same first vertex:
any two cells can be joined in at most two owner-sharing steps. -/
theorem multi_owner_connected (a k : ℕ) (p q : MultiCells a k) :
    ∃ r,sharesMultiOwner a k p r ∧ sharesMultiOwner a k r q := by
  rcases p with ⟨i,j,l,b⟩
  let r : MultiCells a k := ⟨i,(j,l,multiBinary a k q)⟩
  refine ⟨r,Or.inl ?_,Or.inr (Or.inr ?_)⟩ <;> rfl

#print axioms multi_owner_connected
#print axioms multi_target_repr
#print axioms multi_binary_table
#print axioms multi_default_margin
#print axioms multi_target_table
#print axioms multi_actual_coin_iff
#print axioms multi_signed_target
#print axioms multi_positive_target_denominator
#print axioms multi_actual_conductor
#print axioms multi_actual_last_gap
end D5.S3.Combinatorics.Probability.CategoricalSharpConductor
