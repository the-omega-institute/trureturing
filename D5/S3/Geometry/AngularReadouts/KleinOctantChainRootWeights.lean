/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantChainRootWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantChainRootWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The distinct feasible root numerators form a consecutive interval. Their multilinear bit-weight enumerator is a difference of two shared binary prefix evaluations over any commutative ring. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantChainSpectrum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantChainRootWeights
set_option autoImplicit false

open KleinOctantChainSpectrum

def lower (D : ℕ) := D/3+1
def upper (m D : ℕ) := ((2*4^m+1)*D-1)/(6*4^m)+1

theorem root_range (m D k : ℕ) (hD : 0<D) : rootAt m D k ↔ lower D≤k ∧ k<upper m D := by
  rw [root_iff m D k hD]
  let p := 4^m
  have ppos : 0<p := by dsimp [p]; positivity
  have npos : 0<(2*p+1)*D := Nat.mul_pos (by omega) hD
  have natIff : k<upper m D ↔ 6*p*k<(2*p+1)*D := by
    change k<(((2*p+1)*D-1)/(6*p))+1 ↔ _
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by omega : 0<6*p),Nat.mul_comm k]
    omega
  rw [natIff]
  have id : ((2:ℤ)*(p:ℤ)+1)*D-6*p*k=D-2*p*(3*k-D) := by ring
  change (0<3*(k:ℤ)-D ∧ 2*(p:ℤ)*(3*k-D)<D) ↔ _
  constructor
  · rintro ⟨a,b⟩
    refine ⟨by unfold lower; omega,?_⟩
    exact_mod_cast (show (6:ℤ)*p*k<(2*p+1)*D by linarith only [id,b])
  · rintro ⟨a,b⟩
    have h : (6:ℤ)*p*k<(2*p+1)*D := by exact_mod_cast b
    exact ⟨by unfold lower at a; omega,by linarith only [h,id]⟩

variable {R : Type*} [CommRing R]
def term (W : ℕ → Bool → R) : ℕ → ℕ → R
  | 0,_ => 1
  | n+1,k => if k<2^n then W n false*term W n k else W n true*term W n (k-2^n)

-- Pair the full weight with the strict-prefix weight. Only one recursive call is needed per bit.
def scan (W : ℕ → Bool → R) : ℕ → ℕ → R × R
  | 0,b => (1,if b=0 then 0 else 1)
  | n+1,b =>
    let (t,s) := scan W n (if b≤2^n then b else b-2^n)
    ((W n false+W n true)*t,
      if b≤2^n then W n false*s else W n false*t+W n true*s)

private theorem low_sum (W : ℕ → Bool → R) (n b : ℕ) (h : b≤2^n) :
    (∑ k ∈ Finset.range b, term W (n+1) k)=W n false*∑ k ∈ Finset.range b, term W n k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [term,lt_of_lt_of_le (Finset.mem_range.mp hk) h]

private theorem split_sum (W : ℕ → Bool → R) (n u : ℕ) :
    (∑ k ∈ Finset.range (2^n+u), term W (n+1) k)=
    W n false*(∑ k ∈ Finset.range (2^n), term W n k)+W n true*(∑ k ∈ Finset.range u, term W n k) := by
  rw [Finset.sum_range_add,low_sum _ _ _ le_rfl]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [term]

theorem scan_exact (W : ℕ → Bool → R) (n b : ℕ) (h : b≤2^n) :
    scan W n b=(∑ k ∈ Finset.range (2^n), term W n k,∑ k ∈ Finset.range b, term W n k) := by
  induction n generalizing b with
  | zero =>
    have lim : b≤1 := by simpa using h
    interval_cases b <;> simp [scan,term]
  | succ n ih =>
    have full := split_sum W n (2^n)
    rw [show 2^n+2^n=2^(n+1) by omega] at full
    have lim : b≤2^n+2^n := by simpa [pow_succ,Nat.mul_two] using h
    by_cases left : b≤2^n
    · simp only [scan,ite_eq_left left,ih b left,full,low_sum W n b left,add_mul]
    · have left' : 2^n≤b := by omega
      have right := split_sum W n (b-2^n)
      rw [Nat.add_sub_of_le left'] at right
      simp only [scan,ite_eq_right left,ih _ (by omega : b-2^n≤2^n),full,right,add_mul]

theorem weights (W : ℕ → Bool → R) (m D n : ℕ) (pos : 0<D) (bits : upper m D≤2^n)
    :
    (∑ k ∈ Finset.Ico (lower D) (upper m D), term W n k)=
    (scan W n (upper m D)).2-(scan W n (lower D)).2 := by
  have ordered : lower D≤upper m D := by
    let p := 4^m
    have h := Nat.mul_le_mul_left (2*p) (show 3*(D/3)≤D by omega)
    change D/3+1≤((2*p+1)*D-1)/(6*p)+1
    rw [Nat.add_le_add_iff_right,Nat.le_div_iff_mul_le (by dsimp [p]; positivity : 0<6*p)]
    have le : D/3*(6*p)≤(2*p)*D := by nlinarith only [h]
    rw [Nat.add_mul,one_mul]
    omega
  rw [scan_exact _ _ _ bits,scan_exact _ _ _ (ordered.trans bits)]
  exact eq_sub_of_add_eq (by simpa [add_comm] using
    (Finset.sum_range_add_sum_Ico (term W n) ordered))


end D5.S3.Geometry.AngularReadouts.KleinOctantChainRootWeights
