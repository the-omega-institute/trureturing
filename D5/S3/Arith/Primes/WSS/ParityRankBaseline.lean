/- GID: D5/S3/Arith/Primes/WSS/ParityRankBaseline
   generality: G
   mirror-B: D5/B/S3/Arith/Primes/WSS/ParityRankBaseline
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Same-parity rank estimates of the complementary harmonic matrix do not assume Wall–Sun–Sun, and give a lower bound on the nullity of its ambient matrix. -/
import D5.S3.Arith.Primes.WSS.ComplementaryIntervals
set_option autoImplicit false
open scoped BigOperators Matrix
namespace D5.S3.Arith.Primes.WSS.ParityRankBaseline
open D5.S3.Arith.Primes.WSS.ComplementaryDeterminant
open D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
open D5.S3.Arith.Primes.WSS.ComplementaryIntervals
variable (p : ℕ) [Fact p.Prime]

theorem intPower_same_parity (l r : ℚ) (u v ell : ℕ) (h : u % 2 = v % 2) :
    intPower p (Bwide p) l r u ell = intPower p (Bwide p) l r v ell := by
  unfold intPower
  congr 1
  ext k
  simp [band]
  omega

theorem split_rank_same_parity (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=1 ∨ p%5=4) (hI : ∀ u∈I, splitOK p u)
    (s : ℕ) (hpar : ∀ u∈I, u%2=s%2) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank ≤ (Tsplit p).card := by
  apply split_rank p I hp hres hI (2*intPower p (Bwide p) (beta p) (alphaSplit p) s 1)
  · intro u hu
    rw [split_boundary_identity p u 1 hp hres (hI u hu),
      intPower_same_parity p _ _ u s 1 (hpar u hu)]
    ring
  · intro u hu
    rw [split_boundary_identity p u 2 hp hres (hI u hu)]
    ring

theorem inert_rank_same_parity (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=2 ∨ p%5=3) (hI : ∀ u∈I, inertOK p u)
    (s : ℕ) (hpar : ∀ u∈I, u%2=s%2) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank ≤ (Tinert p).card := by
  apply inert_rank p I hp hres hI (2*intPower p (Bwide p) (alphaInert p) (beta p) s 1)
  · intro u hu
    rw [inert_boundary_identity p u 1 hp hres (hI u hu),
      intPower_same_parity p _ _ u s 1 (hpar u hu)]
    ring
  · intro u hu
    rw [inert_boundary_identity p u 2 hp hres (hI u hu)]
    ring

section Ambient
variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def select (e : κ → ι) : Matrix κ ι K := fun i j => if e i = j then 1 else 0

omit [Fintype κ] in
theorem select_mul_transpose (e : κ → ι) (he : Function.Injective e) :
    select (K:=K) e * (select (K:=K) e)ᵀ = (1 : Matrix κ κ K) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,select]
  rw [Finset.sum_eq_single (e i)]
  · by_cases h : i=j
    · subst j
      simp
    · have hn : e j ≠ e i := fun H => h (he H.symm)
      simp [hn,h]
  · intro b hb hne
    have hab : e i ≠ b := Ne.symm hne
    simp [hab]
  · simp

theorem select_rank (e : κ → ι) (he : Function.Injective e) :
    (select (K:=K) e).rank = Fintype.card κ := by
  apply le_antisymm (Matrix.rank_le_card_height _)
  have h := Matrix.rank_mul_le_left (select (K:=K) e) (select (K:=K) e)ᵀ
  rwa [select_mul_transpose e he,Matrix.rank_one] at h

theorem select_transpose_rank (e : κ → ι) (he : Function.Injective e) :
    ((select (K:=K) e)ᵀ).rank = Fintype.card κ := by
  apply le_antisymm (Matrix.rank_le_card_width _)
  have h := Matrix.rank_mul_le_right (select (K:=K) e) (select (K:=K) e)ᵀ
  rwa [select_mul_transpose e he,Matrix.rank_one] at h

omit [Fintype κ] [DecidableEq κ] in
theorem select_mul (A : Matrix ι ι K) (e : κ → ι) :
    select (K:=K) e * A = A.submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply,select,Matrix.submatrix_apply,id_eq]
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro b hb hne
    have hab : e i ≠ b := Ne.symm hne
    simp [hab]
  · simp

omit [Fintype κ] [DecidableEq κ] in
theorem select_mul_mul_transpose (A : Matrix ι ι K) (e : κ → ι) :
    (select (K:=K) e * A) * (select (K:=K) e)ᵀ = A.submatrix e e := by
  rw [select_mul]
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,select,Matrix.submatrix_apply,id_eq]
  rw [Finset.sum_eq_single (e j)]
  · simp
  · intro b hb hne
    have hab : e j ≠ b := Ne.symm hne
    simp [hab]
  · simp

/-- Deleting n−k rows and columns loses at most 2(n−k) in rank.
Together with a principal-block rank bound this yields an ambient nullity baseline. -/
theorem rank_principal_upper (A : Matrix ι ι K) (e : κ → ι)
    (he : Function.Injective e) (t : ℕ) (hblock : (A.submatrix e e).rank ≤ t) :
    A.rank + 2 * Fintype.card κ ≤ t + 2 * Fintype.card ι := by
  have h1 := Matrix.rank_mul_ge (select (K:=K) e) A
  have h2 := Matrix.rank_mul_ge (select (K:=K) e * A) (select (K:=K) e)ᵀ
  rw [select_rank e he] at h1
  rw [select_transpose_rank e he, select_mul_mul_transpose] at h2
  omega

end Ambient

theorem reduced_rank_eq (I : Finset ℕ) (hadm : ∀ a∈I, admissibleUnits p a)
    (hgap : ∀ a b : I, a≠b → (gap a b:ZMod p)≠0) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank =
      (fieldCompanion p I).rank := by
  congr 1
  ext a b
  exact cast_companion p I a b (hadm a a.property) (hadm b b.property) (hgap a b)

section Scaled
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem split_scaled_ambient_rank (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=1 ∨ p%5=4) (hI : ∀ u∈I, splitOK p u)
    (s : ℕ) (hpar : ∀ u∈I, u%2=s%2)
    (A : Matrix ι ι ℤ) (e : I → ι) (he : Function.Injective e) (L : I → ℤ)
    (hA : ∀ a b : I, (A (e a) (e b):ℚ)=(L a:ℚ)*companionMatrix I a b*(L b:ℚ)) :
    (A.map (fun x:ℤ => (x:ZMod p))).rank + 2*I.card ≤
      (Tsplit p).card + 2*Fintype.card ι := by
  have hadm : ∀ u∈I, admissibleUnits p u :=
    fun u hu => split_units p u hp hres (hI u hu)
  have hgap : ∀ a b : I, a≠b → (gap a b:ZMod p)≠0 := by
    intro a b h
    simpa [gap] using split_gap_unit p a b hp (hI a a.property) (hI b b.property)
      (fun e => h (Subtype.ext e))
  have h := split_rank_same_parity p I hp hres hI s hpar
  rw [reduced_rank_eq p I hadm hgap] at h
  have H := scaled_rank_bound p I L (A.submatrix e e) hA hadm hgap
  have H' : ((A.map (fun x:ℤ => (x:ZMod p))).submatrix e e).rank ≤ (Tsplit p).card :=
    H.trans h
  have out := rank_principal_upper (A.map (fun x:ℤ => (x:ZMod p))) e he _ H'
  simpa using out

theorem inert_scaled_ambient_rank (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=2 ∨ p%5=3) (hI : ∀ u∈I, inertOK p u)
    (s : ℕ) (hpar : ∀ u∈I, u%2=s%2)
    (A : Matrix ι ι ℤ) (e : I → ι) (he : Function.Injective e) (L : I → ℤ)
    (hA : ∀ a b : I, (A (e a) (e b):ℚ)=(L a:ℚ)*companionMatrix I a b*(L b:ℚ)) :
    (A.map (fun x:ℤ => (x:ZMod p))).rank + 2*I.card ≤
      (Tinert p).card + 2*Fintype.card ι := by
  have hadm : ∀ u∈I, admissibleUnits p u :=
    fun u hu => inert_units p u hp hres (hI u hu)
  have hgap : ∀ a b : I, a≠b → (gap a b:ZMod p)≠0 := by
    intro a b h
    simpa [gap] using inert_gap_unit p a b hp (hI a a.property) (hI b b.property)
      (fun e => h (Subtype.ext e))
  have h := inert_rank_same_parity p I hp hres hI s hpar
  rw [reduced_rank_eq p I hadm hgap] at h
  have H := scaled_rank_bound p I L (A.submatrix e e) hA hadm hgap
  have H' : ((A.map (fun x:ℤ => (x:ZMod p))).submatrix e e).rank ≤ (Tinert p).card :=
    H.trans h
  have out := rank_principal_upper (A.map (fun x:ℤ => (x:ZMod p))) e he _ H'
  simpa using out

end Scaled
end D5.S3.Arith.Primes.WSS.ParityRankBaseline
