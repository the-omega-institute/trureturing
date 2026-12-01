/- GID: D5/S3/Quantum/Dynamics/DyadicEchoDimensions
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/DyadicEchoDimensions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a primitive seed direction u and reduced denominator B=2^r m with m odd, a finite integer echo has zero overlap exactly when m² divides u · u and r obeys the dimension bound. -/
import D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation

namespace D5.S3.Quantum.Dynamics.DyadicEchoDimensions
open Matrix D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
open D5.S3.Quantum.Dynamics.PrimitiveEchoCriterion
open scoped Matrix

variable {d : ℕ}

private def reflector (w : Vec d) : Mat d := (4:ℤ) • (1 : Mat d) - vecMulVec w w

private theorem reflector_gram (w : Vec d) (norm : w ⬝ᵥ w = 8) :
    (reflector w)ᵀ * reflector w = (2^4:ℤ) • (1 : Mat d) := by
  have square : vecMulVec w w * vecMulVec w w = (8:ℤ) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, norm]
    ext i j
    change w i*(8*w j) = 8*(w i*w j)
    ring
  rw [reflector, transpose_sub, transpose_smul, transpose_one, transpose_vecMulVec,
    sub_mul, mul_sub, mul_sub, square]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, smul_smul]
  ext i j
  change 4*4*(1:Mat d) i j - 4*(vecMulVec w w) i j - (4*(vecMulVec w w) i j - 8*(vecMulVec w w) i j) = 2^4*(1:Mat d) i j
  ring

private theorem reflector_apply (w u : Vec d) :
    reflector w *ᵥ u = (4:ℤ) • u - (w ⬝ᵥ u) • w := by
  rw [reflector, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec]
  funext i
  change 4*u i - w i*(w ⬝ᵥ u) = 4*u i - (w ⬝ᵥ u)*w i
  ring

private theorem odd_part_necessary (a b m c : ℤ) (cop : IsCoprime m a) (odd : IsCoprime m 2)
    (mb : m ∣ b) (hc : c ≠ 0) (u : Vec d) (prim : ∃ h : Vec d, h ⬝ᵥ u = 1) (w : List (Step d))
    (zero : overlap a b (c • u) w = 0) : m^2 ∣ (u ⬝ᵥ u) := by
  obtain ⟨e,rfl⟩ := mb
  let adapt (g : Step d) : Step d := {g with turn := e^2 • g.turn}
  have word (v : Vec d) (l : List (Step d)) :
      paths a (m*e) v l = paths a m v (l.map adapt) := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      simp only [paths, List.map_cons, ih]
      congr 1
      funext i
      dsimp [adapt]
      rw [smul_mulVec]
      change _ = _ + m^2*(e^2*_)
      ring
  apply (zero_overlap_iff a m cop odd c hc u prim).mp
  refine ⟨w.map adapt,?_⟩
  simpa only [overlap, word] using zero

private theorem gram_pairing (C : Mat d) (k : ℕ) (gram : Cᵀ * C = (2^k:ℤ) • 1)
    (u v : Vec d) : (C *ᵥ u) ⬝ᵥ (C *ᵥ v) = 2^k * (u ⬝ᵥ v) := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, gram, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm v u]

/-- A Bézout witness for x whose squared norm contains B² gives a final return,
even when the two arriving paths have different integer scales. -/
private theorem finish_at_direction (a b c q : ℤ) (v x : Vec d) (w : List (Step d))
    (arrival : paths a b v w = (c • x,q • x)) (div : b^2 ∣ (x ⬝ᵥ x))
    (primitive : ∃ h : Vec d, h ⬝ᵥ x = 1) :
    ∃ g : Step d, overlap a b v (g :: w) = 0 := by
  obtain ⟨t,ht⟩ := div
  obtain ⟨h,hh⟩ := primitive
  let z := -(a^2*t)
  refine ⟨rankOneGate z h,?_⟩
  have im : (rankOneGate z h).turn *ᵥ x = z • h := by
    funext i
    change (∑ j, z*h i*h j*x j) = z*h i
    simp_rw [mul_assoc (z*h i)]
    rw [← Finset.mul_sum]
    change z*h i*(h ⬝ᵥ x) = _
    rw [hh, mul_one]
  unfold overlap
  simp only [paths, arrival]
  change ((1:Mat d) *ᵥ (c • x)) ⬝ᵥ
    (a^2 • ((1:Mat d) *ᵥ (q • x)) +
      b^2 • ((rankOneGate z h).turn *ᵥ ((1:Mat d) *ᵥ (q • x)))) = _
  rw [one_mulVec,one_mulVec,mulVec_smul,im,smul_dotProduct,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    dotProduct_comm x h,hh,ht]
  simp only [smul_eq_mul,z]
  ring

private theorem primitive_after_dyadic (g : Step d) (u x : Vec d) (e : ℕ)
    (primitive : ∃ h : Vec d, h ⬝ᵥ u = 1) (image : g.control *ᵥ u = (2^e:ℤ) • x)
    (odd : ∃ i, Odd (x i)) : ∃ h : Vec d, h ⬝ᵥ x = 1 := by
  obtain ⟨h,hh⟩ := primitive
  obtain ⟨i,t,ht⟩ := odd
  have norm := gram_pairing g.control g.shift g.gram h u
  rw [hh,mul_one,image,dotProduct_smul,smul_eq_mul] at norm
  have chi : IsCoprime (2:ℤ) (x i) := ⟨-t,1,by rw [ht];ring⟩
  obtain ⟨r,s,bez⟩ := chi.pow_left (m:=g.shift)
  refine ⟨(r*2^e) • (g.control *ᵥ h) + Pi.single i s,?_⟩
  rw [add_dotProduct,smul_dotProduct,single_dotProduct,smul_eq_mul]
  linear_combination r*norm + bez

private def spread (embedding : Fin 5 ↪ Fin d) (w : Vec 5) : Vec d :=
  ∑ i, Pi.single (embedding i) (w i)

private theorem spread_get (f : Fin 5 ↪ Fin d) (w : Vec 5) (i : Fin 5) :
    spread f w (f i) = w i := by
  classical
  simp [spread, Finset.sum_apply, Pi.single_apply, f.injective.eq_iff]

private theorem spread_pair (f : Fin 5 ↪ Fin d) (w : Vec 5) (x : Vec d) :
    spread f w ⬝ᵥ x = w ⬝ᵥ (x ∘ f) := by
  classical
  unfold spread
  rw [sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change Pi.single (f i) (w i) ⬝ᵥ x = w i * x (f i)
  simp

private theorem spread_norm (f : Fin 5 ↪ Fin d) (w : Vec 5) :
    spread f w ⬝ᵥ spread f w = w ⬝ᵥ w := by
  rw [spread_pair]
  congr 1
  funext i
  exact spread_get f w i

private theorem five_positions (hd : 5 ≤ d) (v : Vec d) (odd : ∃ j, Odd (v j)) :
    ∃ f : Fin 5 ↪ Fin d, ∃ i, Odd (v (f i)) := by
  obtain ⟨j,hj⟩ := odd
  let incl := Fin.castLEEmb hd
  let move := Equiv.swap (incl 0) j
  refine ⟨incl.trans move.toEmbedding,0,?_⟩
  simpa [incl,move] using hj

private theorem first_odd_position (hd : 5 ≤ d) (v : Vec d) (h : ∃ i, Odd (v i)) :
    ∃ f : Fin 5 ↪ Fin d, Odd (v (f 0)) := by
  obtain ⟨f,i,hi⟩ := five_positions hd v h
  refine ⟨(Equiv.swap 0 i).toEmbedding.trans f,?_⟩
  simpa using hi

private theorem coordinate_odd_of_primitive (v : Vec d) (primitive : ∃ h : Vec d, h ⬝ᵥ v = 1) :
    ∃ i, Odd (v i) := by
  obtain ⟨h,hh⟩ := primitive
  by_contra! allEven
  have ev (i : Fin d) : Even (v i) := Int.not_odd_iff_even.mp (allEven i)
  obtain ⟨f,hf⟩ : ∃ x : Vec d, v = (2:ℤ) • x := by
    choose x hx using ev
    exact ⟨x,funext fun i => by change v i=2*x i;rw [hx];ring⟩
  rw [hf,dotProduct_smul,smul_eq_mul] at hh
  omega

private theorem choose_reflector (hd : 5 ≤ d) (u : Vec d) (od : ∃ i, Odd (u i)) :
    ∃ w : Vec d, w ⬝ᵥ w=8 ∧ (∃ j, w j=1) ∧ ¬ (4:ℤ) ∣ (w ⬝ᵥ u) := by
  obtain ⟨f,t,ht⟩ := first_odd_position hd u od
  let a : Vec 5 := ![1,1,1,1,2]
  let b : Vec 5 := ![-1,1,1,1,2]
  have n₁ : a ⬝ᵥ a=8 := by decide
  have n₂ : b ⬝ᵥ b=8 := by decide
  have diff : spread f a ⬝ᵥ u - spread f b ⬝ᵥ u = 2*u (f 0) := by
    rw [spread_pair,spread_pair]
    simp [a,b,dotProduct,Fin.sum_univ_succ,Function.comp_apply]
    ring
  by_cases dvd : (4:ℤ) ∣ (spread f a ⬝ᵥ u)
  · refine ⟨spread f b,(spread_norm f b).trans n₂,⟨f 1,(spread_get f b 1).trans rfl⟩,?_⟩
    rintro ⟨r,hr⟩
    obtain ⟨s,hs⟩ := dvd
    omega
  · exact ⟨spread f a,(spread_norm f a).trans n₁,⟨f 1,(spread_get f a 1).trans rfl⟩,dvd⟩

private theorem reflection_growth (hd : 5 ≤ d) (u : Vec d) (primitive : ∃ h : Vec d, h ⬝ᵥ u = 1) :
    ∃ (g : Step d) (e k : ℕ) (x : Vec d), g.turn=0 ∧ 1≤k ∧
      g.control *ᵥ u=(2^e:ℤ) • x ∧ (∃ h : Vec d, h ⬝ᵥ x=1) ∧
      x ⬝ᵥ x=(4^k:ℤ)*(u ⬝ᵥ u) := by
  obtain ⟨w,hw,⟨j,hj⟩,hn⟩ := choose_reflector hd u (coordinate_odd_of_primitive u primitive)
  let g : Step d := ⟨reflector w,0,4,reflector_gram w hw⟩
  let q := w ⬝ᵥ u
  have cu (i : Fin d) : (g.control *ᵥ u) i=4*u i - q*w i := congrFun (reflector_apply w u) i
  have norm := gram_pairing g.control g.shift g.gram u u
  change (g.control *ᵥ u) ⬝ᵥ (g.control *ᵥ u) = 16*(u ⬝ᵥ u) at norm
  by_cases even : (2:ℤ) ∣ q
  · obtain ⟨r,hr⟩ := even
    have oddR : Odd r := by
      rw [Int.odd_iff]
      change ¬ (4:ℤ) ∣ q at hn
      omega
    let x : Vec d := fun i => 2*u i-r*w i
    have image : g.control *ᵥ u=(2^1:ℤ) • x := by
      funext i
      rw [cu,hr]
      change 4*u i-2*r*w i=2*(2*u i-r*w i)
      ring
    have oddX : Odd (x j) := by
      change Odd (2*u j-r*w j)
      rw [hj,mul_one,Int.odd_iff]
      rw [Int.odd_iff] at oddR
      omega
    refine ⟨g,1,1,x,rfl,by decide,image,primitive_after_dyadic g u x 1 primitive image ⟨j,oddX⟩,?_⟩
    rw [image,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at norm
    norm_num at norm ⊢
    omega
  · let x := g.control *ᵥ u
    have image : g.control *ᵥ u=(2^0:ℤ) • x := by simp [x]
    have oddX : Odd (x j) := by
      change Odd ((g.control *ᵥ u) j)
      rw [cu,hj,mul_one,Int.odd_iff]
      omega
    exact ⟨g,0,2,x,rfl,by decide,image,primitive_after_dyadic g u x 0 primitive image ⟨j,oddX⟩,norm⟩

private theorem raise_direction (hd : 5 ≤ d) (a b c : ℤ) (u : Vec d)
    (primitive : ∃ h : Vec d, h ⬝ᵥ u = 1) (n : ℕ) :
    ∃ (w : List (Step d)) (x : Vec d) (r s : ℤ) (k : ℕ), n≤k ∧
      paths a b (c • u) w=(r • x,s • x) ∧ (∃ h : Vec d, h ⬝ᵥ x = 1) ∧
      x ⬝ᵥ x=4^k*(u ⬝ᵥ u) := by
  induction n with
  | zero => exact ⟨[],u,c,c,0,by decide,rfl,primitive,by simp⟩
  | succ n ih =>
    obtain ⟨w,x,r,s,k,ge,arr,prim,hn⟩ := ih
    obtain ⟨g,e,l,y,hJ,hl,image,be,hy⟩ := reflection_growth hd x prim
    refine ⟨g::w,y,r*2^e,a^2*(s*2^e),l+k,by omega,?_,be,?_⟩
    · simp only [paths,arr,mulVec_smul,image,hJ,zero_mulVec,smul_zero,Pi.zero_apply,mul_zero,add_zero,smul_smul]
      congr 1
      funext i
      change a^2*((s*2^e)*y i)=a^2*(s*2^e)*y i
      ring
    · rw [hy,hn,pow_add,mul_assoc]

private theorem high_suffices (hd : 5 ≤ d) (a m c : ℤ) (r : ℕ) (u : Vec d)
    (primitive : ∃ h : Vec d, h ⬝ᵥ u = 1) (div : m^2 ∣ (u ⬝ᵥ u)) :
    ∃ w : List (Step d), overlap a (2^r*m) (c • u) w=0 := by
  obtain ⟨l,x,s,t,k,ge,arr,prim,hn⟩ := raise_direction hd a (2^r*m) c u primitive r
  obtain ⟨q,hq⟩ := div
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
  have divx : (2^r*m)^2 ∣ (x ⬝ᵥ x) := by
    refine ⟨4^j*q,?_⟩
    rw [hn,hq,pow_add,mul_pow]
    have powers : ((2:ℤ)^r)^2=4^r := by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl
    rw [powers]
    ring
  obtain ⟨g,hg⟩ := finish_at_direction a (2^r*m) s t (c • u) x l arr divx prim
  exact ⟨g::l,hg⟩

private theorem square_residue (z : ℤ) :
    (Even z ∧ (z*z%8=0 ∨ z*z%8=4)) ∨ (Odd z ∧ z*z%8=1) := by
  have h₁ := Int.emod_nonneg z (by decide : (8:ℤ)≠0)
  have h₂ := Int.emod_lt_of_pos z (by decide : (0:ℤ)<8)
  rw [Int.mul_emod]
  interval_cases hs : z%8 <;> simp only [Int.even_iff, Int.odd_iff] <;> omega

private theorem small_norm (x : Vec d) (bound : d≤4) (parity : ∃ i, Odd (x i)) :
    ¬ ((if d≤3 then 4 else 8):ℤ) ∣ (x ⬝ᵥ x) := by
  interval_cases d
  · obtain ⟨i,_⟩ := parity; exact i.elim0
  · obtain ⟨i,hi⟩ := parity
    rw [Int.odd_iff] at hi
    have h0 := square_residue (x 0)
    simp only [Int.even_iff,Int.odd_iff] at h0
    simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change ¬ (4:ℤ) ∣ x 0*x 0
    rintro ⟨z,hz⟩
    fin_cases i
    · change x 0 % 2=1 at hi
      omega
  · obtain ⟨i,hi⟩ := parity
    rw [Int.odd_iff] at hi
    have h0 := square_residue (x 0)
    have h1 := square_residue (x 1)
    simp only [Int.even_iff,Int.odd_iff] at h0 h1
    simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change ¬ (4:ℤ) ∣ x 0*x 0 + (x 1*x 1)
    rintro ⟨z,hz⟩
    fin_cases i
    · change x 0 % 2=1 at hi
      omega
    · change x 1 % 2=1 at hi
      omega
  · obtain ⟨i,hi⟩ := parity
    rw [Int.odd_iff] at hi
    have h0 := square_residue (x 0)
    have h1 := square_residue (x 1)
    have h2 := square_residue (x 2)
    simp only [Int.even_iff,Int.odd_iff] at h0 h1 h2
    simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change ¬ (4:ℤ) ∣ x 0*x 0 + (x 1*x 1 + (x 2*x 2))
    rintro ⟨z,hz⟩
    fin_cases i
    · change x 0 % 2=1 at hi
      omega
    · change x 1 % 2=1 at hi
      omega
    · change x 2 % 2=1 at hi
      omega
  · obtain ⟨i,hi⟩ := parity
    rw [Int.odd_iff] at hi
    have h0 := square_residue (x 0)
    have h1 := square_residue (x 1)
    have h2 := square_residue (x 2)
    have h3 := square_residue (x 3)
    simp only [Int.even_iff,Int.odd_iff] at h0 h1 h2 h3
    simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change ¬ (8:ℤ) ∣ x 0*x 0 + (x 1*x 1 + (x 2*x 2 + (x 3*x 3)))
    rintro ⟨z,hz⟩
    fin_cases i
    · change x 0 % 2=1 at hi
      omega
    · change x 1 % 2=1 at hi
      omega
    · change x 2 % 2=1 at hi
      omega
    · change x 3 % 2=1 at hi
      omega

/-- The permitted 2-adic exponent below dimension five. -/
def offset (d : ℕ) : ℕ := if d≤3 then 0 else 1

private theorem common_scale (hd : d≤4) (s : ℕ) (x : Vec d)
    (div : (2:ℤ)^(2*s+offset d) ∣ x ⬝ᵥ x) : ∃ y : Vec d, x=(2^s:ℤ) • y := by
  induction s generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ s ih =>
    have fac : (2:ℤ)^(2*(s+1)+offset d)=4*2^(2*s+offset d) := by
      rw [show 2*(s+1)+offset d=2+(2*s+offset d) by omega,pow_add];rfl
    have low : ((if d≤3 then 4 else 8):ℤ) ∣ (2:ℤ)^(2*(s+1)+offset d) := by
      unfold offset
      split <;> rename_i h
      · refine ⟨2^(2*s),?_⟩
        rw [show 2*(s+1)+0=2+2*s by omega,pow_add];ring
      · refine ⟨2^(2*s),?_⟩
        rw [show 2*(s+1)+1=3+2*s by omega,pow_add];ring
    have ev (i : Fin d) : Even (x i) :=
      Int.not_odd_iff_even.mp fun hi => small_norm x hd ⟨i,hi⟩ (low.trans div)
    choose y hy using ev
    have half : x=(2:ℤ) • y := funext fun i => by change x i=2*y i;rw [hy];ring
    obtain ⟨z,hz⟩ := div
    rw [half,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,fac] at hz
    have rem : (2:ℤ)^(2*s+offset d) ∣ y ⬝ᵥ y := ⟨z,by rw [mul_assoc] at hz; omega⟩
    obtain ⟨v,hv⟩ := ih y rem
    exact ⟨v,by rw [half,hv,smul_smul,pow_succ']⟩

private def Exact (h : ℕ) (x : ℤ) := ∃ z : ℤ, Odd z ∧ x=2^h*z

private theorem exact_shift {h : ℕ} {x : ℤ} (hx : Exact h x) (k : ℕ) :
    Exact (k+h) (2^k*x) := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨t,ht,by rw [pow_add,mul_assoc]⟩

private theorem exact_perturb {h : ℕ} {x z : ℤ} (hx : Exact h x) (m : ℤ) (odd : Odd m)
    (hz : (2:ℤ)^(h+1) ∣ z) : Exact h (m*x+z) := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hz
  refine ⟨m*t+2*q,?_,?_⟩
  · exact (odd.mul ht).add_even ⟨q,by ring⟩
  · rw [pow_succ];ring

private theorem exact_vec_scale (hd : d≤4) (h : ℕ) (x : Vec d) (hx : Exact h (x ⬝ᵥ x)) :
    ∃ y : Vec d, x=(2^((h-offset d)/2):ℤ) • y := by
  by_cases ge : offset d≤h
  · apply common_scale hd
    obtain ⟨t,_,ht⟩ := hx
    rw [ht]
    exact (pow_dvd_pow (2:ℤ) (by omega)).trans (dvd_mul_right _ _)
  · simp [Nat.sub_eq_zero_of_le (by omega : h≤offset d)]

private theorem drift_bound (hd : d≤4) (h : ℕ) (b : ℤ)
    (den : (2:ℤ)^(1+offset d) ∣ b)
    (x y : Vec d) (hx : Exact h (x ⬝ᵥ x)) (hy : Exact h (y ⬝ᵥ y)) (j : Mat d) :
    (2:ℤ)^(h+1) ∣ b^2*(x ⬝ᵥ (j *ᵥ y)) ∧
    (2:ℤ)^(h+1) ∣ b^4*((j *ᵥ y) ⬝ᵥ (j *ᵥ y)) := by
  let s := (h-offset d)/2
  obtain ⟨u,hu⟩ := exact_vec_scale hd h x hx
  obtain ⟨v,hv⟩ := exact_vec_scale hd h y hy
  change x=(2^s:ℤ) • u at hu
  change y=(2^s:ℤ) • v at hv
  have off : offset d≤1 := by unfold offset;split <;> decide
  have le : h+1 ≤ (1+offset d)*2+s*2 := by dsimp [s];omega
  have pq (Z : ℤ) : (2:ℤ)^(h+1) ∣ b^2*((2^s)^2*Z) := by
    obtain ⟨k,bk⟩ := den
    rw [bk,mul_pow,←pow_mul,←pow_mul]
    apply (pow_dvd_pow (2:ℤ) le).trans
    refine ⟨k^2*Z,?_⟩
    rw [pow_add];ring
  constructor
  · rw [hu,hv,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    convert pq (u ⬝ᵥ (j *ᵥ v)) using 1
    ring
  · rw [hv,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    convert dvd_mul_of_dvd_right (pq ((j *ᵥ v) ⬝ᵥ (j *ᵥ v))) (b^2) using 1
    ring

private theorem exact_return (hd : d≤4) (h : ℕ) (a b : ℤ) (oa : Odd a)
    (den : (2:ℤ)^(1+offset d) ∣ b) (x y : Vec d) (J : Mat d)
    (xx : Exact h (x ⬝ᵥ x)) (yy : Exact h (y ⬝ᵥ y)) (xy : Exact h (x ⬝ᵥ y)) :
    let z := (a^2:ℤ) • y + (b^2:ℤ) • (J *ᵥ y)
    Exact h (x ⬝ᵥ z) ∧ Exact h (z ⬝ᵥ z) := by
  let t := J *ᵥ y
  have dxy := (drift_bound hd h b den x y xx yy J).1
  obtain ⟨dyy,dtt⟩ := drift_bound hd h b den y y yy yy J
  constructor
  · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact exact_perturb xy (a^2) oa.pow dxy
  · change Exact h ((a^2 • y + b^2 • t) ⬝ᵥ (a^2 • y + b^2 • t))
    have h₁ : (2:ℤ)^(h+1) ∣ 2*a^2*(b^2*(y ⬝ᵥ t)) := dvd_mul_of_dvd_right dyy _
    have h₂ := exact_perturb yy (a^4) oa.pow (dvd_add h₁ dtt)
    convert h₂ using 1
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [dotProduct_comm t y]
    ring

private theorem exact_initial (u : Vec d) (nz : u≠0) : ∃ h, Exact h (u ⬝ᵥ u) := by
  have pos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    (fun h => nz (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨h,q,⟨r,hr⟩,eq⟩ := Nat.exists_eq_two_pow_mul_odd (n:=(u ⬝ᵥ u).toNat) (by omega)
  refine ⟨h,(q:ℤ),⟨(r:ℤ),?_⟩,?_⟩
  · exact_mod_cast hr
  · have cast := congrArg (fun z : ℕ => (z:ℤ)) eq
    push_cast at cast
    simpa [Int.toNat_of_nonneg pos.le] using cast

private theorem low_forbidden (hd : d≤4) (a b : ℤ) (oa : Odd a)
    (den : (2:ℤ)^(1+offset d) ∣ b) (u : Vec d) (nz : u≠0) (w : List (Step d)) :
    overlap a b u w ≠ 0 := by
  have inv (l : List (Step d)) :
      let r := paths a b u l
      ∃ h, Exact h (r.1 ⬝ᵥ r.1) ∧ Exact h (r.2 ⬝ᵥ r.2) ∧ Exact h (r.1 ⬝ᵥ r.2) := by
    induction l with
    | nil =>
      obtain ⟨h,e⟩ := exact_initial u nz
      exact ⟨h,e,e,e⟩
    | cons g l ih =>
      obtain ⟨h,xx,yy,xy⟩ := ih
      let r := paths a b u l
      let x := g.control *ᵥ r.1
      let y := g.control *ᵥ r.2
      have shifts (v z : Vec d) (exist : Exact h (v ⬝ᵥ z)) :
          Exact (g.shift+h) ((g.control *ᵥ v) ⬝ᵥ (g.control *ᵥ z)) := by
        rw [gram_pairing _ _ g.gram]; exact exact_shift exist _
      have sx : Exact (g.shift+h) (x ⬝ᵥ x) := shifts _ _ xx
      have sy : Exact (g.shift+h) (y ⬝ᵥ y) := shifts _ _ yy
      have sxy : Exact (g.shift+h) (x ⬝ᵥ y) := shifts _ _ xy
      obtain ⟨newIJ,newJJ⟩ := exact_return hd _ a b oa den x y g.turn sx sy sxy
      exact ⟨_,sx,newJJ,newIJ⟩
  obtain ⟨h,_,_,q,oq,eq⟩ := inv w
  change (paths a b u w).1 ⬝ᵥ (paths a b u w).2 ≠ 0
  rw [eq]
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by rw [Int.odd_iff] at oq;omega)

private def planarBlocks : Step 4 :=
  ⟨!![1,1,0,0;1,-1,0,0;0,0,1,1;0,0,1,-1],0,1,by decide⟩

private def crossedBlocks : Step 4 :=
  ⟨!![1,0,1,0;1,0,-1,0;0,1,0,1;0,1,0,-1],0,1,by decide⟩

private def hadamard : Step 4 :=
  ⟨!![1,1,1,1;1,-1,1,-1;1,1,-1,-1;1,-1,-1,1],0,2,by decide⟩

private def fourControls : Fin 4 → Step 4 :=
  ![⟨1,0,0,by decide⟩,planarBlocks,crossedBlocks,hadamard]

private def modTwo (C : Mat 4) (u : Fin 4 → ZMod 2) (i : Fin 4) : ZMod 2 :=
  ∑ j, (C i j : ZMod 2)*u j

private theorem four_masks :
    ∀ x : Fin 4 → ZMod 2, (∃ i, x i=1) →
      ∃ r : Fin 4, ∀ j, modTwo (fourControls r).control x j=1 := by decide

private theorem four_suffices (a m c : ℤ) (odd : IsCoprime m 2) (u : Vec 4)
    (prim : ∃ h : Vec 4, h ⬝ᵥ u=1) (div : m^2 ∣ u ⬝ᵥ u) :
    ∃ w : List (Step 4), overlap a (2*m) (c • u) w=0 := by
  obtain ⟨i,hi⟩ := coordinate_odd_of_primitive u prim
  let r : Fin 4 → ZMod 2 := fun j => (u j : ZMod 2)
  have ri : r i=1 := by
    obtain ⟨n,hn⟩ := hi
    change (u i : ZMod 2)=1
    rw [hn]
    push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  obtain ⟨mth,all⟩ := four_masks r ⟨i,ri⟩
  let g := fourControls mth
  let x := g.control *ᵥ u
  have allOdd (j : Fin 4) : Odd (x j) := by
    have eq := all j
    have cast : (x j : ZMod 2)=1 := by
      change (↑(∑ k, g.control j k*u k) : ZMod 2)=1
      push_cast
      exact eq
    have mod : (2:ℤ) ∣ x j-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast;rw [cast];ring)
    rw [Int.odd_iff];omega
  have primX : ∃ h : Vec 4, h ⬝ᵥ x=1 := primitive_after_dyadic g u x 0 prim (by simp [x]) ⟨0,allOdd _⟩
  have sq (j : Fin 4) : (x j*x j)%8=1 := by
    have od := allOdd j
    have shape := square_residue (x j)
    simp only [Int.odd_iff,Int.even_iff] at od shape
    omega
  have fourDiv : (4:ℤ) ∣ x ⬝ᵥ x := by
    have h0 := sq 0;have h1 := sq 1;have h2 := sq 2;have h3 := sq 3
    simp only [dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change (4:ℤ) ∣ x 0*x 0+(x 1*x 1+(x 2*x 2+x 3*x 3))
    omega
  have mDiv : m^2 ∣ x ⬝ᵥ x := by
    change m^2 ∣ (g.control *ᵥ u) ⬝ᵥ (g.control *ᵥ u)
    rw [gram_pairing _ _ g.gram]
    exact dvd_mul_of_dvd_right div _
  have allDiv : (2*m)^2 ∣ x ⬝ᵥ x := by
    rw [mul_pow]
    exact (odd.symm.pow (m:=2) (n:=2)).mul_dvd fourDiv mDiv
  have noTurn : g.turn=0 := by dsimp [g];fin_cases mth <;> rfl
  have arr : paths a (2*m) (c • u) [g]=(c • x,(a^2*c) • x) := by
    simp only [paths,mulVec_smul,noTurn,zero_mulVec,smul_zero,Pi.zero_apply,mul_zero,add_zero]
    congr 1
    funext j
    change a^2*(c*x j)=(a^2*c)*x j
    ring
  obtain ⟨j,hj⟩ := finish_at_direction a (2*m) c (a^2*c) (c • u) x [g] arr allDiv primX
  exact ⟨j::[g],hj⟩

/-- Exact zero-overlap criterion for a reduced integer calibration with denominator
2^r m, where m is odd. A Bézout vector identifies the primitive integer direction u. -/
theorem zero_overlap_dimension_iff (a m : ℤ) (r : ℕ) (odd : IsCoprime m 2)
    (cop : IsCoprime (2^r*m) a) (c : ℤ) (hc : c ≠ 0) (u : Vec d)
    (primitive : ∃ h : Vec d, h ⬝ᵥ u=1) :
    (∃ w : List (Step d), overlap a (2^r*m) (c • u) w=0) ↔
      m^2 ∣ (u ⬝ᵥ u) ∧ (5≤d ∨ r≤offset d) := by
  have mb : m ∣ (2:ℤ)^r*m := dvd_mul_left _ _
  have mCop : IsCoprime m a := cop.of_isCoprime_of_dvd_left mb
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨odd_part_necessary a _ m c mCop odd mb hc u primitive w hw,?_⟩
    by_contra! bad
    obtain ⟨small,large⟩ := bad
    have nz : c • u≠0 := by
      intro hzero
      obtain ⟨h,hh⟩ := primitive
      have z := congrArg (fun x : Vec d => h ⬝ᵥ x) hzero
      change h ⬝ᵥ (c • u)=h ⬝ᵥ 0 at z
      rw [dotProduct_smul,hh,smul_eq_mul,mul_one,dotProduct_zero] at z
      exact hc z
    have qr : (2:ℤ)^(1+offset d) ∣ (2:ℤ)^r*m :=
      (pow_dvd_pow (2:ℤ) (by omega)).trans (dvd_mul_right _ m)
    have two : (2:ℤ) ∣ (2:ℤ)^r*m :=
      (show (2:ℤ) ∣ 2^(1+offset d) from by rw [pow_add,pow_one];exact dvd_mul_right _ _).trans qr
    have aOdd : Odd a := by
      rw [Int.odd_iff]
      obtain ⟨p,q,eq⟩ := cop.of_isCoprime_of_dvd_left two
      by_contra e
      obtain ⟨t,ht⟩ : (2:ℤ) ∣ a := by omega
      rw [ht] at eq
      have : 2*(p+q*t)=1 := by linear_combination eq
      omega
    exact low_forbidden (by omega) _ _ aOdd qr _ nz w hw
  · rintro ⟨div,bound⟩
    rcases bound with big|small
    · exact high_suffices big _ _ _ _ _ primitive div
    · by_cases zero : r=0
      · subst r
        simp only [pow_zero,one_mul] at *
        exact (zero_overlap_iff a m mCop odd c hc u primitive).mpr div
      · by_cases big : 5≤d
        · exact high_suffices big _ _ _ _ _ primitive div
        · have four : d=4 := by unfold offset at small;split at small <;> omega
          have one : r=1 := by unfold offset at small;split at small <;> omega
          subst d;subst r
          exact four_suffices a m c odd u primitive div

end D5.S3.Quantum.Dynamics.DyadicEchoDimensions
