/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronBitBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronBitBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For six binary fractions of component magnitude at most 2^b the three integer sign tests have magnitude below 2^(18b+8). The finite products and polynomial expressions have input-independent arithmetic operation counts. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronDecision

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronBitBounds
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronGram KleinOctantSATTetrahedronDecision

theorem cleared_bound (n : Lengths ℤ) (d : Fin 6 → ℕ) (b : ℕ)
    (hn : ∀ k, |n k|≤(2:ℤ)^b) (hd : ∀ k, d k≤2^b) (k : Fin 6) :
    |numerator n d k|≤(2:ℤ)^(6*b) := by
  let s := Finset.univ.erase k
  have sz : s.card=5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]; rfl
  have h : (∏ j ∈ s, (d j:ℤ)) ≤ ((2:ℤ)^b)^5 := by
    simpa only [Finset.prod_const,sz] using Finset.prod_le_prod₀ (f:=fun j => (d j:ℤ)) (s:=s) (g:=fun _ => (2:ℤ)^b)
      (fun j _ => Int.natCast_nonneg _) (fun j _ => by exact_mod_cast hd j)
  have nn : 0≤∏ j ∈ s, (d j:ℤ) := Finset.prod_nonneg (fun j _ => Int.natCast_nonneg _)
  change |n k * ∏ j ∈ s, (d j:ℤ)|≤_
  rw [abs_mul,abs_of_nonneg nn]
  apply (mul_le_mul (hn k) h nn (by positivity)).trans
  apply le_of_eq
  rw [←pow_succ',←pow_mul,Nat.mul_comm b 6]

private theorem matrix_bound {L : Lengths ℤ} {B : ℤ} (hn : ∀ k, |L k|≤B) (i j : Fin 3) :
    |doubled L i j|≤3*B := by
  have pos := (abs_nonneg (L 0)).trans (hn 0)
  have diag (k : Fin 6) : |2*L k|≤3*B := by
    rw [abs_mul]
    norm_num
    linarith [hn k]
  have off (k l t : Fin 6) : |L k+L l-L t|≤3*B := by
    rw [sub_eq_add_neg]
    exact (abs_add_le ..).trans (by rw [abs_neg]; linarith [abs_add_le (L k) (L l),hn k,hn l,hn t])
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact off 0 1 3
  · exact off 0 2 4
  · exact off 0 1 3
  · exact diag 1
  · exact off 1 2 5
  · exact off 0 2 4
  · exact off 1 2 5
  · exact diag 2

private theorem tests_bound (M : Mat ℤ) (B : ℤ) (h : ∀ i j, |M i j|≤B) :
    |first M|≤3*B ∧ |second M|≤6*B^2 ∧ |third M|≤6*B^3 := by
  have nn := (abs_nonneg _).trans (h 0 0)
  have one i j := abs_le.mp (h i j)
  have two (a b c d : Fin 3) : _ := abs_le.mp (show |M a b*M c d|≤B^2 by
    rw [abs_mul,pow_two]
    exact mul_le_mul (h _ _) (h _ _) (abs_nonneg _) nn)
  have three (a b c d e f : Fin 3) : _ := abs_le.mp (show |M a b*M c d*M e f|≤B^3 by
    rw [abs_mul,pow_succ]
    exact mul_le_mul (abs_le.mpr (two ..)) (h _ _) (abs_nonneg _) (sq_nonneg _))
  unfold first second third
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [(one 0 0).1,(one 1 1).1,(one 2 2).1]
  · linarith [(one 0 0).2,(one 1 1).2,(one 2 2).2]
  all_goals first
    | linarith [two 0 0 1 1,two 0 1 1 0,two 0 0 2 2,two 0 2 2 0,two 1 1 2 2,two 1 2 2 1]
    | linarith [three 0 0 1 1 2 2,three 0 1 1 2 2 0,three 0 2 1 0 2 1,
        three 0 0 1 2 2 1,three 0 1 1 0 2 2,three 0 2 1 1 2 0]

theorem sign_bits (n : Lengths ℤ) (d : Fin 6 → ℕ) (b : ℕ)
    (hn : ∀ k, |n k|≤(2:ℤ)^b) (hd : ∀ k, d k≤2^b) :
    let M := doubled (numerator n d)
    let cap := (2:ℤ)^(18*b+8)
    |first M|<cap ∧ |second M|<cap ∧ |third M|<cap := by
  let B := (2:ℤ)^(6*b)
  have h := tests_bound _ (3*B) (matrix_bound (cleared_bound n d b hn hd))
  have pos : 1≤B := one_le_pow₀ (by decide)
  have bb : B≤B^2 := by nlinarith [mul_le_mul_of_nonneg_left pos (zero_le_one.trans pos)]
  have bbb : B^2≤B^3 := by nlinarith [mul_le_mul_of_nonneg_left pos (sq_nonneg B)]
  have eq : (2:ℤ)^(18*b+8)=256*B^3 := by
    dsimp only [B]
    rw [←pow_mul,pow_add,show 6*b*3=18*b by omega]
    ring
  dsimp only
  rw [eq]
  obtain ⟨a,c,e⟩ := h
  constructor
  · nlinarith
  constructor <;> nlinarith


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronBitBounds
