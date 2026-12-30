/- GID: D5/S3/Combinatorics/Probability/CategoricalStrictGridRounding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalStrictGridRounding
   mirror-E: none(waiver:arbitrary-strict-box-eventual-grid)
   anchors: []
   utility: none
   digest: Exact strict lattice-box integer grids at every sufficiently large scale via unimodular split rounding. -/
import D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalStrictGridRounding
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel

/-- Every actual strict real box in a surjective integral lattice has a
strict integer witness at every sufficiently large scale. Round only
the free unimodular kernel coordinates; the prescribed target remains
exact at all scales. -/
theorem strict_box_eventual_integer_grid {r k : ℕ}
    (D : Matrix (Fin r) (Coord r k) ℤ) (hD : Function.Surjective D.mulVec)
    (y : Fin r→ℤ) (cap : Coord r k→ℤ) (x : Coord r k→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hstrict : ∀ i,0<x i ∧ x i<(cap i:ℝ)) :
    ∃ N : ℕ,0<N ∧ ∀ m : ℕ,N≤m→
      ∃ z : Coord r k→ℤ,(∀ i,0<z i ∧ z i<(m:ℤ)*cap i) ∧ D *ᵥ z=(m:ℤ) • y := by
  classical
  obtain ⟨U,S,hUS,hSU,hDU⟩ := own_lattice_split_matrix D hD
  let UR := U.map (Int.castRingHom ℝ)
  let SR := S.map (Int.castRingHom ℝ)
  let DR := D.map (Int.castRingHom ℝ)
  let LR := (leftProjection : Matrix (Fin r) (Coord r k) ℤ).map (Int.castRingHom ℝ)
  have hUSR : UR*SR=1 := by
    rw [←Matrix.map_mul,hUS]
    simp [UR,SR,Matrix.map_one]
  have hDUR : DR*UR=LR := by rw [←Matrix.map_mul,hDU]
  let v := SR *ᵥ x
  have hUV : UR *ᵥ v=x := by rw [mulVec_mulVec,hUSR,one_mulVec]
  have hLV : LR *ᵥ v=(fun i=>(y i:ℝ)) := by
    rw [←hDUR,←mulVec_mulVec,hUV]
    exact hx
  have hY (i : Fin r) : v (Sum.inl i)=(y i:ℝ) := by
    have H := congrFun hLV i
    simpa [LR,leftProjection,mulVec,dotProduct,Fintype.sum_sum_type] using H
  let C : Coord r k→ℝ := fun i=>∑ j,|UR i j|
  let ε : Coord r k→ℝ := fun i=>min (x i) ((cap i:ℝ)-x i)
  have hC (i : Coord r k) : 0≤C i := Finset.sum_nonneg (fun j _=>abs_nonneg _)
  have hε (i : Coord r k) : 0<ε i := lt_min ((hstrict i).1) (sub_pos.mpr (hstrict i).2)
  let B := ∑ i,(C i+1)/ε i
  have hB : 0≤B := Finset.sum_nonneg (fun i _=>div_nonneg (by have H:=hC i; linarith) (hε i).le)
  obtain ⟨N,hN⟩ := exists_nat_gt (B+1)
  have hN₀ : 0<N := by exact_mod_cast (show (0:ℝ)<N by linarith)
  refine ⟨N,hN₀,fun m hm=>?_⟩
  have hmR : (N:ℝ)≤m := by exact_mod_cast hm
  have hM (i : Coord r k) : C i<(m:ℝ)*ε i := by
    have H : (C i+1)/ε i≤B := Finset.single_le_sum (f:=fun j=>(C j+1)/ε j)
      (fun j _=>div_nonneg (by have H:=hC j; linarith) (hε j).le) (Finset.mem_univ i)
    have H' : (C i+1)/ε i<(m:ℝ) := by linarith
    have HH := (div_lt_iff₀ (hε i)).mp H'
    linarith
  let w : Coord r k→ℤ := Sum.elim (fun i=>(m:ℤ)*y i) (fun j=>⌊(m:ℝ)*v (Sum.inr j)⌋)
  let z := U *ᵥ w
  have he : D *ᵥ z=(m:ℤ) • y := by
    rw [mulVec_mulVec,hDU]
    funext i
    simp [leftProjection,mulVec,dotProduct,Fintype.sum_sum_type,w]
  let wr : Coord r k→ℝ := fun i=>(w i:ℝ)
  let err := wr-(m:ℝ) • v
  have hErr (j : Coord r k) : |err j|≤1 := by
    cases j with
    | inl i=>simp [err,wr,w,hY]
    | inr i=>
      change |(⌊(m:ℝ)*v (Sum.inr i)⌋:ℝ)-(m:ℝ)*v (Sum.inr i)|≤1
      have h₁:=Int.floor_le ((m:ℝ)*v (Sum.inr i))
      have h₂:=Int.lt_floor_add_one ((m:ℝ)*v (Sum.inr i))
      rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith
  have hBnd (i : Coord r k) : |(UR *ᵥ err) i|≤C i := by
    change |∑ j,UR i j*err j|≤∑ j,|UR i j|
    calc
      _ ≤ ∑ j,|UR i j*err j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _=>by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hErr j))
  have hZR : UR *ᵥ wr=(fun i=>(z i:ℝ)) := by
    funext i
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) U w i).symm
  have hE : UR *ᵥ err=(fun i=>(z i:ℝ))-(m:ℝ) • x := by
    rw [mulVec_sub,mulVec_smul,hUV,hZR]
  refine ⟨z,fun i=>?_,he⟩
  have H := hBnd i
  rw [hE] at H
  change |(z i:ℝ)-(m:ℝ)*x i|≤C i at H
  have hLo : (0:ℝ)<z i := by
    have hmε := hM i
    have Hε : ε i≤x i := min_le_left _ _
    have hm₀ : (0:ℝ)≤m := by positivity
    have HH := mul_le_mul_of_nonneg_left Hε hm₀
    linarith [(abs_le.mp H).1]
  have hHi : (z i:ℝ)<(m:ℝ)*(cap i:ℝ) := by
    have hmε := hM i
    have Hε : ε i≤(cap i:ℝ)-x i := min_le_right _ _
    have hm₀ : (0:ℝ)≤m := by positivity
    have HH := mul_le_mul_of_nonneg_left Hε hm₀
    rw [mul_sub] at HH
    linarith [(abs_le.mp H).2]
  exact ⟨by exact_mod_cast hLo,by exact_mod_cast hHi⟩

/-- No particular indexing or prescribed nullity is needed for the
strict integer-grid existence theorem. -/
theorem strict_box_eventual_grid_arbitrary {I : Type*} [Fintype I] {r : ℕ}
    (D : Matrix (Fin r) I ℤ) (hD : Function.Surjective D.mulVec)
    (y : Fin r→ℤ) (cap : I→ℤ) (x : I→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hstrict : ∀ i,0<x i ∧ x i<(cap i:ℝ)) :
    ∃ N : ℕ,0<N ∧ ∀ m : ℕ,N≤m→
      ∃ z : I→ℤ,(∀ i,0<z i ∧ z i<(m:ℤ)*cap i) ∧ D *ᵥ z=(m:ℤ) • y := by
  classical
  let k := Module.finrank ℤ D.mulVecLin.ker
  have hCard : Fintype.card I=r+k := by
    have H := D.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hD,finrank_top,Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card] at H
    exact H.symm
  let e : Coord r k≃I := Fintype.equivOfCardEq (by simpa using hCard.symm)
  let A : Matrix (Fin r) (Coord r k) ℤ := Matrix.of (fun i j=>D i (e j))
  have hA : Function.Surjective A.mulVec := by
    intro b; obtain ⟨z,hz⟩:=hD b; refine ⟨z∘e,?_⟩
    funext i; rw [←congrFun hz i]; exact e.sum_comp (fun j=>D i j*z j)
  have hX : A.map (Int.castRingHom ℝ) *ᵥ (x∘e)=(fun i=>(y i:ℝ)) := by
    funext i
    rw [←congrFun hx i]
    exact e.sum_comp (fun j=>(D i j:ℝ)*x j)
  obtain ⟨N,hN,H⟩ := strict_box_eventual_integer_grid A hA y (cap∘e) (x∘e) hX (fun i=>hstrict (e i))
  refine ⟨N,hN,fun m hm=>?_⟩
  obtain ⟨z,hz,h⟩:=H m hm
  refine ⟨z∘e.symm,fun i=>by simpa using hz (e.symm i),?_⟩
  funext i
  rw [←congrFun h i]
  have H' := e.sum_comp (fun j=>D i j*z (e.symm j))
  simpa [A,mulVec,dotProduct] using H'.symm

#print axioms strict_box_eventual_integer_grid
#print axioms strict_box_eventual_grid_arbitrary
end D5.S3.Combinatorics.Probability.CategoricalStrictGridRounding
