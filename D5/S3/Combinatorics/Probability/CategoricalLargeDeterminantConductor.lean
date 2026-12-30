/- GID: D5/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalLargeDeterminantConductor
   mirror-E: none(waiver:large-determinant-repeated-facet-descent)
   anchors: []
   utility: none
   digest: Complete all-dimension large determinant stripe conductor by genuine nonredundant primitive facet descent. -/
import D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {I : Type*} {k : ℕ}

/-- A particular literal stripe is satisfied weakly. -/
def RowWeak (g : I→Fin k→ℤ) (l : I→ℤ) (x : Fin k→ℝ) (i : I) : Prop :=
  (l i:ℝ)≤rowFunctional g i x ∧ rowFunctional g i x≤(l i:ℝ)+1

/-- A particular literal nonconstant stripe is satisfied strictly. -/
def RowStrict (g : I→Fin k→ℤ) (l : I→ℤ) (x : Fin k→ℝ) (i : I) : Prop :=
  (l i:ℝ)<rowFunctional g i x ∧ rowFunctional g i x<(l i:ℝ)+1

/-- A finite irredundant subpresentation by entire literal row stripes exists.
Every retained row has an explicit witness outside that row but inside all the
other retained rows. No primitive condition is imposed on discarded rows. -/
theorem minimal_stripe_rows [Fintype I] [DecidableEq I] (g : I→Fin k→ℤ) (l : I→ℤ) :
    ∃ S : Finset I, (∀ x, RealStripe g l x ↔ ∀ i∈S, RowWeak g l x i) ∧
      ∀ i∈S, ∃ y, (∀ j∈S.erase i, RowWeak g l y j) ∧ ¬RowWeak g l y i := by
  classical
  let P := fun n : ℕ => ∃ S : Finset I, S.card=n ∧
    (∀ x, RealStripe g l x ↔ ∀ i∈S, RowWeak g l x i)
  have hP : ∃ n, P n := by
    refine ⟨Finset.univ.card,Finset.univ,rfl,fun x => ?_⟩
    simp [RealStripe,RowWeak,rowFunctional]
  obtain ⟨S,hcard,hEq⟩ := Nat.find_spec hP
  refine ⟨S,hEq,?_⟩
  intro i hi
  by_contra! hbad
  have hErase : ∀ x, RealStripe g l x ↔ ∀ j∈S.erase i, RowWeak g l x j := by
    intro x
    constructor
    · intro hx j hj
      exact (hEq x).1 hx j (Finset.mem_of_mem_erase hj)
    · intro hx
      apply (hEq x).2
      intro j hj
      by_cases hji : j=i
      · subst j; exact hbad x hx
      · exact hx j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  have hP' : P (S.erase i).card := ⟨S.erase i,rfl,hErase⟩
  have hmin := Nat.find_min' hP hP'
  have hlt := Finset.card_erase_lt_of_mem hi
  omega

/-- A retained nonredundant stripe is not a constant zero row, since a feasible
constant row is automatically satisfied everywhere. -/
theorem nonredundant_row_nonzero (g : I→Fin k→ℤ) (l : I→ℤ) (x : Fin k→ℝ)
    (hx : RealStripe g l x) (i : I) (y : Fin k→ℝ) (hy : ¬RowWeak g l y i) :
    g i≠0 := by
  intro hzero
  apply hy
  have H := hx i
  unfold RowWeak rowFunctional
  simp [hzero] at H ⊢
  exact H

private theorem bad_row_crosses_endpoint (a c : ℝ) (L : ℤ)
    (hx : (L:ℝ)<a ∧ a<(L:ℝ)+1)
    (hy : ¬((L:ℝ)≤c ∧ c≤(L:ℝ)+1)) :
    ∃ b : ℤ, (b=L ∨ b=L+1) ∧ ∃ t : ℝ,
      0<t ∧ t<1 ∧ (1-t)*a+t*c=(b:ℝ) := by
  by_cases hlow : c<(L:ℝ)
  · let t := (a-(L:ℝ))/(a-c)
    have hd : 0<a-c := by linarith [hx.1]
    refine ⟨L,Or.inl rfl,t,div_pos (by linarith [hx.1]) hd,(div_lt_one hd).mpr (by linarith),?_⟩
    dsimp [t]
    calc
      _ = a-(a-(L:ℝ))/(a-c)*(a-c) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd.ne']; ring
  · have hhigh : (L:ℝ)+1<c := by
      by_contra! H; exact hy ⟨le_of_not_gt hlow,H⟩
    let t := ((L:ℝ)+1-a)/(c-a)
    have hd : 0<c-a := by linarith [hx.2]
    refine ⟨L+1,Or.inr rfl,t,div_pos (by linarith [hx.2]) hd,(div_lt_one hd).mpr (by linarith),?_⟩
    dsimp [t]
    push_cast
    calc
      _ = a+((L:ℝ)+1-a)/(c-a)*(c-a) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd.ne']; ring

/-- Each nonredundant literal row supports a genuine relative-open facet.
Interpolate a strict interior point with a witness violating only that row;
all other retained nonconstant rows stay strictly feasible. Their open
neighborhood and the selected endpoint equation certify the full carrier. -/
theorem nonredundant_row_relative_facet [Fintype I] [DecidableEq I] (g : I→Fin k→ℤ) (l : I→ℤ)
    (S : Finset I) (hEq : ∀ x, RealStripe g l x ↔ ∀ i∈S, RowWeak g l x i)
    (hnonzero : ∀ i∈S,g i≠0) (x : Fin k→ℝ) (hx : StrictStripe g l x)
    (pivot : I) (hp : pivot∈S) (y : Fin k→ℝ)
    (hy : ∀ j∈S.erase pivot, RowWeak g l y j) (hbad : ¬RowWeak g l y pivot) :
    ∃ b : ℤ, (b=l pivot ∨ b=l pivot+1) ∧ ∃ v : Fin k→ℝ,
      rowFunctional g pivot v=(b:ℝ) ∧ ∃ O : Set (Fin k→ℝ),
      IsOpen O ∧ v∈O ∧ ∀ z∈O,rowFunctional g pivot z=(b:ℝ)→RealStripe g l z := by
  classical
  obtain ⟨b,hb,t,ht,ht1,hcross⟩ := bad_row_crosses_endpoint
    (rowFunctional g pivot x) (rowFunctional g pivot y) (l pivot)
    (hx.2 pivot (hnonzero pivot hp)) hbad
  let v := (1-t) • x+t • y
  have hv : rowFunctional g pivot v=(b:ℝ) := by
    unfold v; rw [map_add,map_smul,map_smul]; exact hcross
  have hvStrict : ∀ j∈S.erase pivot, RowStrict g l v j := by
    intro j hj
    have Hx := hx.2 j (hnonzero j (Finset.mem_of_mem_erase hj))
    have Hy := hy j hj
    unfold RowStrict v
    rw [map_add,map_smul,map_smul]
    simp only [smul_eq_mul]
    constructor
    · calc
        (l j:ℝ) = (1-t)*(l j:ℝ)+t*(l j:ℝ) := by ring
        _ < _ := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left Hx.1 (by linarith)) (mul_le_mul_of_nonneg_left Hy.1 ht.le)
    · calc
        _ < (1-t)*((l j:ℝ)+1)+t*((l j:ℝ)+1) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left Hx.2 (by linarith))
            (mul_le_mul_of_nonneg_left Hy.2 ht.le)
        _ = _ := by ring
  let O : Set (Fin k→ℝ) := ⋂ j : (S.erase pivot : Finset I),{z | RowStrict g l z j.1}
  have hO : IsOpen O := isOpen_iInter_of_finite fun j => by
    unfold RowStrict
    have H : Continuous (rowFunctional g j.1) := (rowFunctional g j.1).continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const H).inter (isOpen_lt H continuous_const)
  have hvO : v∈O := mem_iInter.mpr fun j => hvStrict j.1 j.2
  refine ⟨b,hb,v,hv,O,hO,hvO,?_⟩
  intro z hz hzrow
  apply (hEq z).2
  intro i hi
  by_cases h : i=pivot
  · subst i
    unfold RowWeak
    rw [hzrow]
    rcases hb with rfl | rfl <;> push_cast <;> constructor <;> linarith
  · let j : (S.erase pivot : Finset I) := ⟨i,Finset.mem_erase.mpr ⟨h,hi⟩⟩
    have H : RowStrict g l z i := mem_iInter.mp hz j
    exact ⟨H.1.le,H.2.le⟩

/-- Nonzero, nonprimitive rows have an integral common factor of absolute
value at least two. The factor is the gcd of their absolute coordinates. -/
theorem nonprimitive_row_factor (r : Fin (k+1)→ℤ) (hr : r≠0) (hp : ¬PrimitiveRow r) :
    ∃ c : ℤ, 2≤c.natAbs ∧ ∃ u : Fin (k+1)→ℤ, ∀ j,r j=c*u j := by
  classical
  let c := Nat.setGcd (Set.range (fun i => (r i).natAbs))
  have hdiv : ∀ i,c ∣ (r i).natAbs := fun i => Nat.setGcd_dvd_of_mem ⟨i,rfl⟩
  have h0 : c≠0 := by
    intro hz
    apply hr
    funext j
    have H := hdiv j
    rw [hz,zero_dvd_iff] at H
    exact Int.natAbs_eq_zero.mp H
  have h1 : c≠1 := hp
  have h2 : 2≤c := by omega
  have H : ∀ i, ∃ u : ℤ, r i=(c:ℤ)*u := fun i => (Int.natCast_dvd.mpr (hdiv i))
  choose u hu using H
  exact ⟨c,by simpa using h2,u,hu⟩

/-- Geometric dichotomy: a genuine relative-open primitive facet exists, or
a full independent panel of nonprimitive retained rows forces 2^dimension
not to exceed the intrinsic full-minor cap. Redundant rows are never counted
as facets; alternate primitive rows outside the retained presentation are harmless. -/
theorem primitive_facet_or_terminal_dimension [Fintype I]
    (g : I→Fin (k+1)→ℤ) (l : I→ℤ) (D : ℕ)
    (hspan : ∀ v : Fin (k+1)→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin (k+1)→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det.natAbs≤D)
    (x : Fin (k+1)→ℝ) (hx : StrictStripe g l x) :
    (∃ pivot : I, PrimitiveRow (g pivot) ∧ ∃ b : ℤ, ∃ v : Fin (k+1)→ℝ,
      rowFunctional g pivot v=(b:ℝ) ∧ ∃ O : Set (Fin (k+1)→ℝ),
      IsOpen O ∧ v∈O ∧ ∀ z∈O,rowFunctional g pivot z=(b:ℝ)→RealStripe g l z)
      ∨ 2^(k+1)≤D := by
  classical
  obtain ⟨S,hEq,hmin⟩ := minimal_stripe_rows g l
  have hNZ : ∀ i∈S,g i≠0 := by
    intro i hi
    obtain ⟨y,_,hy⟩ := hmin i hi
    exact nonredundant_row_nonzero g l x hx.1 i y hy
  by_cases H : ∃ i∈S, PrimitiveRow (g i)
  · obtain ⟨i,hi,hprim⟩ := H
    obtain ⟨y,hy,hbad⟩ := hmin i hi
    obtain ⟨b,_,v,hv,O,hO,hvO,hr⟩ :=
      nonredundant_row_relative_facet g l S hEq hNZ x hx i hi y hy hbad
    exact Or.inl ⟨i,hprim,b,v,hv,O,hO,hvO,hr⟩
  · right
    let gS : S→Fin (k+1)→ℤ := fun i => g i.1
    let lS : S→ℤ := fun i => l i.1
    have heq : stripeSet gS lS=stripeSet g l := by
      ext z
      constructor
      · intro hz
        exact (hEq z).2 (fun i hi => hz ⟨i,hi⟩)
      · intro hz i
        exact hz i.1
    have hC := stripeSet_compact_of_intrinsic_rows g l hspan
    obtain ⟨v,hv⟩ := hC.extremePoints_nonempty ⟨x,hx.1⟩
    have hvS : v∈(stripeSet gS lS).extremePoints ℝ := by rwa [heq]
    obtain ⟨f,b,hdet,hsol⟩ := extreme_full_active_panel gS lS v hvS
    have hFactors : ∀ i : Fin (k+1), ∃ c : ℤ, 2≤c.natAbs ∧ ∃ u : Fin (k+1)→ℤ,
        ∀ j,g (f i).1 j=c*u j := fun i =>
      nonprimitive_row_factor (g (f i).1) (hNZ (f i).1 (f i).2)
        (fun h => H ⟨(f i).1,(f i).2,h⟩)
    choose c hc u hu using hFactors
    let A : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := Matrix.of (fun i j => g (f i).1 j)
    let B : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := Matrix.of u
    have hA : A=Matrix.of (fun i j => c i*B i j) := by
      ext i j
      exact hu i j
    have hB : B.det≠0 := by
      intro hzero
      apply hdet
      change A.det=0
      rw [hA,det_mul_column,hzero,mul_zero]
    exact terminal_nonprimitive_dimension_bound B c D hc hB (by
      rw [← hA]; exact hD (fun i => (f i).1))

private theorem twice_dim_plus_two_le_pow (n : ℕ) (hn : 3≤n) : 2*n+2≤2^n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 3+(a+1)=3+a+1 by omega,pow_succ]
    omega

private theorem terminal_dimension_threshold (n D : ℕ) (hD : 6≤D) (hpow : 2^n≤D) :
    2*max (2:ℤ) (n:ℤ)+2≤(D:ℤ) := by
  by_cases h : n≤2
  · rw [max_eq_left (by exact_mod_cast h)]
    exact_mod_cast hD
  · have H := (twice_dim_plus_two_le_pow n (by omega)).trans hpow
    rw [max_eq_right (by exact_mod_cast (show 2≤n by omega))]
    exact_mod_cast H

/-- The all-dimension large determinant conductor: repeatedly descend through
a genuine primitive relative facet whenever the terminal inequality does not
already hold. The finite geometric dichotomy supplies the next face, and
strictness, intrinsic row generation, and the same minor bound survive. -/
theorem large_determinant_all_dimension_stripe [Fintype I]
    (n D : ℕ) (hD6 : 6≤D) (m : ℤ) (hm : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∀ (g : I→Fin n→ℤ) (l : I→ℤ),
      (∀ v : Fin n→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j) →
      (∀ f : Fin n→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin n) (Fin n) ℤ).det.natAbs≤D) →
      ∀ x : Fin n→ℝ, StrictStripe g l x → ∃ q : Fin n→ℤ, StripeGrid g l m q := by
  induction n with
  | zero =>
    intro g l hspan hD x hx
    have hm0 : 0≤m := by
      have hnon : 0≤((D:ℤ)-1)*((D:ℤ)-2) := mul_nonneg (by omega) (by omega)
      exact hnon.trans hm
    exact zero_dimension_stripe_grid g l x hx.1 m hm0
  | succ k ih =>
    intro g l hspan hD x hx
    let j₀ : ℤ := max 2 (k+1:ℕ)
    by_cases hdim : 2*j₀+2≤(D:ℤ)
    · exact large_determinant_terminal_stripe g l D hspan hD x hx j₀ m
        (le_max_left _ _) (le_max_right _ _) hdim hm
    · rcases primitive_facet_or_terminal_dimension g l D hspan hD x hx with H | H
      · obtain ⟨i,hi,b,v,hv,O,hO,hvO,hrel⟩ := H
        obtain ⟨T,hspan',hD',⟨x',hx'⟩,hLift⟩ :=
          primitive_relative_facet_descent g l D hspan hD i hi b v hv O hO hvO hrel
        obtain ⟨q,hq⟩ := ih (projected g T) (restrictedLower g T l b) hspan' hD' x' hx'
        exact ⟨liftGrid T m b q,hLift m q hq⟩
      · exact False.elim (hdim (terminal_dimension_threshold (k+1) D hD6 H))

/-- Actual capped categorical marginal table for every dimension at the
large intrinsic determinant conductor. The literal signed target, verified
kernel chart and strict stripe-contained-in-box certificate are explicit. -/
theorem actual_capped_marginal_all_dimension_stripe [Fintype I] {C : Type*}
    {A : C→Type*} [∀ c, DecidableEq (A c)] (lab : ∀ c, I→A c)
    (g : I→Fin k→ℤ) (z₀ l U : I→ℤ) (D : ℕ) (hD6 : 6≤D)
    (hspan : ∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (hlo : ∀ i, 0≤z₀ i+l i) (hhi : ∀ i, z₀ i+l i+1≤U i)
    (hker : ∀ c a v, marginal (lab c) (fun i => g i a) v=0)
    (x : Fin k→ℝ) (hx : StrictStripe g l x) (m : ℤ)
    (hm : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∃ z : I→ℤ, (∀ i, 0≤z i ∧ z i≤m*U i) ∧
      ∀ c v, marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨q,hq⟩ := large_determinant_all_dimension_stripe k D hD6 m hm g l hspan hD x hx
  have hm0 : 0≤m := by
    have H : 0≤((D:ℤ)-1)*((D:ℤ)-2) := mul_nonneg (by omega) (by omega)
    exact H.trans hm
  refine ⟨actualGridTable g z₀ m q,?_,?_⟩
  · intro i
    have H := hq i
    unfold actualGridTable
    constructor
    · nlinarith [mul_nonneg hm0 (hlo i),H.1]
    · nlinarith [mul_le_mul_of_nonneg_left (hhi i) hm0,H.2]
  · intro c v
    exact actualGridTable_marginal (lab c) g z₀ m q v (fun a => hker c a v)

#print axioms minimal_stripe_rows
#print axioms nonredundant_row_relative_facet
#print axioms nonprimitive_row_factor
#print axioms primitive_facet_or_terminal_dimension
#print axioms large_determinant_all_dimension_stripe
#print axioms actual_capped_marginal_all_dimension_stripe
end D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor
