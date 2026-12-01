/- GID: D5/S3/LinearAlgebra/Matrix/TransportTableSigns
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/TransportTableSigns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify squared orthogonal transport tables and decide simultaneous two-height mounting. -/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

namespace D5.S3.LinearAlgebra.Matrix.TransportTableSigns
open _root_.Matrix
abbrev Table := _root_.Matrix (Fin 3) (Fin 3) ℝ

/-- A possible sign of a mounted coordinate axis. -/
def IsSign (x : ℝ) : Prop := x=1 ∨ x= -1

private theorem sign_mul {x y : ℝ} (hx : IsSign x) (hy : IsSign y) : IsSign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [IsSign]

private theorem sign_sq {s : ℝ} (hs : IsSign s) : s^2=1 := by rcases hs with rfl|rfl <;> norm_num

private theorem sign_of_sq {x y : ℝ} (h : y^2=x^2) : y=x ∨ y= -x := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private theorem row_sum {A : Table} (hA : A∈orthogonalGroup (Fin 3) ℝ) {i j : Fin 3} (ij : i≠j) :
    A i 0*A j 0+A i 1*A j 1+A i 2*A j 2 = 0 := by
  have h := congrArg (fun M : Table => M i j) ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA)
  simpa [Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,ij] using h

/-- A zero-sum real triple is determined up to sign by its three magnitudes. -/
private theorem signed_triple (x y : Fin 3 → ℝ) (hx : x 0+x 1+x 2=0) (hy : y 0+y 1+y 2=0)
    (sq : ∀ k, (y k)^2=(x k)^2) : ∃ s : ℝ, IsSign s ∧ ∀ k, y k=s*x k := by
  have raise (s : ℝ) (h0 : y 0=s*x 0) (h1 : y 1=s*x 1) (h2 : y 2=s*x 2) : ∀ k, y k=s*x k := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  rcases sign_of_sq (sq 0) with h₀|h₀ <;>
    rcases sign_of_sq (sq 1) with h₁|h₁ <;>
    rcases sign_of_sq (sq 2) with h₂|h₂
  all_goals first
    | exact ⟨1,Or.inl rfl,raise 1 (by linarith) (by linarith) (by linarith)⟩
    | exact ⟨-1,Or.inr rfl,raise (-1) (by linarith) (by linarith) (by linarith)⟩

private def Link (A B : Table) (i j : Fin 3) (s : ℝ) :=
    ∀ k, B i k*B j k=s*(A i k*A j k)

private theorem row_link {A B : Table} (hA : A∈orthogonalGroup (Fin 3) ℝ) (hB : B∈orthogonalGroup (Fin 3) ℝ)
    (sq : ∀ i j, (B i j)^2=(A i j)^2) {i j : Fin 3} (ij : i≠j) : ∃ s, IsSign s ∧ Link A B i j s := by
  exact signed_triple (fun k => A i k*A j k) (fun k => B i k*B j k)
    (row_sum hA ij) (row_sum hB ij) (fun k => by simp only [mul_pow,sq])

private def Overlap (A : Table) (i j : Fin 3) : Prop := ∃ k, A i k≠0 ∧ A j k≠0
private def Two (f g : Fin 3 → Bool) : Prop :=
    ∃ i j, i≠j ∧ f i=true ∧ g i=true ∧ f j=true ∧ g j=true
private instance (f g : Fin 3 → Bool) : Decidable (Two f g) := by unfold Two; infer_instance

/-- Three subsets of three slots with at least two slots in every pair have a common slot. -/
private theorem three_supports :
    ∀ f g h : Fin 3 → Bool, Two f g → Two f h → Two g h → ∃ i, f i=true ∧ g i=true ∧ h i=true := by
  decide

private theorem overlap_two {A : Table} (hA : A∈orthogonalGroup (Fin 3) ℝ) {i j : Fin 3}
    (ij : i≠j) (h : Overlap A i j) :
    ∃ k l, k≠l ∧ A i k≠0 ∧ A j k≠0 ∧ A i l≠0 ∧ A j l≠0 := by
  obtain ⟨k,hi,hj⟩ := h
  by_contra! nope
  have other (l : Fin 3) (hl : k≠l) : A i l*A j l=0 := by
    by_cases ha : A i l=0
    · simp [ha]
    · simp [nope k l hl hi hj ha]
  have sum := row_sum hA ij
  have nonzero := mul_ne_zero hi hj
  fin_cases k
  · rw [other 1 (by decide),other 2 (by decide),add_zero,add_zero] at sum
    exact nonzero sum
  · rw [other 0 (by decide),other 2 (by decide),zero_add,add_zero] at sum
    exact nonzero sum
  · rw [other 0 (by decide),other 1 (by decide),zero_add,zero_add] at sum
    exact nonzero sum

private theorem triple_overlap {A : Table} (hA : A∈orthogonalGroup (Fin 3) ℝ)
    (hab : Overlap A 0 1) (hac : Overlap A 0 2) (hbc : Overlap A 1 2) :
    ∃ k, A 0 k≠0 ∧ A 1 k≠0 ∧ A 2 k≠0 := by
  classical
  let f (i j : Fin 3) := decide (A i j≠0)
  have pair {i j : Fin 3} (ij : i≠j) (h : Overlap A i j) : Two (f i) (f j) := by
    obtain ⟨k,l,kl,a,b,c,d⟩ := overlap_two hA ij h
    exact ⟨k,l,kl,by simpa [f],by simpa [f],by simpa [f],by simpa [f]⟩
  simpa [f] using three_supports (f 0) (f 1) (f 2) (pair (by decide) hab) (pair (by decide) hac) (pair (by decide) hbc)

private theorem links_consistent {A B : Table} {a b c : ℝ} (ha : IsSign a)
    (sq : ∀ i j, (B i j)^2=(A i j)^2)
    (ab : Link A B 0 1 a) (ac : Link A B 0 2 b) (bc : Link A B 1 2 c)
    (common : ∃ k, A 0 k≠0 ∧ A 1 k≠0 ∧ A 2 k≠0) : a*b = c := by
  obtain ⟨k,h0,h1,h2⟩ := common
  have hz : (a*c-b)*(A 0 k*A 1 k^2*A 2 k) = 0 := by
    calc _ = (a*(A 0 k*A 1 k))*(c*(A 1 k*A 2 k))-(A 1 k)^2*(b*(A 0 k*A 2 k)) := by ring
         _ = 0 := by rw [← ab k,← bc k,← ac k,← sq 1 k];ring
  have prod := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (mul_ne_zero (mul_ne_zero h0 (pow_ne_zero _ h1)) h2))
  linear_combination -a*prod + c*(sign_sq ha)

private theorem free_link {A B : Table} (sq : ∀ i j, (B i j)^2=(A i j)^2) {i j : Fin 3}
    (missing : ¬Overlap A i j) (s : ℝ) : Link A B i j s := by
  intro k
  have vanish (i : Fin 3) (z : A i k=0) : B i k=0 := by
    have h := sq i k;rw [z] at h;nlinarith [sq_nonneg (B i k)]
  by_cases h : A i k=0
  · simp [h,vanish i h]
  · have z : A j k=0 := by by_contra hn;exact missing ⟨k,h,hn⟩
    simp [z,vanish j z]

private theorem synchronized {A B : Table} (hA : A∈orthogonalGroup (Fin 3) ℝ) (hB : B∈orthogonalGroup (Fin 3) ℝ)
    (sq : ∀ i j, (B i j)^2=(A i j)^2) :
    ∃ u v, IsSign u ∧ IsSign v ∧ Link A B 0 1 u ∧ Link A B 0 2 v ∧ Link A B 1 2 (u*v) := by
  obtain ⟨a,ha,ab⟩ := row_link hA hB sq (i:=0) (j:=1) (by decide)
  obtain ⟨b,hb,ac⟩ := row_link hA hB sq (i:=0) (j:=2) (by decide)
  obtain ⟨c,hc,bc⟩ := row_link hA hB sq (i:=1) (j:=2) (by decide)
  by_cases h12 : Overlap A 1 2
  · by_cases h02 : Overlap A 0 2
    · by_cases h01 : Overlap A 0 1
      · exact ⟨a,b,ha,hb,ab,ac,(links_consistent ha sq ab ac bc (triple_overlap hA h01 h02 h12)).symm ▸ bc⟩
      · have eq : b*c*b=c := by linear_combination c*(sign_sq hb)
        exact ⟨b*c,b,sign_mul hb hc,hb,free_link sq h01 _,ac,eq.symm ▸ bc⟩
    · have eq : a*(a*c)=c := by linear_combination c*(sign_sq ha)
      exact ⟨a,a*c,ha,sign_mul ha hc,ab,free_link sq h02 _,eq.symm ▸ bc⟩
  · exact ⟨a,b,ha,hb,ab,ac,free_link sq h12 _⟩

private theorem gram_sign (x y : Fin 3 → ℝ) (gram : ∀ i j, y i*y j=x i*x j) :
    ∃ s : ℝ, IsSign s ∧ ∀ i, y i=s*x i := by
  by_cases h : ∃ j, x j≠0
  · obtain ⟨j,hj⟩ := h
    have hsq : (y j)^2=(x j)^2 := by simpa only [pow_two] using gram j j
    rcases sign_of_sq hsq with pos|neg
    · refine ⟨1,Or.inl rfl,fun i => ?_⟩
      rw [one_mul]
      exact mul_right_cancel₀ hj (by simpa only [pos] using gram i j)
    · refine ⟨-1,Or.inr rfl,fun i => ?_⟩
      apply mul_right_cancel₀ hj
      have h' := gram i j;rw [neg] at h';linarith
  · push Not at h
    refine ⟨1,Or.inl rfl,fun i => ?_⟩
    have h' := gram i i
    simp [h] at h' ⊢
    exact h'

/-- Independent changes of orientation on the input and output coordinate lines. -/
def EndpointSigns (A B : Table) : Prop :=
    ∃ r c : Fin 3 → ℝ, (∀ i, IsSign (r i)) ∧ (∀ j, IsSign (c j)) ∧ ∀ i j, B i j=r i*A i j*c j

/-- Equality of every squared readout of two real orthogonal three-frames is exactly endpoint sign equivalence. -/
private theorem entry_squares_iff_endpoint_signs {A B : Table} (hA : A∈orthogonalGroup (Fin 3) ℝ)
    (hB : B∈orthogonalGroup (Fin 3) ℝ) :
    (∀ i j, (B i j)^2=(A i j)^2) ↔ EndpointSigns A B := by
  constructor
  · intro sq
    obtain ⟨u,v,hu,hv,h01,h02,h12⟩ := synchronized hA hB sq
    let r : Fin 3 → ℝ := ![1,u,v]
    have hr (i : Fin 3) : IsSign (r i) := by fin_cases i <;> first | exact Or.inl rfl | exact hu | exact hv
    have column (k : Fin 3) : ∃ s, IsSign s ∧ ∀ i, B i k = s*(r i*A i k) := by
      apply gram_sign
      have diag (i : Fin 3) : B i k*B i k = (r i*A i k)*(r i*A i k) := by
        calc _ = (A i k)^2 := by rw [←sq i k];ring
             _ = _ := by linear_combination -(A i k)^2*(sign_sq (hr i))
      intro i j
      fin_cases i <;> fin_cases j
      · exact diag 0
      · change B 0 k*B 1 k = (1*A 0 k)*(u*A 1 k)
        linear_combination h01 k
      · change B 0 k*B 2 k = (1*A 0 k)*(v*A 2 k)
        linear_combination h02 k
      · change B 1 k*B 0 k = (u*A 1 k)*(1*A 0 k)
        linear_combination h01 k
      · exact diag 1
      · change B 1 k*B 2 k = (u*A 1 k)*(v*A 2 k)
        linear_combination h12 k
      · change B 2 k*B 0 k = (v*A 2 k)*(1*A 0 k)
        linear_combination h02 k
      · change B 2 k*B 1 k = (v*A 2 k)*(u*A 1 k)
        linear_combination h12 k
      · exact diag 2
    choose c hc hc' using column
    exact ⟨r,c,hr,hc,fun i j => (hc' j i).trans (mul_comm _ _)⟩
  · rintro ⟨r,c,hr,hc,h⟩ i j
    simp [h,mul_pow,sign_sq (hr i),sign_sq (hc j)]

/-- The nine squared coordinate observations of a single transport. -/
def squaredTable (A : Table) : Table := fun i j => (A i j)^2

/-- Two orthogonal transports have the same squared table exactly when their endpoint
coordinate signs can be chosen independently to match the two transports. -/
theorem squared_table_iff_endpoint_signs {A B : Table} (hA : A∈orthogonalGroup (Fin 3) ℝ)
    (hB : B∈orthogonalGroup (Fin 3) ℝ) : squaredTable B=squaredTable A ↔ EndpointSigns A B := by
  rw [←entry_squares_iff_endpoint_signs hA hB]
  exact ⟨fun h i j => congrFun (congrFun h i) j,fun h => Matrix.ext h⟩

/-- A coordinate half-turn keeps its axis and reverses the two perpendicular coordinates. -/
def halfTurn (axis : Fin 3) : Table := diagonal (fun i => if i=axis then 1 else -1)

private theorem matrix_factors {A B : Table} {r c : Fin 3 → ℝ}
    (h : ∀ i j, B i j=r i*A i j*c j) : B=diagonal r*A*diagonal c := by
  ext i j
  simpa only [mul_diagonal,diagonal_mul] using h i j

private theorem proper_diagonal {u : Fin 3 → ℝ} (hu : ∀ i, IsSign (u i))
    (hd : ∏ i, u i = 1) : (diagonal u : Table)=1 ∨ ∃ i, diagonal u=halfTurn i := by
  have eq (f : Fin 3 → ℝ) (a : u 0=f 0) (b : u 1=f 1) (c : u 2=f 2) : u=f := by
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
  rw [Fin.prod_univ_three] at hd
  rcases hu 0 with h0|h0 <;> rcases hu 1 with h1|h1 <;> rcases hu 2 with h2|h2 <;> norm_num [h0,h1,h2] at hd
  all_goals first
    | exact Or.inl (by rw [eq (fun _ => 1) h0 h1 h2];exact diagonal_one)
    | exact Or.inr ⟨0,congrArg diagonal (eq _ h0 h1 h2 : u = fun i => if i=0 then 1 else -1)⟩
    | exact Or.inr ⟨1,congrArg diagonal (eq _ h0 h1 h2 : u = fun i => if i=1 then 1 else -1)⟩
    | exact Or.inr ⟨2,congrArg diagonal (eq _ h0 h1 h2 : u = fun i => if i=2 then 1 else -1)⟩

private theorem oriented {A B : Table} (hA : A.det=1) (hB : B.det=1) (ep : EndpointSigns A B) :
    ∃ r c : Fin 3 → ℝ, (∀ i, IsSign (r i)) ∧ (∀ i, IsSign (c i)) ∧
      (∏ i, r i)=1 ∧ (∏ i, c i)=1 ∧ B=diagonal r*A*diagonal c := by
  obtain ⟨r,c,hr,hc,h⟩ := ep
  have matrix_eq := matrix_factors h
  have prod := congrArg Matrix.det matrix_eq
  simp only [det_mul,det_diagonal,hA,hB,mul_one] at prod
  have hrp : IsSign (∏ i, r i) := by rw [Fin.prod_univ_three];exact sign_mul (sign_mul (hr 0) (hr 1)) (hr 2)
  have hcp : IsSign (∏ i, c i) := by rw [Fin.prod_univ_three];exact sign_mul (sign_mul (hc 0) (hc 1)) (hc 2)
  rcases hrp with pos|neg
  · exact ⟨r,c,hr,hc,pos,by simpa [pos] using prod.symm,matrix_eq⟩
  · have neg' : ∏ i, c i = -1 := by rw [neg] at prod;linarith
    have hn {x : ℝ} (hs : IsSign x) : IsSign (-x) := by rcases hs with rfl|rfl <;> norm_num [IsSign]
    have orient (f : Fin 3 → ℝ) (hh : ∏ i, f i = -1) : ∏ i, -f i = 1 := by
      rw [Fin.prod_univ_three] at *
      linarith
    exact ⟨fun i => -r i,fun i => -c i,fun i => hn (hr i),fun i => hn (hc i),
      orient r neg,orient c neg',matrix_factors (fun i j => by rw [h i j];ring)⟩

private theorem half_sq (i : Fin 3) : halfTurn i*halfTurn i=1 := by
  rw [halfTurn,diagonal_mul_diagonal]
  convert (diagonal_one : (diagonal fun _ : Fin 3 => (1:ℝ))=1) using 2
  funext j
  by_cases h : j=i <;> simp [h]

private theorem signs_of_half (a i : Fin 3) : IsSign (if i=a then 1 else -1) := by
  by_cases h : i=a <;> simp [h,IsSign]

private theorem half_factors {A B : Table} (hA : A∈specialOrthogonalGroup (Fin 3) ℝ)
    (hB : B∈specialOrthogonalGroup (Fin 3) ℝ) (twist : (A.transpose*B)^2 ≠ 1) :
    (∀ i j, (B i j)^2=(A i j)^2) ↔ ∃ i j, B=halfTurn i*A*halfTurn j := by
  obtain ⟨oa,da⟩ := mem_specialOrthogonalGroup_iff.mp hA
  obtain ⟨ob,db⟩ := mem_specialOrthogonalGroup_iff.mp hB
  have aa := (mem_orthogonalGroup_iff _ _).mp oa
  have aa' := (mem_orthogonalGroup_iff' _ _).mp oa
  constructor
  · intro sq
    obtain ⟨r,c,hr,hc,dr,dc,h⟩ := oriented da db ((entry_squares_iff_endpoint_signs oa ob).mp sq)
    rcases proper_diagonal hr dr with er|⟨i,er⟩ <;> rcases proper_diagonal hc dc with ec|⟨j,ec⟩
    · simp only [er,ec,one_mul,mul_one] at h
      exfalso;apply twist;rw [h,aa',one_pow]
    · simp only [er,ec,one_mul] at h
      exfalso;apply twist;rw [h,← Matrix.mul_assoc,aa',one_mul,pow_two,half_sq]
    · simp only [er,ec,mul_one] at h
      exfalso;apply twist
      rw [h,pow_two]
      calc _ = A.transpose*(halfTurn i*(A*A.transpose)*(halfTurn i)*A) := by simp only [Matrix.mul_assoc]
           _ = 1 := by rw [aa,mul_one,half_sq,one_mul,aa']
    · exact ⟨i,j,h.trans (by rw [er,ec])⟩
  · rintro ⟨i,j,h⟩
    exact (entry_squares_iff_endpoint_signs oa ob).mpr
      ⟨_,_,signs_of_half i,signs_of_half j,fun a b => by rw [h];simp [halfTurn]⟩

abbrev Rotation := specialOrthogonalGroup (Fin 3) ℝ

/-- A path written in the same chosen input and output mounting for every height. -/
def mounted (input output path : Rotation) : Rotation := output⁻¹*path*input

private theorem inverse_transpose (a : Rotation) : (↑(a⁻¹) : Table)=(a : Table).transpose := by
  have h := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp a.property).1
  have h' : (a : Table)*(↑(a⁻¹) : Table)=1 := by exact congrArg (fun x : Rotation => (x : Table)) (mul_inv_cancel a)
  calc (↑(a⁻¹) : Table) = ((a : Table).transpose*(a : Table))*(↑(a⁻¹) : Table) := by rw [h,one_mul]
       _ = (a : Table).transpose := by rw [Matrix.mul_assoc,h',mul_one]

private theorem raw_twist {a b : Rotation} (h : (a⁻¹*b)^2≠1) :
    ((a : Table).transpose*(b : Table))^2 ≠ 1 := by
  rw [← inverse_transpose]
  intro eq
  apply h
  exact Subtype.ext eq

private theorem mounted_twist {a b : Rotation} (h : (a⁻¹*b)^2≠1) (f g : Rotation) :
    ((mounted f g a)⁻¹*mounted f g b)^2≠1 := by
  intro eq
  apply h
  have equiv : f*((mounted f g a)⁻¹*mounted f g b)^2*f⁻¹ = (a⁻¹*b)^2 := by unfold mounted; simp only [pow_two]; group
  rw [←equiv,eq,mul_one,mul_inv_cancel]

/-- Two path pairs admit a common input and output mounting with indistinguishable squared
tables exactly when both admit factorizations by coordinate half-turns in those same frames. -/
private theorem common_frames_iff_half_turns (direct broken : Fin 2 → Rotation)
    (twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1) :
    (∃ input output : Rotation, ∀ n i j,
      ((mounted input output (broken n) : Table) i j)^2 =
      ((mounted input output (direct n) : Table) i j)^2) ↔
    ∃ input output : Rotation, ∀ n, ∃ i j : Fin 3,
      (mounted input output (broken n) : Table) =
        halfTurn i*(mounted input output (direct n) : Table)*halfTurn j := by
  have local_iff (f g : Rotation) (n : Fin 2) :=
    half_factors (mounted f g (direct n)).property (mounted f g (broken n)).property
      (raw_twist (mounted_twist (twist n) f g))
  constructor
  · rintro ⟨f,g,h⟩
    exact ⟨f,g,fun n => (local_iff f g n).mp (h n)⟩
  · rintro ⟨f,g,h⟩
    exact ⟨f,g,fun n => (local_iff f g n).mpr (h n)⟩

/-- Two tangent unit directions at right angles, measured against a relative midpoint rotation. -/
def tangentPair (R : Table) : Prop :=
  ∃ u v : ℝ, u^2+v^2=1 ∧
    u*(R 1 1*(-v)+R 1 2*u)+v*(R 2 1*(-v)+R 2 2*u)=0

private theorem unit_null {a b c : ℝ} :
    (∃ u v : ℝ, u^2+v^2=1 ∧ a*u^2+b*u*v+c*v^2=0) ↔ 0≤b^2-4*a*c := by
  constructor
  · rintro ⟨u,v,unit,h⟩
    by_cases hv : v=0
    · rw [hv] at h unit
      have ha : a=0 := by linear_combination h-a*unit
      rw [ha]; nlinarith [sq_nonneg b]
    · have eq : (b^2-4*a*c)*v^2=(2*a*u+b*v)^2 := by linear_combination -4*a*h
      exact nonneg_of_mul_nonneg_left (eq.symm ▸ sq_nonneg _) (sq_pos_of_ne_zero hv)
  · intro disc
    by_cases ha : a=0
    · exact ⟨1,0,by norm_num,by simp [ha]⟩
    have discr : discrim a b c = Real.sqrt (b^2-4*a*c)*Real.sqrt (b^2-4*a*c) := by
      rw [←sq,Real.sq_sqrt disc];rfl
    obtain ⟨x,hx⟩ := exists_quadratic_eq_zero ha ⟨_,discr⟩
    let n := Real.sqrt (x^2+1)
    have hn : 0<n := Real.sqrt_pos.mpr (by positivity)
    have ns : n^2=x^2+1 := Real.sq_sqrt (by positivity)
    refine ⟨x/n,1/n,?_,?_⟩
    · field_simp [hn.ne'];linear_combination -ns
    · field_simp [hn.ne'];linear_combination hx

/-- The normal and tangential quaternion coordinates determine exactly when perpendicular
tangent directions can remain perpendicular under the relative midpoint transport. -/
private theorem perpendicular_tangent_iff {R : Table} (s x y z : ℝ)
    (r11 : R 1 1=1-2*(x^2+z^2)) (r12 : R 1 2=2*(y*z-s*x))
    (r21 : R 2 1=2*(y*z+s*x)) (r22 : R 2 2=1-2*(x^2+y^2)) :
    tangentPair R ↔ |2*s*x| ≤ y^2+z^2 := by
  have eq (u v : ℝ) :
      u*(R 1 1*(-v)+R 1 2*u)+v*(R 2 1*(-v)+R 2 2*u) =
        (2*(y*z-s*x))*u^2+(2*(z^2-y^2))*u*v+(-2*(y*z+s*x))*v^2 := by
    rw [r11,r12,r21,r22];ring
  unfold tangentPair
  simp_rw [eq]
  rw [unit_null,←sq_le_sq₀ (abs_nonneg (2*s*x)) (by positivity : 0≤y^2+z^2),sq_abs]
  constructor <;> intro h <;> nlinarith

/-- Half-turn with a specified unit axis in ordinary source coordinates. -/
def axisHalf (v : Fin 3 → ℝ) : Table := fun i j => 2*v i*v j - if i=j then 1 else 0

/-- A tangent-plane rotation by half of a relative twist about the first coordinate. -/
def twistBlock (c s : ℝ) : Table := !![1,0,0;0,c,-s;0,s,c]

/-- The half-angle transports select precisely the tangent axes, and leave their half-turns
unchanged when the half-angle rotation multiplies on both sides. -/
private theorem midpoint_half_turn {u v : Fin 3 → ℝ} (c s : ℝ) (circle : c^2+s^2=1) (turn : s≠0)
    (hu : (u 0)^2+(u 1)^2+(u 2)^2=1) (hv : (v 0)^2+(v 1)^2+(v 2)^2=1) :
    axisHalf v=twistBlock c s * axisHalf u * twistBlock c s ↔
      u 0=0 ∧ axisHalf v=axisHalf u := by
  have tangent (h0 : u 0=0) : twistBlock c s * axisHalf u * twistBlock c s=axisHalf u := by
    have plane : (u 2)^2=1-(u 1)^2 := by rw [h0] at hu;nlinarith
    have cs : c^2=1-s^2 := by linarith
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [twistBlock,axisHalf,h0] <;>
      ring_nf <;> simp only [plane,cs] <;> ring
  constructor
  · intro h
    have diag (i : Fin 3) := congrArg (fun m : Table => m i i) h
    have e0 := diag 0
    have e1 := diag 1
    have e2 := diag 2
    simp only [Matrix.mul_apply,Fin.sum_univ_three] at e0 e1 e2
    norm_num [twistBlock,axisHalf] at e0 e1 e2
    have eq : 4*(s^2)*(u 0)^2=0 := by
      linear_combination -e0-e1-e2+2*hv+(-2*c^2+2*s^2)*hu+(2*(u 0)^2)*circle
    have zero := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ turn))
    have h0 : u 0=0 := by simpa using zero
    exact ⟨h0,h.trans (tangent h0)⟩
  · rintro ⟨h0,h⟩
    rw [h,tangent h0]

/-- Two perpendicular unit vectors are the first two columns of a proper mounting. -/
private theorem complete_frame (u v : Fin 3 → ℝ)
    (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1) (huv : u ⬝ᵥ v=0) :
    ∃ F : Rotation, (∀ i, (F : Table) i 0=u i) ∧ (∀ i, (F : Table) i 1=v i) := by
  let k := crossProduct u v
  let R : Table := ![u,v,k]
  have vu : v ⬝ᵥ u=0 := (dotProduct_comm _ _).trans huv
  have uk : u ⬝ᵥ k=0 := dot_self_cross _ _
  have vk : v ⬝ᵥ k=0 := dot_cross_self _ _
  have ku : k ⬝ᵥ u=0 := (dotProduct_comm _ _).trans uk
  have kv : k ⬝ᵥ v=0 := (dotProduct_comm _ _).trans vk
  have kk : k ⬝ᵥ k=1 := by dsimp [k];rw [cross_dot_cross,hu,hv,huv];ring
  have rows : R*R.transpose=1 := by
    ext i j
    change (R i ⬝ᵥ R j) = (1:Table) i j
    fin_cases i <;> fin_cases j <;> simpa [R,Matrix.one_apply] using (by first | exact hu | exact hv | exact huv | exact vu | exact uk | exact vk | exact ku | exact kv | exact kk : _)
  have det : R.det=1 := by
    rw [show R.det=u ⬝ᵥ crossProduct v k from (triple_product_eq_det _ _ _).symm,
      triple_product_permutation,triple_product_permutation]
    exact kk
  refine ⟨⟨R.transpose,mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr ?_,?_⟩⟩,?_,?_⟩
  · simpa using rows
  · simpa using det
  · intro i; rfl
  · intro i; rfl

private theorem axis_outer (v : Fin 3 → ℝ) : axisHalf v=(2:ℝ) • vecMulVec v v-1 := by
  ext i j
  simp [axisHalf, Matrix.one_apply,vecMulVec_apply,mul_assoc]

private theorem rotated_axis (G : Rotation) (v : Fin 3 → ℝ) :
    (G:Table)*axisHalf v*(G:Table).transpose=axisHalf ((G:Table) *ᵥ v) := by
  have gg := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp G.property).1
  rw [axis_outer,axis_outer,mul_sub,sub_mul,mul_one,gg,Matrix.mul_smul,Matrix.smul_mul,
    mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

private def coord (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

private theorem coordinate_half (k : Fin 3) : halfTurn k=axisHalf (coord k) := by
  ext i j
  simp only [halfTurn,diagonal_apply,axisHalf,coord,Pi.single_apply]
  split_ifs <;> simp_all; norm_num

private theorem axis_same {u v : Fin 3 → ℝ} (h : axisHalf u=axisHalf v) :
    ∃ a : ℝ, IsSign a ∧ ∀ i, u i=a*v i := by
  apply gram_sign
  intro i j
  have eq := congrArg (fun m : Table => m i j) h
  change 2*u i*u j-(if i=j then 1 else 0) = 2*v i*v j-(if i=j then 1 else 0) at eq
  linarith

private theorem norm_preserved (R : Rotation) (u v : Fin 3 → ℝ) :
    ((R:Table)*ᵥ u) ⬝ᵥ ((R:Table)*ᵥ v) = u ⬝ᵥ v := by
  have h := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp R.property).1
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, h, one_mulVec, dotProduct_comm]

private theorem frame_iff {F G D B : Rotation} (i j : Fin 3) :
    (mounted F G B : Table)=halfTurn j*(mounted F G D : Table)*halfTurn i ↔
    (B : Table)=axisHalf ((G:Table) *ᵥ coord j)*(D:Table)*axisHalf ((F:Table) *ᵥ coord i) := by
  have fg := (mem_specialOrthogonalGroup_iff.mp F.property).1
  have gg := (mem_specialOrthogonalGroup_iff.mp G.property).1
  have f0 := (mem_orthogonalGroup_iff _ _).mp fg
  have g0 := (mem_orthogonalGroup_iff _ _).mp gg
  have f1 := (mem_orthogonalGroup_iff' _ _).mp fg
  have g1 := (mem_orthogonalGroup_iff' _ _).mp gg
  change (↑(G⁻¹):Table)*(B:Table)*(F:Table) = halfTurn j*((↑(G⁻¹):Table)*(D:Table)*(F:Table))*halfTurn i ↔ _
  rw [inverse_transpose,←rotated_axis,←rotated_axis,←coordinate_half,←coordinate_half]
  constructor
  · intro h
    calc (B:Table) = ((G:Table)*(G:Table).transpose)*(B:Table)*((F:Table)*(F:Table).transpose) := by rw [g0,f0,one_mul,mul_one]
         _ = (G:Table)*((G:Table).transpose*(B:Table)*(F:Table))*(F:Table).transpose := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [h];simp only [Matrix.mul_assoc]
  · intro h
    rw [h]
    calc _ = ((G:Table).transpose*(G:Table))*halfTurn j*((G:Table).transpose*(D:Table)*(F:Table))*halfTurn i*((F:Table).transpose*(F:Table)) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [g1,f1,one_mul,mul_one]

private theorem length_coord (i j : Fin 3) : coord i ⬝ᵥ coord j = if i=j then 1 else 0 := by
  classical
  simp [coord, dotProduct, Pi.single_apply, eq_comm]

private theorem half_unit {v : Fin 3 → ℝ} (unit : v ⬝ᵥ v=1) : axisHalf v*axisHalf v=1 := by
  rw [axis_outer,sub_mul,mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,unit]
  simp
  ext i j
  simp [vecMulVec_apply,Matrix.one_apply]
  ring

private theorem midstep {M S D B : Rotation} (direct : D=M*S⁻¹) (broken : B=M*S)
    {v w : Fin 3 → ℝ} (unit : v ⬝ᵥ v=1) :
    (B:Table)=axisHalf w*(D:Table)*axisHalf v ↔
    axisHalf (((M⁻¹:Rotation):Table) *ᵥ w) = (S:Table)*axisHalf v*(S:Table) := by
  let W := axisHalf w
  let V := axisHalf v
  have mm := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp M.property).1
  have mm' := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp M.property).1
  have ss := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp S.property).1
  have ss' := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp S.property).1
  have vv : V*V=1 := half_unit unit
  rw [direct,broken,←rotated_axis, inverse_transpose,transpose_transpose]
  change (M:Table)*(S:Table) = W*((M:Table)*(↑(S⁻¹):Table))*V ↔
    (M:Table).transpose*W*(M:Table) = (S:Table)*V*(S:Table)
  rw [inverse_transpose]
  constructor
  · intro h
    calc (M:Table).transpose*W*(M:Table) =
           ((M:Table).transpose*(W*((M:Table)*(S:Table).transpose)*V))*V*(S:Table) := by
             calc _ = ((M:Table).transpose*W*(M:Table))*((S:Table).transpose*(V*V)*(S:Table)) := by rw [vv,mul_one,ss',mul_one]
                  _ = _ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [←h,← Matrix.mul_assoc (M:Table).transpose,mm',one_mul]
  · intro h
    calc (M:Table)*(S:Table) = (M:Table)*((S:Table)*V*(S:Table))*(S:Table).transpose*V := by
            calc _ = (M:Table)*(S:Table)*(V*((S:Table)*(S:Table).transpose)*V) := by rw [ss,mul_one,vv,mul_one]
                 _ = _ := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [←h];calc _ = ((M:Table)*(M:Table).transpose)*W*((M:Table)*(S:Table).transpose)*V := by simp only [Matrix.mul_assoc]
                                   _ = _ := by rw [mm,one_mul]

private def column (g : Rotation) (i : Fin 3) := (g:Table) *ᵥ coord i

private theorem column_gram (g : Rotation) (i j : Fin 3) :
    column g i ⬝ᵥ column g j=if i=j then 1 else 0 := (norm_preserved g _ _).trans (length_coord i j)

private theorem column_apply (g : Rotation) (i j : Fin 3) : column g i j = (g:Table) j i := by
  classical
  simp [column,coord,mulVec,dotProduct,Pi.single_apply,eq_comm]

private theorem vector_norm {v : Fin 3 → ℝ} (h : v ⬝ᵥ v=1) : v 0^2+v 1^2+v 2^2=1 := by
  simpa only [dotProduct,Fin.sum_univ_three,pow_two] using h

private theorem push_inverse (m : Rotation) (v : Fin 3 → ℝ) :
    (m:Table) *ᵥ (((m⁻¹:Rotation):Table) *ᵥ v)=v := by
  rw [mulVec_mulVec,← show (↑(m*m⁻¹):Table)=(m:Table)*(↑(m⁻¹):Table) from rfl,mul_inv_cancel]
  exact one_mulVec _

private theorem incidence {f g m s d b : Rotation} {c z : ℝ} (hs : (s:Table)=twistBlock c z)
    (hc : c^2+z^2=1) (hz : z≠0) (hd : d=m*s⁻¹) (hb : b=m*s) (i j : Fin 3) :
    (mounted f g b : Table)=halfTurn j*(mounted f g d : Table)*halfTurn i ↔
      column f i 0=0 ∧ axisHalf (column g j)=axisHalf ((m:Table) *ᵥ (column f i)) := by
  rw [frame_iff]
  change (b:Table)=axisHalf (column g j)*(d:Table)*axisHalf (column f i) ↔ _
  have uunit : column f i ⬝ᵥ column f i=1 := by simp [column_gram]
  have wunit : column g j ⬝ᵥ column g j=1 := by simp [column_gram]
  rw [midstep hd hb uunit,hs,midpoint_half_turn c z hc hz (vector_norm uunit)
    (vector_norm ((norm_preserved m⁻¹ _ _).trans wunit))]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have h' := congrArg (fun t : Table => (m:Table)*t*(m:Table).transpose) h
    simpa only [rotated_axis,push_inverse] using h'
  · intro h
    have h' := congrArg (fun t : Table => ((m⁻¹:Rotation):Table)*t*((m⁻¹:Rotation):Table).transpose) h
    have restore (p : Fin 3 → ℝ) : ((m⁻¹:Rotation):Table) *ᵥ ((m:Table) *ᵥ p)=p := by
      simpa only [inv_inv] using push_inverse m⁻¹ p
    simpa only [rotated_axis,restore] using h'

private def TangentOrth (R : Table) : Prop :=
  ∃ u w : Fin 3 → ℝ, u 0=0 ∧ w 0=0 ∧ u ⬝ᵥ u=1 ∧ w ⬝ᵥ w=1 ∧ u ⬝ᵥ w=0 ∧ u ⬝ᵥ (R *ᵥ w)=0

private theorem choose_tangent {R : Table} : TangentOrth R ↔ tangentPair R := by
  constructor
  · rintro ⟨u,w,u0,w0,hu,hw,perp,images⟩
    have uu := vector_norm hu
    have ww := vector_norm hw
    simp [u0,w0] at uu ww
    simp [dotProduct,Fin.sum_univ_three,u0,w0] at perp
    let k := -u 2*w 1+u 1*w 2
    have w1 : w 1= -(u 2)*k := by dsimp [k];linear_combination -(w 1)*uu+(u 1)*perp
    have w2 : w 2=u 1*k := by dsimp [k];linear_combination -(w 2)*uu+(u 2)*perp
    have kn : k≠0 := by intro he;rw [w1,w2,he] at ww;norm_num at ww
    refine ⟨u 1,u 2,uu,?_⟩
    simp only [dotProduct,mulVec,Fin.sum_univ_three,u0,w0,mul_zero,zero_mul,zero_add] at images
    rw [w1,w2] at images
    apply (mul_eq_zero.mp (by linear_combination images : (u 1*(R 1 1*(-u 2)+R 1 2*u 1)+u 2*(R 2 1*(-u 2)+R 2 2*u 1))*k=0)).resolve_right kn
  · rintro ⟨p,q,unit,eq⟩
    refine ⟨![0,p,q],![0,-q,p],rfl,rfl,?_,?_,?_,?_⟩
    all_goals simp [dotProduct,mulVec,Fin.sum_univ_three]; nlinarith

private def JointLines (M : Fin 2 → Rotation) : Prop := ∃ f g : Rotation, ∀ n, ∃ i j : Fin 3,
  column f i 0=0 ∧ axisHalf (column g j)=axisHalf (((M n):Table) *ᵥ column f i)

private theorem relative_dot (A B : Rotation) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ ((↑(A⁻¹*B):Table) *ᵥ v)=((A:Table) *ᵥ u) ⬝ᵥ ((B:Table) *ᵥ v) := by
  change u ⬝ᵥ (( (↑(A⁻¹):Table)*(B:Table)) *ᵥ v)=_
  rw [←mulVec_mulVec,inverse_transpose,dotProduct_transpose_mulVec,dotProduct_comm]

private theorem in_line {F : Table} {a b : Fin 3 → ℝ} (h : axisHalf a=axisHalf b) :
    ∃ k : ℝ, F *ᵥ a = k • (F *ᵥ b) := by
  obtain ⟨k,_,hh⟩ := axis_same h
  have eq : a=k • b := funext hh
  exact ⟨k,by rw [eq,mulVec_smul]⟩

private theorem perpendicular_line {f : Rotation} {i j : Fin 3} (ij : i≠j) {a b : Fin 3 → ℝ}
    (ha : axisHalf a=axisHalf (column f i)) (hb : axisHalf b=axisHalf (column f j)) : a ⬝ᵥ b=0 := by
  obtain ⟨ka,_,ea⟩ := axis_same ha
  obtain ⟨kb,_,eb⟩ := axis_same hb
  rw [show a=ka • column f i from funext ea,show b=kb • column f j from funext eb,
    smul_dotProduct,dotProduct_smul,column_gram,ite_eq_right ij]
  simp

private theorem lines_of_tangent (m : Fin 2 → Rotation) :
    TangentOrth (↑((m 0)⁻¹*m 1):Table) → JointLines m := by
  rintro ⟨u,w,u0,w0,hu,hw,orth,images⟩
  obtain ⟨f,fu,fw⟩ := complete_frame u w hu hw orth
  obtain ⟨g,gu,gw⟩ := complete_frame (((m 0):Table) *ᵥ u) (((m 1):Table) *ᵥ w)
    ((norm_preserved _ _ _).trans hu) ((norm_preserved _ _ _).trans hw) ((relative_dot _ _ _ _).symm.trans images)
  have col {f : Rotation} {i : Fin 3} {z : Fin 3 → ℝ} (orig : ∀ j, (f:Table) j i=z j) : column f i=z :=
    funext (fun j => (column_apply f i j).trans (orig j))
  refine ⟨f,g,fun n => ?_⟩
  fin_cases n
  · exact ⟨0,0,by rw [col fu];exact u0,by rw [col fu,col gu];rfl⟩
  · exact ⟨1,1,by rw [col fw];exact w0,by rw [col fw,col gw];rfl⟩

private theorem lines_iff_tangent_nonzero (m : Fin 2 → Rotation)
    (nonzero : ∀ v : Fin 3 → ℝ, v 0=0 → v ⬝ᵥ v=1 → v ⬝ᵥ ((↑((m 0)⁻¹*m 1):Table) *ᵥ v)≠0) :
    JointLines m ↔ TangentOrth (↑((m 0)⁻¹*m 1):Table) := by
  let R : Table := ↑((m 0)⁻¹*m 1)
  constructor
  · rintro ⟨f,g,h⟩
    obtain ⟨i,j,u0,im0⟩ := h 0
    obtain ⟨k,l,w0,im1⟩ := h 1
    let u := column f i
    let w := column f k
    have hu : u ⬝ᵥ u=1 := by simp [u,column_gram]
    have hw : w ⬝ᵥ w=1 := by simp [w,column_gram]
    have nonoverlap (jl : j≠l) : u ⬝ᵥ (R *ᵥ w)=0 :=
      (relative_dot _ _ _ _).trans (perpendicular_line jl im0.symm im1.symm)
    have same (jl : j=l) : ∃ b : ℝ, R *ᵥ w = b • u := by
      rw [jl] at im0
      obtain ⟨b,eq⟩ := in_line (F:=((↑((m 0)⁻¹)):Table)) (im1.symm.trans im0)
      refine ⟨b,?_⟩
      dsimp only [R]
      change ((↑((m 0)⁻¹):Table)*(↑(m 1):Table)) *ᵥ w = _
      rw [←mulVec_mulVec]
      have inv (v : Fin 3 → ℝ) : (↑((m 0)⁻¹):Table) *ᵥ ((m 0:Table) *ᵥ v)=v := by simpa only [inv_inv] using push_inverse ((m 0)⁻¹) v
      simpa only [inv] using eq
    by_cases equal : i=k
    · have uw : u=w := by dsimp [u,w];rw [equal]
      have jl : j=l := by
        by_contra ne
        have zero := nonoverlap ne
        rw [uw] at zero
        exact nonzero w w0 hw zero
      obtain ⟨b,eb⟩ := same jl
      rw [uw] at eb
      let v : Fin 3 → ℝ := ![0,-w 2,w 1]
      have vv := vector_norm hw
      change w 0=0 at w0
      rw [w0] at vv
      have orth : v ⬝ᵥ w=0 := by simp [v,dotProduct,Fin.sum_univ_three,w0];ring
      exact ⟨v,w,rfl,w0,by simp [v,dotProduct,Fin.sum_univ_three];nlinarith,hw,orth,by rw [eb,dotProduct_smul,orth];simp⟩
    · have orth : u ⬝ᵥ w=0 := by simp [u,w,column_gram,equal]
      have jl : j≠l := by
        intro eq
        obtain ⟨b,hb⟩ := same eq
        have impossible := nonzero w w0 hw
        change w ⬝ᵥ (R *ᵥ w)≠0 at impossible
        rw [hb,dotProduct_smul,dotProduct_comm w u,orth] at impossible
        simp at impossible
      exact ⟨u,w,u0,w0,hu,hw,orth,nonoverlap jl⟩
  · exact lines_of_tangent m

/-- All nine squared observations at two heights in a shared pair of proper frames. -/
def JointlyBlind (direct broken : Fin 2 → Rotation) : Prop :=
  ∃ input output : Rotation, ∀ n i j,
    ((mounted input output (broken n) : Table) i j)^2 =
      ((mounted input output (direct n) : Table) i j)^2

/-- The two full residual tables observed in one given input and output mounting. -/
def mountedResidual (direct broken : Fin 2 → Rotation) (input output : Rotation)
    (n : Fin 2) : Table :=
  squaredTable (mounted input output (broken n) : Table) -
    squaredTable (mounted input output (direct n) : Table)

private theorem residual_zero_iff (direct broken : Fin 2 → Rotation) :
    (∃ input output : Rotation, mountedResidual direct broken input output=0) ↔
      JointlyBlind direct broken := by
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨f,g,fun n i j => ?_⟩
    have e := congrFun (congrFun (congrFun h n) i) j
    exact sub_eq_zero.mp e
  · rintro ⟨f,g,h⟩
    refine ⟨f,g,?_⟩
    funext n i j
    exact sub_eq_zero.mpr (h n i j)

private theorem blind_iff_lines (direct broken midpoint half : Fin 2 → Rotation)
    (c z : Fin 2 → ℝ)
    (twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1)
    (factorD : ∀ n, direct n=midpoint n*(half n)⁻¹)
    (factorB : ∀ n, broken n=midpoint n*half n)
    (block : ∀ n, (half n:Table)=twistBlock (c n) (z n))
    (circle : ∀ n, (c n)^2+(z n)^2=1) (nonzero : ∀ n, z n≠0)
    : JointlyBlind direct broken ↔ JointLines midpoint := by
  unfold JointlyBlind
  rw [common_frames_iff_half_turns _ _ twist]
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨f,g,fun n => ?_⟩
    obtain ⟨j,i,found⟩ := h n
    exact ⟨i,j,(incidence (block n) (circle n) (nonzero n) (factorD n) (factorB n) i j).mp found⟩
  · rintro ⟨f,g,h⟩
    refine ⟨f,g,fun n => ?_⟩
    obtain ⟨i,j,found⟩ := h n
    exact ⟨j,i,(incidence (block n) (circle n) (nonzero n) (factorD n) (factorB n) i j).mpr found⟩

/-- A proper half-angle block has unit circle coordinates. Its sine cannot vanish
when the factored direct and broken transports have nondegenerate relative twist. -/
private theorem block_facts {direct broken midpoint half : Rotation} {c z : ℝ}
    (twist : (direct⁻¹*broken)^2≠1) (factorD : direct=midpoint*half⁻¹)
    (factorB : broken=midpoint*half) (block : (half:Table)=twistBlock c z) :
    c^2+z^2=1 ∧ z≠0 := by
  have circle : c^2+z^2=1 := by
    have orth := (mem_orthogonalGroup_iff _ _).mp
      (mem_specialOrthogonalGroup_iff.mp half.property).1
    have entry := congrArg (fun t : Table => t 1 1) orth
    norm_num [block,twistBlock,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] at entry
    nlinarith only [entry]
  refine ⟨circle,?_⟩
  intro hz
  rw [hz,zero_pow (by decide : 2≠0),add_zero] at circle
  have trivial : half*half=1 := by
    apply Subtype.ext
    change (half:Table)*(half:Table)=1
    rw [block]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twistBlock,hz,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;>
      nlinarith only [circle]
  apply twist
  have relative : direct⁻¹*broken=half*half := by rw [factorD,factorB];group
  rw [relative,trivial,one_pow]

/-- The actual shared-mounting problem for two directed path pairs is decided by the
normal and tangent quaternion coordinates of their relative midpoint transport. -/
theorem shared_mounting_quaternion_iff (direct broken midpoint half : Fin 2 → Rotation) (c z : Fin 2 → ℝ)
    (twist : ∀ n, ((direct n)⁻¹ * broken n)^2 ≠ 1)
    (factorD : ∀ n, direct n = midpoint n * (half n)⁻¹)
    (factorB : ∀ n, broken n = midpoint n * half n)
    (block : ∀ n, (half n : Table) = twistBlock (c n) (z n))
    (s x y w : ℝ)
    (nonvanishing : ∀ v : Fin 3 → ℝ, v 0 = 0 → v ⬝ᵥ v = 1 →
      v ⬝ᵥ ((↑((midpoint 0)⁻¹ * midpoint 1) : Table) *ᵥ v) ≠ 0)
    (r11 : (↑((midpoint 0)⁻¹ * midpoint 1) : Table) 1 1 = 1 - 2*(x^2+w^2))
    (r12 : (↑((midpoint 0)⁻¹ * midpoint 1) : Table) 1 2 = 2*(y*w-s*x))
    (r21 : (↑((midpoint 0)⁻¹ * midpoint 1) : Table) 2 1 = 2*(y*w+s*x))
    (r22 : (↑((midpoint 0)⁻¹ * midpoint 1) : Table) 2 2 = 1 - 2*(x^2+y^2)) :
    (∃ input output : Rotation, mountedResidual direct broken input output = 0) ↔
      |2*s*x| ≤ y^2+w^2 := by
  have facts (n : Fin 2) := block_facts (twist n) (factorD n) (factorB n) (block n)
  rw [residual_zero_iff]
  exact (blind_iff_lines direct broken midpoint half c z twist factorD factorB block
    (fun n => (facts n).1) (fun n => (facts n).2)).trans
    ((lines_iff_tangent_nonzero midpoint nonvanishing).trans
      (choose_tangent.trans (perpendicular_tangent_iff s x y w r11 r12 r21 r22)))


/-- The unit tangent directions on which the two midpoint images become orthogonal. -/
private def zeroTangent (R : Table) : Prop :=
  ∃ w : Fin 3 → ℝ, w 0=0 ∧ w ⬝ᵥ w=1 ∧ w ⬝ᵥ (R *ᵥ w)=0

private theorem lines_of_zero (m : Fin 2 → Rotation) :
    zeroTangent (↑((m 0)⁻¹*m 1):Table) → JointLines m := by
  rintro ⟨w,w0,hw,images⟩
  let t : Fin 3 → ℝ := ![0,-w 2,w 1]
  have sum := vector_norm hw
  rw [w0] at sum
  have ht : t ⬝ᵥ t=1 := by simp [t,dotProduct,Fin.sum_univ_three];nlinarith
  have ortho : w ⬝ᵥ t=0 := by simp [t,dotProduct,Fin.sum_univ_three];ring
  obtain ⟨f,fw,_⟩ := complete_frame w t hw ht ortho
  obtain ⟨g,ga,gb⟩ := complete_frame (((m 0):Table) *ᵥ w) (((m 1):Table) *ᵥ w)
    ((norm_preserved _ _ _).trans hw) ((norm_preserved _ _ _).trans hw) ((relative_dot _ _ _ _).symm.trans images)
  have col {F : Rotation} {i : Fin 3} {v : Fin 3 → ℝ} (h : ∀ j, (F:Table) j i=v j) : column F i=v :=
    funext (fun j => (column_apply F i j).trans (h j))
  refine ⟨f,g,fun n => ?_⟩
  fin_cases n
  · exact ⟨0,0,by rw [col fw];exact w0,by rw [col fw,col ga];rfl⟩
  · exact ⟨0,1,by rw [col fw];exact w0,by rw [col fw,col gb];rfl⟩

private theorem lines_either (m : Fin 2 → Rotation) :
    JointLines m ↔ TangentOrth (↑((m 0)⁻¹*m 1):Table) ∨ zeroTangent (↑((m 0)⁻¹*m 1):Table) := by
  constructor
  · intro h
    by_cases z : zeroTangent (↑((m 0)⁻¹*m 1):Table)
    · exact Or.inr z
    · exact Or.inl ((lines_iff_tangent_nonzero m (fun w a b q => z ⟨w,a,b,q⟩)).mp h)
  · intro h
    exact h.elim (lines_of_tangent m) (lines_of_zero m)

private theorem zeroTangent_iff {R : Table} (s x y z : ℝ)
    (unit : s^2+x^2+y^2+z^2=1)
    (r11 : R 1 1=1-2*(x^2+z^2)) (r12 : R 1 2=2*(y*z-s*x))
    (r21 : R 2 1=2*(y*z+s*x)) (r22 : R 2 2=1-2*(x^2+y^2)) :
    zeroTangent R ↔ 2*s^2≤1 ∧ 2*x^2≤1 := by
  let a := 1-2*(x^2+z^2)
  let b := 4*y*z
  let c := 1-2*(x^2+y^2)
  have quadratic (w : Fin 3 → ℝ) (t : w 0=0) :
      w ⬝ᵥ (R *ᵥ w)=a*(w 1)^2+b*(w 1)*(w 2)+c*(w 2)^2 := by
    simp [dotProduct,mulVec,Fin.sum_univ_three,t,r11,r12,r21,r22,a,b,c];ring
  have eq : zeroTangent R ↔ ∃ u v : ℝ, u^2+v^2=1 ∧ a*u^2+b*u*v+c*v^2=0 := by
    constructor
    · rintro ⟨w,t,hw,zero⟩
      have norm := vector_norm hw
      rw [t] at norm
      exact ⟨w 1,w 2,by nlinarith,(quadratic w t).symm.trans zero⟩
    · rintro ⟨u,v,norm,q⟩
      refine ⟨![0,u,v],rfl,?_,?_⟩
      · simp [dotProduct,Fin.sum_univ_three];nlinarith
      · rw [quadratic _ rfl]
        exact q
  rw [eq,unit_null]
  have disc : b^2-4*a*c= -4*(2*s^2-1)*(1-2*x^2) := by
    dsimp [a,b,c]
    linear_combination 8*(1-2*x^2)*unit
  have ordered : 2*s^2-1≤1-2*x^2 := by nlinarith [sq_nonneg y,sq_nonneg z]
  rw [disc]
  constructor
  · intro h
    constructor
    · by_contra! hbad
      have : 0<(2*s^2-1)*(1-2*x^2) := mul_pos (by linarith) (by linarith)
      linarith
    · by_contra! hbad
      have : 0<(2*s^2-1)*(1-2*x^2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
  · rintro ⟨hs,hx⟩
    have : (2*s^2-1)*(1-2*x^2)≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith

/-- For unit relative quaternion coordinates, the two full residuals vanish simultaneously
exactly in the perpendicular-lines region or the region with a zero tangent Rayleigh quotient. -/
private theorem shared_mounting_unit (direct broken midpoint half : Fin 2 → Rotation)
    (c z : Fin 2 → ℝ)
    (twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1)
    (factorD : ∀ n, direct n=midpoint n*(half n)⁻¹)
    (factorB : ∀ n, broken n=midpoint n*half n)
    (block : ∀ n, (half n:Table)=twistBlock (c n) (z n))
    (s x y w : ℝ)
    (unit : s^2+x^2+y^2+w^2=1)
    (r11 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 1=1-2*(x^2+w^2))
    (r12 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 2=2*(y*w-s*x))
    (r21 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 1=2*(y*w+s*x))
    (r22 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 2=1-2*(x^2+y^2)) :
    (∃ input output : Rotation, mountedResidual direct broken input output=0) ↔
      |2*s*x|≤y^2+w^2 ∨ (2*s^2≤1 ∧ 2*x^2≤1) := by
  have facts (n : Fin 2) := block_facts (twist n) (factorD n) (factorB n) (block n)
  rw [residual_zero_iff,blind_iff_lines direct broken midpoint half c z twist factorD factorB block (fun n => (facts n).1) (fun n => (facts n).2),
    lines_either,choose_tangent,perpendicular_tangent_iff s x y w r11 r12 r21 r22,
    zeroTangent_iff s x y w unit r11 r12 r21 r22]


private theorem tangent_block_unit_or_axial_zero (R : Rotation) (s x y z : ℝ)
    (r11 : (R : Table) 1 1 = 1-2*(x^2+z^2))
    (r12 : (R : Table) 1 2 = 2*(y*z-s*x))
    (r21 : (R : Table) 2 1 = 2*(y*z+s*x))
    (r22 : (R : Table) 2 2 = 1-2*(x^2+y^2)) :
    s^2+x^2+y^2+z^2=1 ∨ x=0 := by
  let u := (R : Table) 0 1
  let v := (R : Table) 0 2
  let a := 1-2*(x^2+z^2)
  let b := 2*(y*z-s*x)
  let c := 2*(y*z+s*x)
  let d := 1-2*(x^2+y^2)
  let n := s^2+x^2+y^2+z^2-1
  let r := y^2+z^2
  have hc1 := column_gram R 1 1
  have hc2 := column_gram R 2 2
  have hc3 := column_gram R 1 2
  have e1 : a^2+c^2=1-u^2 := by
    simp [dotProduct,Fin.sum_univ_three,column_apply,r11,r21] at hc1
    linear_combination hc1
  have e2 : b^2+d^2=1-v^2 := by
    simp [dotProduct,Fin.sum_univ_three,column_apply,r12,r22] at hc2
    linear_combination hc2
  have e3 : a*b+c*d= -u*v := by
    simp [dotProduct,Fin.sum_univ_three,column_apply,r11,r12,r21,r22] at hc3
    linear_combination hc3
  have deficient : (1-a^2-c^2)*(1-b^2-d^2)-(a*b+c*d)^2=0 := by
    have h1 : 1-a^2-c^2=u^2 := by linarith
    have h2 : 1-b^2-d^2=v^2 := by linarith
    rw [h1,h2,e3]
    ring
  have expanded :
      (1-a^2-c^2)*(1-b^2-d^2)-(a*b+c*d)^2=16*x^2*n*(x^2*n-r) := by
    dsimp [a,b,c,d,n,r]
    ring
  have small : (a*d-b*c)^2≤1 := by
    have eq : (a*d-b*c)^2=(a^2+c^2)*(b^2+d^2)-(a*b+c*d)^2 := by ring
    rw [eq,e1,e2,e3]
    nlinarith [sq_nonneg u,sq_nonneg v]
  have detBlock : a*d-b*c=1-2*r+4*x^2*n := by
    dsimp [a,b,c,d,n,r]
    ring
  by_cases hx : x=0
  · exact Or.inr hx
  have hxx := pow_ne_zero 2 hx
  have prod : 16*x^2*n*(x^2*n-r)=0 := expanded.symm.trans deficient
  have root := (mul_eq_zero.mp prod)
  left
  rcases root with root|root
  · have e := (mul_eq_zero.mp root).resolve_left (mul_ne_zero (by norm_num) hxx)
    dsimp [n] at e
    linarith only [e]
  · have hr : 0≤r := by dsimp [r]; positivity
    have idet : a*d-b*c=1+2*r := by linarith [detBlock,root]
    rw [idet] at small
    have rz : r=0 := by nlinarith only [small,hr,sq_nonneg r]
    have xn : x^2*n=0 := by linarith only [root,rz]
    have nz := (mul_eq_zero.mp xn).resolve_left hxx
    dsimp [n] at nz
    linarith only [nz]

/-- For arbitrary real parameters representing the four entries of the relative tangent block,
the full tables admit a shared mounting precisely in the perpendicular or mixed region. -/
theorem shared_mounting_all_angles_iff (direct broken midpoint half : Fin 2 → Rotation)
    (c z : Fin 2 → ℝ)
    (twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1)
    (factorD : ∀ n, direct n=midpoint n*(half n)⁻¹)
    (factorB : ∀ n, broken n=midpoint n*half n)
    (block : ∀ n, (half n:Table)=twistBlock (c n) (z n))
    (s x y w : ℝ)
    (r11 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 1=1-2*(x^2+w^2))
    (r12 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 2=2*(y*w-s*x))
    (r21 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 1=2*(y*w+s*x))
    (r22 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 2=1-2*(x^2+y^2)) :
    (∃ input output : Rotation, mountedResidual direct broken input output=0) ↔
      |2*s*x|≤y^2+w^2 ∨ (2*s^2≤1 ∧ 2*x^2≤1) := by
  rcases tangent_block_unit_or_axial_zero ((midpoint 0)⁻¹*midpoint 1) s x y w r11 r12 r21 r22 with unit|hx
  · exact shared_mounting_unit direct broken midpoint half c z twist factorD factorB block
      s x y w unit r11 r12 r21 r22
  · have h : |2*s*x|≤y^2+w^2 := by rw [hx, mul_zero, abs_zero]; positivity
    refine ⟨fun _ => Or.inl h, fun _ => ?_⟩
    have facts (n : Fin 2) := block_facts (twist n) (factorD n) (factorB n) (block n)
    rw [residual_zero_iff,blind_iff_lines direct broken midpoint half c z twist factorD factorB block
      (fun n => (facts n).1) (fun n => (facts n).2), lines_either, choose_tangent,
      perpendicular_tangent_iff s x y w r11 r12 r21 r22]
    exact Or.inl h

end D5.S3.LinearAlgebra.Matrix.TransportTableSigns
