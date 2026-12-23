/- GID: D5/S3/QuantumBounds/Designs/TernaryIntegralFrameLengths
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/TernaryIntegralFrameLengths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cardinalities of three-dimensional equal-norm tight integer frames. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-! Equal-norm tight integer frames in the standard three-dimensional Euclidean lattice. -/

open scoped BigOperators
namespace D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths

private abbrev R := ZMod 8
private def oddBit (u : R) : ℕ := u.val % 2
private def evenBit (u : R) : ℕ := 1 - oddBit u

private theorem columnFacts : ∀ a b c : R,
    let s := a^2+b^2+c^2
    ((s=0 ∨ s=4) → oddBit a=0 ∧ oddBit b=0 ∧ oddBit c=0) ∧
    ((s=1 ∨ s=5) → oddBit a + oddBit b + oddBit c = 1 ∧
      s*(oddBit a : R) = a^2 + 2*(a*b+a*c)) ∧
    ((s=2 ∨ s=6) → evenBit a + evenBit b + evenBit c = 1 ∧
      a^2 = 1-(evenBit a : R)+(s-2)*(b*c)) ∧
    ((s=3 ∨ s=7) → 2*(1+a*b+b*c+c*a)=0) := by set_option maxHeartbeats 2000000 in decide

private theorem int_even_of_bit (u : ℤ) (h : oddBit (u : R) = 0) : 2 ∣ u := by
  change ((u : ZMod 8).val % 2) = 0 at h
  have hval := ZMod.val_intCast u (n := 8)
  omega

private def dot {m : ℕ} (a b : Fin m → ℤ) : ℤ := ∑ i, a i * b i

private def norm2 {m : ℕ} (a : Fin m → ℤ) : ℤ := ∑ i, a i ^ 2

private theorem dot_cast {m : ℕ} (a b : Fin m → ℤ) :
    ((dot a b : ℤ) : R) = ∑ i, (a i : R) * (b i : R) := by simp [dot]

private theorem norm_cast {m : ℕ} (a : Fin m → ℤ) :
    ((norm2 a : ℤ) : R) = ∑ i, (a i : R)^2 := by simp [norm2]

private theorem trace_identity {m : ℕ} (a b c : Fin m → ℤ) (n r : ℤ)
    (h : ∀ i, a i^2 + b i^2 + c i^2 = n)
    (ha : norm2 a = r) (hb : norm2 b = r) (hc : norm2 c = r) : 3*r=m*n := by
  have h' := Finset.sum_congr (s₁ := Finset.univ) (g := fun _ : Fin m => n) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h'
  unfold norm2 at ha hb hc
  linarith

private theorem rowOne {m : ℕ} (a b c : Fin m → ℤ) (n r : ℤ)
    (h : ∀ i, a i^2 + b i^2 + c i^2 = n) (hn : (n:R)=1 ∨ (n:R)=5)
    (ha : norm2 a = r) (hab : dot a b = 0) (hac : dot a c = 0) :
    (n:R) * ((∑ i, oddBit (a i : R) : ℕ) : R) = (r:R) := by
  have hZ (i : Fin m) : (a i:R)^2 + (b i:R)^2 + (c i:R)^2 = (n:R) := by simpa using congrArg (fun x : ℤ => (x : R)) (h i)
  have hs (i : Fin m) := ((columnFacts (a i) (b i) (c i)).2.1 (by rw [hZ]; exact hn)).2
  simp_rw [hZ] at hs
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← dot_cast, ← norm_cast,
    ha, hab, hac, Int.cast_zero, add_zero, mul_zero, Nat.cast_sum] at sum ⊢
  exact sum

private theorem rowTwo {m : ℕ} (a b c : Fin m → ℤ) (n r : ℤ)
    (h : ∀ i, a i^2 + b i^2 + c i^2 = n) (hn : (n:R)=2 ∨ (n:R)=6)
    (ha : norm2 a = r) (hbc : dot b c = 0) :
    ((∑ i, evenBit (a i : R) : ℕ) : R) = (m:R) - (r:R) := by
  have hZ (i : Fin m) : (a i:R)^2 + (b i:R)^2 + (c i:R)^2 = (n:R) := by
    simpa using congrArg (fun x : ℤ => (x : R)) (h i)
  have hs (i : Fin m) := ((columnFacts (a i) (b i) (c i)).2.2.1 (by rw [hZ]; exact hn)).2
  simp_rw [hZ] at hs
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hs i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← dot_cast, ← norm_cast, ha, hbc, Int.cast_zero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at sum
  rw [Nat.cast_sum, sum]
  abel

private def ForbiddenLength (m : ℕ) : Prop := m = 5 ∨ m = 7 ∨ m = 10 ∨ m = 13

private theorem count_contra (m A B C : ℕ) (n r : R)
    (hm : ForbiddenLength m) (ht : 3*r=(m:R)*n) (htotal : A+B+C=m)
    (hcase :
       ((n=1 ∨ n=5) ∧ n*(A:R)=r ∧ n*(B:R)=r ∧ n*(C:R)=r) ∨
       ((n=2 ∨ n=6) ∧ (A:R)=(m:R)-r ∧ (B:R)=(m:R)-r ∧ (C:R)=(m:R)-r)) : False := by
  have odd_res : ∀ (n r x y : R), (n=1 ∨ n=5) → 3*r=x*n → n*y=r → y=3*x := by decide
  have even_res : ∀ (n r x y : R), (n=2 ∨ n=6) → 3*r=x*n → y=x-r → y=x*(1-3*n) := by decide
  have lift_eq (K : ℕ) (v : R) (h : (K:R)=v) : K % 8 = v.val := by
    simpa using congrArg ZMod.val h
  rcases hcase with ⟨hn,hA,hB,hC⟩ | ⟨hn,hA,hB,hC⟩
  · replace hA := lift_eq _ _ (odd_res _ _ _ _ hn ht hA)
    replace hB := lift_eq _ _ (odd_res _ _ _ _ hn ht hB)
    replace hC := lift_eq _ _ (odd_res _ _ _ _ hn ht hC)
    rcases hm with rfl|rfl|rfl|rfl <;> norm_num at hA hB hC <;> omega
  · replace hA := lift_eq _ _ (even_res _ _ _ _ hn ht hA)
    replace hB := lift_eq _ _ (even_res _ _ _ _ hn ht hB)
    replace hC := lift_eq _ _ (even_res _ _ _ _ hn ht hC)
    rcases hn with rfl|rfl <;> rcases hm with rfl|rfl|rfl|rfl <;>
      norm_num at hA hB hC <;> omega

private theorem dot_swap {m : ℕ} (a b : Fin m → ℤ) : dot a b = dot b a := by
  simp [dot, mul_comm]

private theorem primitive_forbidden {m : ℕ} (hm : ForbiddenLength m)
    (a b c : Fin m → ℤ) (n r : ℤ)
    (h : ∀ i, a i^2+b i^2+c i^2=n)
    (ha : norm2 a=r) (hb : norm2 b=r) (hc : norm2 c=r)
    (hab : dot a b=0) (hbc : dot b c=0) (hca : dot c a=0) :
    ∀ i, 2 ∣ a i ∧ 2 ∣ b i ∧ 2 ∣ c i := by
  have hZ (i : Fin m) : (a i:R)^2+(b i:R)^2+(c i:R)^2=(n:R) := by
    simpa using congrArg (fun x : ℤ => (x:R)) (h i)
  have ht : 3*(r:R)=(m:R)*(n:R) := by
    simpa using congrArg (fun x : ℤ => (x:R)) (trace_identity a b c n r h ha hb hc)
  have rot (i : Fin m) : b i^2+c i^2+a i^2=n := by rw [← h i]; ring
  have rot' (i : Fin m) : c i^2+a i^2+b i^2=n := by rw [← h i]; ring
  have cases8 : ∀ z : R, (z=0 ∨ z=4) ∨ (z=1 ∨ z=5) ∨ (z=2 ∨ z=6) ∨ (z=3 ∨ z=7) := by decide
  rcases cases8 (n:R) with hz|ho|he|hs
  · intro i
    obtain ⟨A,B,C⟩ := (columnFacts (a i) (b i) (c i)).1 (by rw [hZ]; exact hz)
    exact ⟨int_even_of_bit _ A, int_even_of_bit _ B, int_even_of_bit _ C⟩
  · exfalso
    have hc' (i : Fin m) := ((columnFacts (a i) (b i) (c i)).2.1 (by rw [hZ]; exact ho)).1
    have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hc' i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at total
    exact count_contra _ _ _ _ _ _ hm ht total (Or.inl ⟨ho,
      rowOne a b c n r h ho ha hab ((dot_swap _ _).trans hca),
      rowOne b c a n r rot ho hb hbc ((dot_swap _ _).trans hab),
      rowOne c a b n r rot' ho hc hca ((dot_swap _ _).trans hbc)⟩)
  · exfalso
    have hc' (i : Fin m) := ((columnFacts (a i) (b i) (c i)).2.2.1 (by rw [hZ]; exact he)).1
    have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hc' i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at total
    exact count_contra _ _ _ _ _ _ hm ht total (Or.inr ⟨he,
      rowTwo a b c n r h he ha hbc, rowTwo b c a n r rot he hb hca,
      rowTwo c a b n r rot' he hc hab⟩)
  · exfalso
    have hz (i : Fin m) := (columnFacts (a i) (b i) (c i)).2.2.2 (by rw [hZ]; exact hs)
    have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hz i)
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,← dot_cast,hab,hbc,hca,
      Int.cast_zero, add_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
    rcases hm with rfl|rfl|rfl|rfl <;> revert sum <;> decide

/-- The rows of an integral equal-norm tight frame with column squared norm n. -/
private structure Frame (m n : ℕ) where
  x : Fin m → ℤ
  y : Fin m → ℤ
  z : Fin m → ℤ
  level : ℤ
  col : ∀ i, x i^2 + y i^2 + z i^2 = n
  xx : norm2 x = level
  yy : norm2 y = level
  zz : norm2 z = level
  xy : dot x y = 0
  yz : dot y z = 0
  zx : dot z x = 0

private theorem norm_double {m : ℕ} (x : Fin m → ℤ) :
    norm2 (fun i => 2*x i) = 4*norm2 x := by
  unfold norm2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem dot_double {m : ℕ} (x y : Fin m → ℤ) :
    dot (fun i => 2*x i) (fun i => 2*y i) = 4*dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- On each of the four forbidden lengths every integral frame has zero column norm. -/
private theorem zero_norm_of_forbidden {m n : ℕ} (hm : ForbiddenLength m) (f : Frame m n) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    obtain ⟨x,y,z,l,col,xx,yy,zz,xy,yz,zx⟩ := f
    have ev := primitive_forbidden hm x y z n l col xx yy zz xy yz zx
    let half (w : Fin m → ℤ) := fun i => w i / 2
    have split (w : Fin m → ℤ) (h : ∀ i, 2 ∣ w i) : w = fun i => 2*half w i := by
      funext i
      specialize h i
      dsimp [half]
      omega
    have dx := split x (fun i => (ev i).1)
    have dy := split y (fun i => (ev i).2.1)
    have dz := split z (fun i => (ev i).2.2)
    have four (i : Fin m) : 4*((half x i)^2+(half y i)^2+(half z i)^2) = (n:ℤ) := by
      calc
        _ = (2*half x i)^2+(2*half y i)^2+(2*half z i)^2 := by ring
        _ = _ := by simpa only [← congrFun dx i, ← congrFun dy i, ← congrFun dz i] using col i
    rw [dx,norm_double] at xx
    rw [dy,norm_double] at yy
    rw [dz,norm_double] at zz
    rw [dx,dy,dot_double] at xy
    rw [dy,dz,dot_double] at yz
    rw [dz,dx,dot_double] at zx
    have small : Frame m (n/4) := ⟨half x,half y,half z,norm2 (half x),
      fun i => by have hi := four i; omega, rfl, by omega, by omega,
      by omega, by omega, by omega⟩
    have hpos : 0<m := by rcases hm with rfl|rfl|rfl|rfl <;> decide
    have hi := four ⟨0,hpos⟩
    have h0 := ih (n/4) (by omega) small
    omega


private theorem norm_append {m k : ℕ} (a : Fin m → ℤ) (b : Fin k → ℤ) :
    norm2 (Fin.append a b) = norm2 a + norm2 b := by
  simp [norm2, Fin.sum_univ_add]

private theorem dot_append {m k : ℕ} (a b : Fin m → ℤ) (u v : Fin k → ℤ) :
    dot (Fin.append a u) (Fin.append b v) = dot a b + dot u v := by
  simp [dot, Fin.sum_univ_add]

private def Frame.join {m k n : ℕ} (f : Frame m n) (g : Frame k n) : Frame (m+k) n where
  x := Fin.append f.x g.x
  y := Fin.append f.y g.y
  z := Fin.append f.z g.z
  level := f.level + g.level
  col := Fin.addCases (fun i => by simpa using f.col i) (fun i => by simpa using g.col i)
  xx := by rw [norm_append, f.xx, g.xx]
  yy := by rw [norm_append, f.yy, g.yy]
  zz := by rw [norm_append, f.zz, g.zz]
  xy := by rw [dot_append, f.xy, g.xy, add_zero]
  yz := by rw [dot_append, f.yz, g.yz, add_zero]
  zx := by rw [dot_append, f.zx, g.zx, add_zero]

private def basis : Frame 3 9 :=
  ⟨![3, 0, 0],
   ![0, 3, 0],
   ![0, 0, 3], 9,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def tetrahedron : Frame 4 3 :=
  ⟨![1, 1, -1, -1],
   ![1, -1, 1, -1],
   ![1, -1, -1, 1], 4,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def eleven : Frame 11 9 :=
  ⟨![3, 3, 1, 1, 1, 1, 1, 1, 1, 2, 2],
   ![0, 0, 2, 2, -2, -2, -2, -2, -2, 1, 2],
   ![0, 0, -2, -2, 2, 2, -2, -2, -2, 2, 1], 33,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def sixteen : Frame 16 9 :=
  ⟨![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3],
   ![-2, -2, 2, 2, -2, -2, 2, 2, -2, -2, 2, 2, 0, 0, 0, 0],
   ![-2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, 0, 0, 0, 0], 48,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem extendByBases {m : ℕ} (f : Frame m 9) (k : ℕ) :
    Nonempty (Frame (m+3*k) 9) := by
  induction k with
  | zero => simpa using (show Nonempty (Frame m 9) from ⟨f⟩)
  | succ k ih =>
    obtain ⟨g⟩ := ih
    simpa [Nat.mul_succ, Nat.add_assoc] using
      (show Nonempty (Frame ((m+3*k)+3) 9) from ⟨g.join basis⟩)

/-- The standard Euclidean integral frame length spectrum in dimension three. -/
private theorem length_spectrum {m : ℕ} (hm : 3 ≤ m) :
    (∃ n : ℕ, 0 < n ∧ Nonempty (Frame m n)) ↔ ¬ ForbiddenLength m := by
  constructor
  · rintro ⟨n,hn,⟨f⟩⟩ hbad
    have hz := zero_norm_of_forbidden hbad f
    omega
  · intro hbad
    have h := hbad
    unfold ForbiddenLength at h
    have cases_m : m=4 ∨ m=8 ∨ (∃ k, m=3+3*k) ∨ (∃ k, m=11+3*k) ∨ (∃ k, m=16+3*k) := by
      by_cases h4 : m=4
      · exact Or.inl h4
      by_cases h8 : m=8
      · exact Or.inr (Or.inl h8)
      by_cases h0 : m%3=0
      · exact Or.inr (Or.inr (Or.inl ⟨(m-3)/3, by omega⟩))
      by_cases h2 : m%3=2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(m-11)/3, by omega⟩)))
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(m-16)/3, by omega⟩)))
    rcases cases_m with rfl|rfl|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
    · exact ⟨3,by decide,⟨tetrahedron⟩⟩
    · exact ⟨3,by decide,⟨tetrahedron.join tetrahedron⟩⟩
    · exact ⟨9,by decide,extendByBases basis k⟩
    · exact ⟨9,by decide,extendByBases eleven k⟩
    · exact ⟨9,by decide,extendByBases sixteen k⟩

/-- A synthesis matrix with equal column squared norms and 3 U Uᵀ = mn I. -/
private def IsSynthesis {m n : ℕ} (U : Matrix (Fin 3) (Fin m) ℤ) : Prop :=
  (∀ j, ∑ i, U i j ^ 2 = (n:ℤ)) ∧
    (3:ℤ) • (U * U.transpose) = ((m:ℤ) * (n:ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℤ)

private lemma rowGram {m : ℕ} (U : Matrix (Fin 3) (Fin m) ℤ) (i j : Fin 3) :
    (U * U.transpose) i j = dot (U i) (U j) := by
  rfl

private lemma dot_self {m : ℕ} (a : Fin m → ℤ) : dot a a = norm2 a := by
  simp [dot,norm2,pow_two]

private theorem synthesis_iff {m n : ℕ} :
    (∃ U : Matrix (Fin 3) (Fin m) ℤ, IsSynthesis (n:=n) U) ↔ Nonempty (Frame m n) := by
  constructor
  · rintro ⟨U,col,gram⟩
    have gramAt (i j : Fin 3) :
        3*dot (U i) (U j) = ((m:ℤ)*(n:ℤ)) * (if i=j then 1 else 0) := by
      simpa [Matrix.smul_apply,Matrix.one_apply,rowGram] using
        congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i j) gram
    have diag (i : Fin 3) : 3*norm2 (U i)=(m:ℤ)*(n:ℤ) := by
      simpa [dot_self] using gramAt i i
    have off (i j : Fin 3) (h : i≠j) : dot (U i) (U j)=0 := by
      have h0 := gramAt i j
      simp [h] at h0
      exact h0
    refine ⟨⟨U 0,U 1,U 2,norm2 (U 0),?_,rfl,?_,?_,off 0 1 (by decide),
      off 1 2 (by decide),off 2 0 (by decide)⟩⟩
    · intro j
      simpa [Fin.sum_univ_three,add_assoc] using col j
    · linarith [diag 1,diag 0]
    · linarith [diag 2,diag 0]
  · rintro ⟨f⟩
    let U : Matrix (Fin 3) (Fin m) ℤ := ![f.x,f.y,f.z]
    refine ⟨U,?_,?_⟩
    · intro j
      simpa [Fin.sum_univ_three,U,add_assoc] using f.col j
    · have trace := trace_identity f.x f.y f.z n f.level f.col f.xx f.yy f.zz
      have yx := (dot_swap f.y f.x).trans f.xy
      have zy := (dot_swap f.z f.y).trans f.yz
      have xz := (dot_swap f.x f.z).trans f.zx
      ext i j
      change 3 * dot (U i) (U j) = ((m:ℤ)*(n:ℤ)) * (1 : Matrix (Fin 3) (Fin 3) ℤ) i j
      rw [Matrix.one_apply]
      fin_cases i <;> fin_cases j <;>
        simp [U,dot_self,
          f.xx,f.yy,f.zz,f.xy,f.yz,f.zx,yx,zy,xz,trace]

/-- The frame length spectrum in synthesis-matrix coordinates. -/
theorem result {m : ℕ} (hm : 3 ≤ m) :
    (∃ (n : ℕ) (U : Matrix (Fin 3) (Fin m) ℤ), 0 < n ∧
      (∀ j, ∑ i, U i j ^ 2 = (n : ℤ)) ∧
      (3 : ℤ) • (U * U.transpose) = ((m : ℤ) * (n : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) ↔
      m≠5 ∧ m≠7 ∧ m≠10 ∧ m≠13 := by
  rw [show (m≠5 ∧ m≠7 ∧ m≠10 ∧ m≠13) ↔ ¬ ForbiddenLength m by
    simp [ForbiddenLength]]
  rw [← length_spectrum hm]
  constructor
  · rintro ⟨n,U,hn,h⟩
    exact ⟨n,hn,synthesis_iff.mp ⟨U,h⟩⟩
  · rintro ⟨n,hn,f⟩
    obtain ⟨U,h⟩ := synthesis_iff.mpr f
    exact ⟨n,U,hn,h⟩

end D5.S3.QuantumBounds.Designs.TernaryIntegralFrameLengths
