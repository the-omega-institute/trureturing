/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64MatrixEntryHeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least denominator clearing every entry of a two-sheet output is four or eight times its primitive coordinate denominator. -/

import D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

open D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight

/-- Every entry of a rational density matrix becomes integral after multiplication by H. -/
def clears (H : ℕ) (M : State) : Prop := ∀ i j, ∃ z : ℤ, (H:ℚ)*M i j=z

private def triple (K D a b : ℤ) : Prop :=
  8*D ∣ K*(D+b) ∧ 8*D ∣ K*(D-b) ∧ 8*D ∣ K*a

private theorem scaled (K n d : ℤ) (hd : d≠0) :
    (∃ z : ℤ, (K:ℚ)*((n:ℚ)/d)=z) ↔ d ∣ K*n := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    have hz : (d:ℚ)≠0 := by exact_mod_cast hd
    field_simp at h
    exact_mod_cast (show (K:ℚ)*n=d*z by linarith only [h])
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    have hz : (d:ℚ)≠0 := by exact_mod_cast hd
    field_simp
    exact_mod_cast h

private theorem rational_entries (a b : ℤ) (D : ℕ) (hd : 0<D) (i j : Index) :
    output ((a:ℚ)/D) ((b:ℚ)/D) i j =
      (if i.2=j.2 then (if i.1=j.1 then (if i.1 then (D:ℤ)-b else D+b) else a) else 0 : ℤ) /
      (8*(D:ℚ)) := by
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  change (if k=l then (if i=j then (if i then (1-(b:ℚ)/D)/2 else (1+(b:ℚ)/D)/2)
      else ((a:ℚ)/D)/2)/4 else 0) = _
  have nz : (D:ℚ)≠0 := by positivity
  cases i <;> cases j <;> by_cases e : k=l <;>
    simp [e] <;> push_cast <;> field_simp [nz] <;> ring

private theorem entries_iff (H D : ℕ) (hd : 0<D) (a b : ℤ) :
    clears H (output ((a:ℚ)/D) ((b:ℚ)/D)) ↔ triple H D a b := by
  have den : (8*(D:ℤ))≠0 := by positivity
  have red (i j : Index) := rational_entries a b D hd i j
  have eqn (i j : Index) : (∃ z : ℤ, (H:ℚ)*output ((a:ℚ)/D) ((b:ℚ)/D) i j=z) ↔
       8*(D:ℤ) ∣ H*(if i.2=j.2 then (if i.1=j.1 then (if i.1 then (D:ℤ)-b else D+b) else a) else 0) := by
    rw [red]
    convert scaled (H:ℤ) _ (8*(D:ℤ)) den using 1 <;> push_cast <;> rfl
  constructor
  · intro hs
    exact ⟨by simpa using (eqn (false,0) (false,0)).mp (hs _ _),
      by simpa using (eqn (true,0) (true,0)).mp (hs _ _),
      by simpa using (eqn (false,0) (true,0)).mp (hs _ _)⟩
  · rintro ⟨p,m,c⟩ ⟨s,k⟩ ⟨t,l⟩
    apply (eqn _ _).mpr
    cases s <;> cases t <;> by_cases e : k=l <;> simp_all

/-- All three underlying rational entries become integral at a common multiplier. -/
def IntegralEntries (H : ℕ) (X Z : ℚ) : Prop :=
  ∃ s t k : ℤ, (H:ℚ)*(1+Z)/8 = s ∧ (H:ℚ)*(1-Z)/8 = t ∧ (H:ℚ)*X/8 = k

theorem clears_iff_integral_entries (H : ℕ) (X Z : ℚ) : clears H (output X Z) ↔ IntegralEntries H X Z := by
  let D := X.den * Z.den
  let a := X.num * (Z.den : ℤ)
  let b := Z.num * (X.den : ℤ)
  have hD : 0 < D := Nat.mul_pos X.den_pos Z.den_pos
  have hX : (a : ℚ) / (D : ℚ) = X := by
    rw [← Rat.num_div_den X]
    dsimp only [a, D]
    push_cast
    field_simp [show (Z.den : ℚ) ≠ 0 by exact_mod_cast Z.den_pos.ne']
  have hZ : (b : ℚ) / (D : ℚ) = Z := by
    rw [← Rat.num_div_den Z]
    dsimp only [b, D]
    push_cast
    field_simp [show (X.den : ℚ) ≠ 0 by exact_mod_cast X.den_pos.ne']
  rw [← hX, ← hZ, entries_iff H D hD a b]
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have den : (8 * (D : ℤ)) ≠ 0 := by positivity
  have addZ : (H : ℚ) * (1 + (b : ℚ) / D) / 8 = (H : ℚ) * (((D : ℤ) + b : ℤ) / ((8 * (D : ℤ) : ℤ) : ℚ)) := by
    push_cast
    field_simp
  have subZ : (H : ℚ) * (1 - (b : ℚ) / D) / 8 = (H : ℚ) * (((D : ℤ) - b : ℤ) / ((8 * (D : ℤ) : ℤ) : ℚ)) := by
    push_cast
    field_simp
  have crossX : (H : ℚ) * ((a : ℚ) / D) / 8 = (H : ℚ) * ((a : ℚ) / ((8 * (D : ℤ) : ℤ) : ℚ)) := by
    push_cast
    ring
  simp only [triple, IntegralEntries, addZ, subZ, crossX, ← scaled _ _ _ den, exists_and_left,
    exists_and_right]
  rfl

private theorem bezout (a b : ℤ) (D : ℕ) (prim : (a.gcd b).gcd D=1) :
    ∃ x y z : ℤ, a*x+b*y+(D:ℤ)*z=1 := by
  let g := a.gcd b
  have i := Int.gcd_eq_gcd_ab a b
  have j := Nat.gcd_eq_gcd_ab g D
  rw [show g.gcd D=1 from prim] at j
  refine ⟨Int.gcdA a b*Nat.gcdA g D, Int.gcdB a b*Nat.gcdA g D,Nat.gcdB g D,?_⟩
  dsimp [g] at *
  push_cast at j
  linear_combination -j - Nat.gcdA (a.gcd b) D * i

private theorem four_dvd (H D : ℕ) (a b : ℤ) (prim : (a.gcd b).gcd D=1)
    (h : triple H D a b) : (4*(D:ℤ)) ∣ H := by
  obtain ⟨x,y,z,hz⟩ := bezout a b D prim
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := h
  refine ⟨2*w*x+(u-v)*y+(u+v)*z,?_⟩
  have hb : (H:ℤ)*b = 4*D*(u-v) := by linarith only [hu,hv]
  have hd : (H:ℤ)*D = 4*D*(u+v) := by linarith only [hu,hv]
  linear_combination x*hw + y*hb + z*hd - (H:ℤ)*hz

private abbrev half (D : ℕ) (a b : ℤ) : Prop :=
  D%2=1 ∧ b%2=1 ∧ a%2=0

private instance (D : ℕ) (a b : ℤ) : Decidable (half D a b) := by unfold half; infer_instance

/-- The denominator selected by parity for primitive coordinates (a/D,b/D). -/
def height (D : ℕ) (a b : ℤ) : ℕ := if D % 2 = 1 ∧ b % 2 = 1 ∧ a % 2 = 0 then 4 * D else 8 * D

private theorem even_entries (D : ℕ) (a b : ℤ) (prim : (a.gcd b).gcd D=1) :
    (2 ∣ (D:ℤ)+b ∧ 2 ∣ (D:ℤ)-b ∧ 2 ∣ a) ↔ half D a b := by
  obtain ⟨x,y,z,hz⟩ := bezout a b D prim
  have ex : ¬ (2∣(D:ℤ) ∧ 2∣b ∧ 2∣a) := by
    rintro ⟨dd,bb,aa⟩
    have h := dvd_add (dvd_add (dvd_mul_of_dvd_left aa x) (dvd_mul_of_dvd_left bb y))
      (dvd_mul_of_dvd_left dd z)
    rw [hz] at h
    omega
  unfold half
  omega

private theorem two_product (k n : ℤ) : 2∣k*n ↔ 2∣k ∨ 2∣n := by
  exact (show Prime (2:ℤ) by norm_num).dvd_mul

private theorem at_four (D : ℕ) (hd : 0<D) (a b k : ℤ) (prim : (a.gcd b).gcd D=1) :
    triple (4*D*k) D a b ↔ 2∣k ∨ half D a b := by
  have e (n : ℤ) : (8*(D:ℤ)) ∣ (4*D*k)*n ↔ 2∣k ∨ 2∣n := by
    rw [show 8*(D:ℤ)=4*D*2 by ring,show (4*(D:ℤ)*k)*n=(4*D)*(k*n) by ring]
    rw [mul_dvd_mul_iff_left (by positivity : 4*(D:ℤ)≠0),two_product]
  unfold triple
  rw [e,e,e,← even_entries D a b prim]
  tauto

private theorem clears_iff (H D : ℕ) (hd : 0<D) (a b : ℤ) (prim : (a.gcd b).gcd D=1) :
    clears H (output ((a:ℚ)/D) ((b:ℚ)/D)) ↔ height D a b ∣ H := by
  rw [entries_iff H D hd a b,← Int.natCast_dvd_natCast]
  constructor
  · intro ht
    obtain ⟨k,hk⟩ := four_dvd H D a b prim ht
    have parity := (at_four D hd a b k prim).1 (hk ▸ ht)
    by_cases p : half D a b
    · simp only [height,if_pos p,Nat.cast_mul,Nat.cast_ofNat]
      exact ⟨k,hk⟩
    · simp only [height,if_neg p,Nat.cast_mul,Nat.cast_ofNat]
      obtain ⟨l,hl⟩ := parity.resolve_right p
      exact ⟨l,by rw [hk,hl]; ring⟩
  · by_cases p : half D a b
    · simp only [height,if_pos p,Nat.cast_mul,Nat.cast_ofNat]
      rintro ⟨k,hk⟩
      rw [hk]
      exact (at_four D hd a b k prim).2 (Or.inr p)
    · simp only [height,if_neg p,Nat.cast_mul,Nat.cast_ofNat]
      rintro ⟨l,hl⟩
      rw [hl,show 8*(D:ℤ)*l=4*D*(2*l) by ring]
      exact (at_four D hd a b (2*l) prim).2 (Or.inl ⟨l,rfl⟩)

private theorem exact_height_of_gcd (D : ℕ) (hd : 0<D) (a b : ℤ) (prim : (a.gcd b).gcd D=1) :
    IsLeast {H : ℕ | 0<H ∧ clears H (output ((a:ℚ)/D) ((b:ℚ)/D))} (height D a b) := by
  constructor
  · exact ⟨by unfold height; split <;> positivity, (clears_iff _ D hd a b prim).2 (dvd_refl _)⟩
  · intro n hn
    exact Nat.le_of_dvd hn.1 ((clears_iff _ D hd a b prim).1 hn.2)

/-- All natural clearing multipliers and the least positive denominator of the eight-by-eight output.
The integer Bézout certificate expresses primitivity of the coordinate triple. -/
theorem exact_height (D : ℕ) (hd : 0 < D) (a b : ℤ)
    (prim : ∃ u v w : ℤ, a*u + b*v + (D:ℤ)*w = 1) :
    let h := height D a b
    IsLeast {H : ℕ | 0 < H ∧ clears H (output ((a:ℚ)/D) ((b:ℚ)/D))} h ∧
      ∀ H : ℕ, clears H (output ((a:ℚ)/D) ((b:ℚ)/D)) ↔ h ∣ H := by
  obtain ⟨u,v,w,c⟩ := prim
  let g := (a.gcd b).gcd D
  have gab : (g:ℤ) ∣ (a.gcd b : ℤ) := by exact_mod_cast Nat.gcd_dvd_left (a.gcd b) D
  have gd : (g:ℤ) ∣ (D:ℤ) := by exact_mod_cast Nat.gcd_dvd_right (a.gcd b) D
  have ga := gab.trans (Int.gcd_dvd_left a b)
  have gb := gab.trans (Int.gcd_dvd_right a b)
  have h := dvd_add (dvd_add (dvd_mul_of_dvd_left ga u) (dvd_mul_of_dvd_left gb v)) (dvd_mul_of_dvd_left gd w)
  rw [c] at h
  have primitive : (a.gcd b).gcd D = 1 := Nat.dvd_one.mp (show g ∣ 1 by exact_mod_cast h)
  exact ⟨exact_height_of_gcd D hd a b primitive, fun H => clears_iff H D hd a b primitive⟩

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
