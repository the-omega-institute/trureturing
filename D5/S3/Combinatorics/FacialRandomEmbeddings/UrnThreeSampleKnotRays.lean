/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSampleKnotRays
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSampleKnotRays
   mirror-E: none(waiver:specified-deficit-ten-three-sample-law)
   anchors: []
   utility: none
   digest: Four even Pell-unit rays classify the arithmetic knots of the three-sample urn chord. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus
import Mathlib.Data.Nat.Sqrt

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.FourPellRays

def unitStep (z : ℤ × ℤ) : ℤ × ℤ :=
  (1574*z.1+15015*z.2, 165*z.1+1574*z.2)

def backStep (z : ℤ × ℤ) : ℤ × ℤ :=
  (1574*z.1-15015*z.2, 1574*z.2-165*z.1)

def ray (seed : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => seed
  | n+1 => unitStep (ray seed n)

def IsSeed (x y : ℤ) : Prop :=
  (x=23 ∧ (y=2 ∨ y= -2)) ∨ (x=296 ∧ (y=31 ∨ y= -31))

def Residue (x : ℤ) : Prop := x % 39 = 23 ∨ x % 39 = 10

lemma inverse_step (z : ℤ × ℤ) : unitStep (backStep z) = z := by
  apply Prod.ext <;> simp only [unitStep,backStep] <;> ring

lemma back_norm (z : ℤ × ℤ) :
    (backStep z).1^2-91*(backStep z).2^2 = z.1^2-91*z.2^2 := by
  simp only [backStep]
  ring

lemma back_residue {x y : ℤ} (hr : Residue x) : Residue (backStep (x,y)).1 := by
  rcases hr with hr | hr
  · right
    change (1574*x-15015*y)%39=10
    omega
  · left
    change (1574*x-15015*y)%39=23
    omega

lemma small_seeds (x y : ℤ) (hx : 0 < x) (hy₁ : -38 ≤ y) (hy₂ : y ≤ 38)
    (hn : x^2-91*y^2=165) (hr : Residue x) : IsSeed x y := by
  have hy : y.natAbs ≤ 38 := by omega
  have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have hsq : x.toNat^2 = 165 + 91*y.natAbs^2 := by
    have hab : ((y.natAbs : ℤ)^2) = y^2 := by
      rcases le_total 0 y with h | h
      · have h' : (y.natAbs : ℤ) = y := by omega
        rw [h']
      · have h' : (y.natAbs : ℤ) = -y := by omega
        rw [h']; ring
    apply Int.ofNat_inj.mp
    push_cast
    push_cast at hab
    rw [hxn,hab]
    linarith only [hn]
  have hsqrt : Nat.sqrt (165+91*y.natAbs^2) = x.toNat := by
    rw [← hsq,Nat.sqrt_eq']
  have hf : x.toNat=16 ∧ y.natAbs=1 ∨ x.toNat=23 ∧ y.natAbs=2 ∨
      x.toNat=68 ∧ y.natAbs=7 ∨ x.toNat=296 ∧ y.natAbs=31 := by
    revert hsqrt hsq
    generalize y.natAbs = z at hy ⊢
    intro hsq hs
    rw [← hs] at hsq ⊢
    interval_cases z <;> revert hsq <;> decide +kernel
  unfold Residue at hr
  unfold IsSeed
  omega

lemma back_step_decreases (x y : ℤ) (hx : 0 < x) (hy : 38 < y)
    (hn : x^2-91*y^2=165) :
    0 < (backStep (x,y)).1 ∧ -38 ≤ (backStep (x,y)).2 ∧
      (backStep (x,y)).2 < y := by
  change 0 < 1574*x-15015*y ∧ -38 ≤ 1574*y-165*x ∧ 1574*y-165*x < y
  have hy₀ : 0 ≤ y := by omega
  have hp₁ : (1574*x)^2-(15015*y)^2 = y^2*91+408783540 := by
    linear_combination 2477476*hn
  have hp₂ : (165*x)^2-(1573*y)^2 = 3146*y^2+4492125 := by
    linear_combination 27225*hn
  have hp₃ : (1574*y+38)^2-(165*x)^2 = y^2+119624*y-4490681 := by
    linear_combination -27225*hn
  have H₁ : 0 < 1574*x-15015*y := by
    by_contra! h
    have k := mul_nonneg (show 0 ≤ 15015*y-1574*x by omega)
      (show 0 ≤ 15015*y+1574*x by omega)
    nlinarith only [hp₁,k,sq_nonneg y]
  have H₂ : -38 ≤ 1574*y-165*x := by
    by_contra! h
    have k := mul_nonneg (show 0 ≤ 165*x-(1574*y+38) by omega)
      (show 0 ≤ 165*x+(1574*y+38) by omega)
    nlinarith only [hp₃,k,sq_nonneg y,hy]
  have H₃ : 1574*y-165*x < y := by
    by_contra! h
    have k := mul_nonneg (show 0 ≤ 1573*y-165*x by omega)
      (show 0 ≤ 1573*y+165*x by omega)
    nlinarith only [hp₂,k,sq_nonneg y]
  exact ⟨H₁,H₂,H₃⟩

/-- Integer descent gives the complete list of reduced seed orbits, without
sqrt(91), real logarithms, or uniqueness of a fundamental Pell unit. -/
theorem four_seed_descent (x y : ℤ) (hx : 0 < x) (hy : -38 ≤ y)
    (hn : x^2-91*y^2=165) (hr : Residue x) :
    ∃ u v n, IsSeed u v ∧ ray (u,v) n = (x,y) := by
  let P := fun a : ℕ => ∀ x y : ℤ, y.toNat = a → 0 < x → -38 ≤ y →
    x^2-91*y^2=165 → Residue x → ∃ u v n, IsSeed u v ∧ ray (u,v) n = (x,y)
  have hall : ∀ a, P a := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro x y ha hx hy hn hr
      by_cases hy₂ : y≤38
      · exact ⟨x,y,0,small_seeds x y hx hy hy₂ hn hr,rfl⟩
      · have hu := back_step_decreases x y hx (by omega) hn
        let z := backStep (x,y)
        have hsmall : z.2.toNat < a := by have hlt : z.2 < y := hu.2.2; omega
        have hnorm : z.1^2-91*z.2^2=165 := (back_norm (x,y)).trans hn
        have hres : Residue z.1 := back_residue hr
        obtain ⟨u,v,n,hs,he⟩ := ih z.2.toNat hsmall z.1 z.2 rfl hu.1 hu.2.1 hnorm hres
        exact ⟨u,v,n+1,hs,by rw [ray,he]; exact inverse_step (x,y)⟩
  exact hall y.toNat x y rfl hx hy hn hr

lemma ray_residue (u v : ℤ) (hs : IsSeed u v) (n : ℕ) :
    (ray (u,v) n).1 % 39 = if n%2=0 then 23 else 10 := by
  induction n with
  | zero =>
    rcases hs with (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> norm_num [ray]
  | succ n ih =>
    simp only [ray, unitStep]
    split at ih <;> split <;> omega

/-- Physical knots x≡23 (mod 39), y≥0 lie on one of four explicit rays
with even unit exponent. The formalized part is integer orbit necessity. -/
theorem four_even_rays (x y : ℤ) (hx : 0 < x) (hy : 0 ≤ y)
    (hn : x^2-91*y^2=165) (hr : x%39=23) :
    ∃ u v n, IsSeed u v ∧ ray (u,v) (2*n) = (x,y) := by
  obtain ⟨u,v,n,hs,he⟩ := four_seed_descent x y hx (by omega) hn (Or.inl hr)
  have hh := ray_residue u v hs n
  rw [he,hr] at hh
  have hn' : n=2*(n/2) := by split at hh <;> omega
  exact ⟨u,v,n/2,hs,by rwa [← hn']⟩

#print axioms four_even_rays


lemma ray_norm (u v : ℤ) (n : ℕ) :
    (ray (u,v) n).1^2-91*(ray (u,v) n).2^2 = u^2-91*v^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ray]
    simp only [unitStep]
    linear_combination ih

/-- The arithmetic knot condition of the urn chord is exactly exhausted
by the four even unit rays, for the actual integer parameters d and s. -/
theorem knot_iff_four_rays (d s : ℕ) :
    knotPoly d s=0 ↔
      ∃ u v n, IsSeed u v ∧ ray (u,v) (2*n) = (39*(d:ℤ)+23,2*(s:ℤ)+3*(d:ℤ)+2) := by
  have hid : (39*(d:ℤ)+23)^2-91*(2*(s:ℤ)+3*(d:ℤ)+2)^2 =
      165-26*(14*(s:ℤ)^2+(42*(d:ℤ)+28)*(s:ℤ)-27*(d:ℤ)*((d:ℤ)+1)) := by ring
  constructor
  · intro h
    unfold knotPoly at h
    have h' : (14*(s:ℤ)^2+(42*(d:ℤ)+28)*(s:ℤ)-27*(d:ℤ)*((d:ℤ)+1))=0 := by
      exact_mod_cast h
    exact four_even_rays _ _ (by omega) (by omega) (by rw [hid,h']; ring) (by omega)
  · rintro ⟨u,v,n,hs,he⟩
    have h := ray_norm u v (2*n)
    rw [he] at h
    have hseed : u^2-91*v^2=165 := by
      rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> norm_num
    simp only at h
    rw [hid,hseed] at h
    unfold knotPoly
    have h' : (14*(s:ℤ)^2+(42*(d:ℤ)+28)*(s:ℤ)-27*(d:ℤ)*((d:ℤ)+1))=0 := by omega
    exact_mod_cast h'

#print axioms knot_iff_four_rays

end D5.S3.Combinatorics.FacialRandomEmbeddings.UrnThreeSamplePlateaus.FourPellRays
