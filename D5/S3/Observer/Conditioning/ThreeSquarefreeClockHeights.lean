/- GID: D5/S3/Observer/Conditioning/ThreeSquarefreeClockHeights
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ThreeSquarefreeClockHeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coincidence of three marked squarefree prime-clock readings forces equality of the fitted heights. -/
import D5.S3.Weil.PrimeAddress.PrimeLogIndependence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights

abbrev Support := Finset Nat.Primes

/-- The squarefree address with the indicated prime support, allowing the unit address. -/
def address (A : Support) : ℕ := ∏ p ∈ A, (p:ℕ)

structure Clock where
  origin : ℝ
  height : ℝ
  mark : Support → ℤ

/-- A mark contributes an integral half-turn to a reading on the physical circle. -/
def report (clock : Clock) (A : Support) : Circle :=
  Circle.exp (clock.origin+2*clock.height*Real.log (address A)+clock.mark A*Real.pi)

private def bit (S : Support) (p : Nat.Primes) : ℤ := if p∈S then 1 else 0

private theorem log_address (A T : Support) (h : A⊆T) :
    (∑ p ∈ T, (bit A p : ℝ)*Real.log (p:ℕ))=Real.log (address A) := by
  classical
  have sub : (∑ p ∈ A, (bit A p : ℝ)*Real.log (p:ℕ))=
      ∑ p ∈ T, (bit A p : ℝ)*Real.log (p:ℕ) := Finset.sum_subset h (by
    intro p _ hp
    simp [bit,hp])
  rw [←sub, address, Nat.cast_prod, Real.log_prod (by
    intro p _
    exact_mod_cast p.property.ne_zero)]
  apply Finset.sum_congr rfl
  intro p hp
  simp [bit,hp]

private theorem masks (A B C T : Support) (hA : A⊆T) (hB : B⊆T) (hC : C⊆T)
    (ab : A≠B) (ac : A≠C) (bc : B≠C) (k l : ℤ)
    (h : ∀ p∈T, k*(bit B p-bit A p)=l*(bit C p-bit A p)) : k=0 ∧ l=0 := by
  classical
  have allp (p : Nat.Primes) : k*(bit B p-bit A p)=l*(bit C p-bit A p) := by
    by_cases hp : p∈T
    · exact h p hp
    · have na : p∉A := fun h => hp (hA h)
      have nb : p∉B := fun h => hp (hB h)
      have nc : p∉C := fun h => hp (hC h)
      simp [bit,na,nb,nc]
  have fork : k=0 ∨ k=l := by
    by_contra! hh
    apply ab
    ext p
    have e := allp p
    by_cases ha : p∈A <;> by_cases hb : p∈B <;> by_cases hc : p∈C <;>
      simp_all [bit]
  rcases fork with h0 | heq
  · refine ⟨h0,?_⟩
    by_contra hl
    apply ac
    ext p
    have e := allp p
    by_cases ha : p∈A <;> by_cases hc : p∈C <;> simp_all [bit]
  · subst l
    suffices k=0 by exact ⟨this,this⟩
    by_contra hk
    apply bc
    ext p
    have e := sub_left_inj.mp (mul_left_cancel₀ hk (allp p))
    by_cases hb : p∈B <;> by_cases hc : p∈C <;> simp_all [bit]

private theorem logs (A B C : Support) (ab : A≠B) (ac : A≠C) (bc : B≠C)
    (k l : ℤ) (e : k*(Real.log (address B)-Real.log (address A))=
      l*(Real.log (address C)-Real.log (address A))) : k=0 ∧ l=0 := by
  classical
  let T := A∪B∪C
  have ha : A⊆T := fun p hp => by simp [T,hp]
  have hb : B⊆T := fun p hp => by simp [T,hp]
  have hc : C⊆T := fun p hp => by simp [T,hp]
  let w := fun p => k*(bit B p-bit A p)-l*(bit C p-bit A p)
  have weight : ∑ p ∈ T, w p • Real.log (p:ℕ) = 0 := by
    rw [←log_address A T ha,←log_address B T hb,←log_address C T hc] at e
    simp only [mul_sub,Finset.mul_sum] at e
    simp only [w,zsmul_eq_mul,Int.cast_sub,Int.cast_mul,sub_mul,mul_sub,mul_assoc,
      Finset.sum_sub_distrib]
    linarith
  have h := linearIndependent_iff'.mp
    D5.S3.Weil.PrimeAddress.PrimeLogIndependence.prime_log_integer_independence T w weight
  exact masks A B C T ha hb hc ab ac bc k l fun p hp => sub_eq_zero.mp (h p hp)

private theorem winding {u v : Clock} {A : Support} (h : report u A=report v A) :
    ∃ k : ℤ, u.origin-v.origin+2*(u.height-v.height)*Real.log (address A)=k*Real.pi := by
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
  refine ⟨2*n+v.mark A-u.mark A,?_⟩
  push_cast
  linarith

/-- Distinct squarefree addresses on which the two physical circle readings agree
force equality of the real heights despite separate origins and arbitrary half-turn marks. -/
private theorem rigid (u v : Clock) (A B C : Support)
    (ab : A≠B) (ac : A≠C) (bc : B≠C)
    (ea : report u A=report v A) (eb : report u B=report v B) (ec : report u C=report v C) :
    u.height=v.height := by
  obtain ⟨i,hi⟩ := winding ea
  obtain ⟨j,hj⟩ := winding eb
  obtain ⟨k,hk⟩ := winding ec
  by_contra hn
  let H := 2*(u.height-v.height)
  have hH : H≠0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  let a := Real.log (address A)
  let b := Real.log (address B)
  let c := Real.log (address C)
  have eqb : H*(b-a)=((j-i:ℤ):ℝ)*Real.pi := by
    dsimp [H,b,a]; push_cast; linear_combination hj-hi
  have eqc : H*(c-a)=((k-i:ℤ):ℝ)*Real.pi := by
    dsimp [H,c,a]; push_cast; linear_combination hk-hi
  have rel : ((k-i:ℤ):ℝ)*(b-a)=((j-i:ℤ):ℝ)*(c-a) := by
    apply mul_left_cancel₀ hH
    linear_combination ((k-i:ℤ):ℝ)*eqb-((j-i:ℤ):ℝ)*eqc
  obtain ⟨_,hj0⟩ := logs A B C ab ac bc (k-i) (j-i) rel
  rw [hj0] at eqb
  have ba : b-a=0 := (mul_eq_zero.mp (by simpa only [Int.cast_zero,zero_mul] using eqb)).resolve_left hH
  have bad := (logs A B C ab ac bc 1 0 (by change (1:ℤ)*(b-a)=(0:ℤ)*(c-a); simp [ba])).1
  norm_num at bad

/-- A fit compares two independently marked clocks at the three indicated addresses. -/
structure Fit where
  first : Clock
  second : Clock
  a : Support
  b : Support
  c : Support

/-- Equality of all three physical output channels for the supplied fit. -/
def threeMatch (f : Fit) : Prop := report f.first f.a=report f.second f.a ∧
  report f.first f.b=report f.second f.b ∧ report f.first f.c=report f.second f.c

/-- Total chord distance across the three pairs of circle reports. -/
def discrepancy (f : Fit) : NNReal :=
  nndist (report f.first f.a) (report f.second f.a) +
    nndist (report f.first f.b) (report f.second f.b) +
    nndist (report f.first f.c) (report f.second f.c)

/-- Distinct squarefree addresses with three equal marked circle reports determine
the same height for the two clocks, with arbitrary and independent real origins. -/
theorem three_reports_force_height (f : Fit) (ab : f.a≠f.b) (ac : f.a≠f.c) (bc : f.b≠f.c)
    (hm : discrepancy f=0) : f.first.height=f.second.height := by
  have h : threeMatch f := by simpa [discrepancy,threeMatch,and_assoc] using hm
  exact rigid _ _ _ _ _ ab ac bc h.1 h.2.1 h.2.2

end D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights
