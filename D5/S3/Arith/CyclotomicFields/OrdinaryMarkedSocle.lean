/- GID: D5/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/OrdinaryMarkedSocle
   mirror-E: none(waiver:ordinary-split-golden-marked-socle)
   anchors: []
   utility: none
   digest: A signed base socle and the last additive width detect the remaining marked transfer digit. -/
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace D5.S3.Arith.CyclotomicFields.OrdinaryMarkedSocle

/-- The literal shift attached to multiplication by the odd nilpotent
coordinate on a cyclic width-r carrier. -/
def shift {R : Type*} [Zero R] (r : ℕ) (x : ℕ → R) (i : ℕ) : R :=
  if i = 0 ∨ r ≤ i then 0 else x (i - 1)

/-- Reflection in the centered coordinate changes precisely the odd positions. -/
def reflect {R : Type*} [Ring R] (x : ℕ → R) (i : ℕ) : R := (-1)^i * x i

theorem fixed_shift_support {R : Type*} [Zero R] (r : ℕ) (x : ℕ → R)
    (hout : ∀ i, r ≤ i → x i = 0) (hshift : ∀ i, shift r x i = 0)
    (i : ℕ) (hi : i ≠ r - 1) : x i = 0 := by
  by_cases h : r ≤ i
  · exact hout i h
  · have hlt : i + 1 < r := by omega
    have hz := hshift (i+1)
    simpa [shift, Nat.not_le.mpr hlt] using hz

theorem even_width_marked_zero {R : Type*} [Ring R] (r : ℕ) (x : ℕ → R)
    (hr : Even r) (hout : ∀ i, r ≤ i → x i = 0)
    (hshift : ∀ i, shift r x i = 0) (hreflect : ∀ i, reflect x i = x i)
    (hhalf : ∀ z : R, z + z = 0 → z = 0) : x = 0 := by
  funext i
  change x i = 0
  by_cases h : i = r-1
  · by_cases hr0 : r = 0
    · exact hout i (by omega)
    · obtain ⟨k, hk⟩ := hr
      have hip : i = 2*(k-1)+1 := by omega
      have hs := hreflect i
      have hp : (-1 : R)^i = -1 := by
        rw [hip, pow_succ, pow_mul]
        simp
      rw [reflect,hp,neg_one_mul] at hs
      exact hhalf _ (calc
        x i + x i = -x i + x i := congrArg (fun z => z + x i) hs.symm
        _ = 0 := neg_add_cancel _)
  · exact fixed_shift_support r x hout hshift i h

/-- Under the usual quotient chart of a cyclic module, the top socle
coefficient survives the last layer precisely when its width is unchanged. -/
def truncate {R : Type*} [Zero R] (s : ℕ) (x : ℕ → R) (i : ℕ) : R :=
  if i < s then x i else 0

theorem marked_truncation_iff {R : Type*} [Zero R] (r s : ℕ) (hr : 0 < r)
    (hs : s ≤ r) (x : ℕ → R)
    (hout : ∀ i, r ≤ i → x i = 0) (hshift : ∀ i, shift r x i = 0) :
    truncate s x ≠ 0 ↔ s = r ∧ x (r-1) ≠ 0 := by
  constructor
  · intro h
    by_contra hbad
    apply h
    funext i
    change truncate s x i = 0
    by_cases hi : i = r-1
    · subst i
      by_cases hsr : s = r
      · have hz : x (r-1) = 0 := by by_contra hz; exact hbad ⟨hsr,hz⟩
        simp [truncate,hz]
      · have hnot : ¬ r-1 < s := by omega
        simp [truncate,hnot]
    · simp [truncate,fixed_shift_support r x hout hshift i hi]
  · rintro ⟨he,h⟩ hz
    subst s
    have hv := congrFun hz (r-1)
    exact h (by simpa [truncate,show r-1<r by omega] using hv)

/-- The top class has one possible extra digit; actual extension of the
base marker, not just its order, tests that digit. -/
theorem marked_last_digit {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) (top : B) (base : A) (ext : A →+ B)
    (htrace : ext base = p^(n-1) • top) :
    p^(n-1) • top ≠ 0 ↔ ext base ≠ 0 := by rw [htrace]

/-- The actual trace image and the top exponent force
the marker transfer to factor through the base mod-p class group. -/
theorem extension_kills_base_digit {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) (J : A →+ B)
    (himage : ∀ a, ∃ b, J a = p^(n-1) • b)
    (hexp : ∀ b : B, p^n • b = 0) (hn : 0 < n) (a : A) :
    J (p • a) = 0 := by
  obtain ⟨b,hb⟩ := himage a
  rw [map_nsmul, hb, ← mul_nsmul, ← pow_succ]
  simpa [show n-1+1=n by omega] using hexp b

/-- A surjective extension onto the next p-multiple maps the final
additive layer onto the next final additive layer. -/
theorem last_layer_surjects {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p n : ℕ) (J : A →+ B)
    (himage : ∀ b : B, ∃ a : A, J a = p • b) (hn : 0 < n) (b : B) :
    ∃ a : A, J (p^(n-1) • a) = p^n • b := by
  obtain ⟨a,ha⟩ := himage b
  refine ⟨a,?_⟩
  rw [map_nsmul,ha,← mul_nsmul, Nat.mul_comm, ← pow_succ]
  simp [show n-1+1=n by omega]

/-- Exact exponent readout through the first v layers: two successive
power multiplications combine to the actual upper exponent test. -/
theorem marked_exponent_transfer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (p n v i : ℕ) (top : B) (base : A) (J : A →+ B)
    (hJ : J base = p^(n-v) • top) :
    p^i • J base = 0 ↔ p^(n-v+i) • top = 0 := by
  rw [hJ, ← mul_nsmul, ← pow_add]

#print axioms fixed_shift_support
#print axioms even_width_marked_zero
#print axioms marked_truncation_iff
#print axioms marked_last_digit
#print axioms extension_kills_base_digit
#print axioms last_layer_surjects
#print axioms marked_exponent_transfer

end D5.S3.Arith.CyclotomicFields.OrdinaryMarkedSocle
