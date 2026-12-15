import NativeHopfFour
import NativeHopfCanonical
import NativeHopfQuadrature

namespace NativeHopfFibreRead
open NativeHopfFour NativeHopfRigidity NativeHopfRaw NativeHopfCanonical
open NativeHopfQuadrature NativeWords Quaternion Filter Real
local notation "Q" => Quaternion ℝ
noncomputable section

def oriented (a b c : Q) : ℝ × ℝ := (-(b*c).re,-(a*b*c).re)
def axes (p q : Q) := oriented (H p I) (H p J) (H q J)

theorem blind (p : Q) (x : ℝ) : H (p*rot x) I = H p I := by
  rw [comp]
  have h : H (rot x) I = H 1 I := by
    apply (single (normalized x) (map_one _)).mpr
    ext <;> simp [rot,I]
  rw [h]
  simp [H]

theorem product (p : Q) (hp : normSq p = 1) (u v : Q) :
    H p u * H p v = H p (u*v) := by
  have k : star p*p = 1 := by rw [star_mul_self,hp,coe_one]
  simp only [H,mul_assoc]
  rw [← mul_assoc (star p) p,k,one_mul]

theorem scalar (p : Q) (hp : normSq p = 1) (v : Q) : (H p v).re = v.re := by
  have cyc (u w : Q) : (u*w).re = (w*u).re := by rw [re_mul,re_mul]; ring
  rw [H,cyc,← mul_assoc,star_mul_self,hp,coe_one,one_mul]

theorem channels (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    axes p (p*rot x) = sample g p x := by
  rw [axes,comp,oriented,product p hp,product p hp,product p hp,
    scalar p hp,scalar p hp,coordinates _ _ hp]
  rw [show π*x/128 = 2*(π*x/256) by ring,cos_two_mul',sin_two_mul]
  apply Prod.ext <;> simp [I,J,H,rot] <;>
    nlinarith [sin_sq_add_cos_sq (π*x/256)]

def recovered (S : Finset ℕ) (p : ℕ → Q) (k : ℕ → ℤ) (n : ℕ) :=
  read (axes (p n) (p n * rot (remainder S n + 256*k n)))

theorem recover (S : Finset ℕ) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1)
    (k : ℕ → ℤ) : recovered S p k =ᶠ[atTop] remainder S := by
  filter_upwards [(limit S).abs.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| < 128))] with n hn
  rw [recovered,channels 0 _ (hp n),exactPair _ _ (hp n) _ _ hn]

theorem fibreRH (S : Finset ℕ) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1)
    (k : ℕ → ℤ) : controlled (recovered S p k) ↔ RiemannHypothesis := by
  rw [← speed S]
  have h := recover S p hp k
  constructor <;> rintro ⟨C,hC,b⟩ <;> refine ⟨C,hC,?_⟩ <;>
    filter_upwards [h,b] with n e t
  · rwa [← e]
  · rwa [e]

theorem noSigned (r : ℝ) (hr : 0 < r) :
    ¬ ∃ D : Q → Q → ℝ, ∀ p : Q, normSq p = 1 → ∀ x : ℝ, |x| ≤ r →
      D (H p J) (H (p*rot x) J) = x := by
  rintro ⟨D,h⟩
  have a := h 1 (map_one _) r (abs_of_pos hr).le
  have b := h J (by norm_num [J,normSq_def]) (-r) (by rw [abs_neg,abs_of_pos hr])
  have eq : J * rot (-r) = rot r * J := by
    ext <;> simp [J,rot,mul_neg,neg_div,Real.cos_neg,Real.sin_neg]
  have jj : H J J = J := by ext <;> norm_num [J,H]
  rw [eq,comp,jj] at b
  simp only [one_mul,show H 1 J = J by simp [H]] at a
  linarith

def magnitude (b c : Q) := 128*arccos (-(b*c).re)/π

theorem unsigned (p q : Q) : |read (axes p q)| = magnitude (H p J) (H q J) := by
  unfold NativeHopfQuadrature.read axes oriented magnitude
  dsimp only
  rw [abs_div,abs_of_pos pi_pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<128)]
  split <;> simp [abs_of_nonneg (arccos_nonneg _)]

theorem magnitudeRH (S : Finset ℕ) (p : ℕ → Q) (hp : ∀ n, normSq (p n) = 1)
    (k : ℕ → ℤ) :
    controlled (fun n => magnitude (H (p n) J)
      (H (p n * rot (remainder S n + 256*k n)) J)) ↔ RiemannHypothesis := by
  rw [← fibreRH S p hp k]
  simp only [controlled,recovered,← unsigned,abs_abs]

#print axioms noSigned
#print axioms unsigned
#print axioms magnitudeRH
#print axioms blind
#print axioms channels
#print axioms recover
#print axioms fibreRH
end
end NativeHopfFibreRead
