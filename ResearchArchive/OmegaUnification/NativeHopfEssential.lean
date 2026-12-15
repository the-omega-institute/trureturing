import NativeHopfSamples
namespace NativeHopfEssential
open NativeWords NativeHopfTruncate NativeHopfFinitePhase NativeHopfLogPhase
open NativeHopfQuadrature Real Quaternion
noncomputable section

theorem monoCut (u v : ℕ → ℝ) (h : ∀ n, 0 < n → u n ≤ v n) (n : ℕ) (hn : 0 < n)
    (J : ℕ) : cut u J n ≤ cut v J n := by
  induction J generalizing n with
  | zero => exact le_rfl
  | succ J ih => exact add_le_add (h n hn) (ih (2*n) (by omega))

theorem strictCut (u v : ℕ → ℝ) (h : ∀ n, 0 < n → u n ≤ v n) (n : ℕ) (hn : 0 < n)
    (J i : ℕ) (hi : i < J) (e : u (2^i*n) < v (2^i*n)) : cut u J n < cut v J n := by
  induction J generalizing i n with
  | zero => omega
  | succ J ih =>
    rw [cut,cut]
    cases i with
    | zero =>
      simp only [pow_zero,one_mul] at e
      exact add_lt_add_of_lt_of_le e (monoCut u v h _ (by omega) J)
    | succ i =>
      rw [pow_succ,mul_assoc] at e
      exact add_lt_add_of_le_of_lt (h _ hn) (ih _ (by omega) i (by omega) e)

def sums (J : ℕ) (u : ℕ → ℝ) := cut u J

theorem spread (u v : ℕ → ℝ) (h : ∀ n, 0 < n → u n ≤ v n) (j d : ℕ) :
    (∀ n, 0 < n → (sums (j+1))^[d] u n ≤ (sums (j+1))^[d] v n) ∧
    ∀ n, 0 < n → ∀ i ≤ d*j, u (2^i*n) < v (2^i*n) →
      (sums (j+1))^[d] u n < (sums (j+1))^[d] v n := by
  induction d with
  | zero =>
    refine ⟨h,?_⟩
    intro n _ i hi e
    have : i = 0 := by simpa using hi
    simpa [this] using e
  | succ d ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨fun n hn => monoCut _ _ ih.1 n hn _,?_⟩
    intro n hn i hi e
    rw [Nat.succ_mul] at hi
    apply strictCut _ _ ih.1 n hn _ (min j i) (by omega)
    apply ih.2 _ (by positivity) (i-min j i) (by omega)
    rw [← mul_assoc,← pow_add,show i-min j i+min j i=i by omega]
    exact e

theorem alt (d n : ℕ) (f : ℕ → ℝ)
    (h : ∀ i, 0 ≤ (-1:ℝ)^i*f (2^i*n)) :
    ∀ i, 0 ≤ (-1:ℝ)^i*(delta2^[d]) f (2^i*n) ∧
      ∀ k, i ≤ k → k ≤ i+d → 0 < (-1:ℝ)^k*f (2^k*n) →
        0 < (-1:ℝ)^i*(delta2^[d]) f (2^i*n) := by
  induction d with
  | zero =>
    intro i
    refine ⟨h i,?_⟩
    intro k a b t
    rwa [show k=i by omega] at t
  | succ d ih =>
    intro i
    have e : (-1:ℝ)^i*(delta2^[d+1]) f (2^i*n) =
        (-1:ℝ)^i*(delta2^[d]) f (2^i*n) + (-1:ℝ)^(i+1)*(delta2^[d]) f (2^(i+1)*n) := by
      rw [Function.iterate_succ_apply',delta2,pow_succ' (2:ℕ),mul_assoc (2:ℕ),pow_succ]
      ring
    rw [e]
    refine ⟨add_nonneg (ih i).1 (ih (i+1)).1,?_⟩
    intro k a b t
    by_cases c : k ≤ i+d
    · exact add_pos_of_pos_of_nonneg ((ih i).2 k a c t) (ih (i+1)).1
    · exact add_pos_of_nonneg_of_pos (ih i).1 ((ih (i+1)).2 k (by omega) (by omega) t)

def prim (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else prim f (n/2) - f (n/2)
termination_by n
decreasing_by omega

theorem peak (d : ℕ) : ∃ f : ℕ → ℝ, ∀ n, 0 < n → (delta2^[d]) f n = 64 := by
  induction d with
  | zero => exact ⟨fun _ => 64,fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨prim f,fun n hn => ?_⟩
    have t (m : ℕ) (hm : 0 < m) : delta2 (prim f) m = f m := by
      have z : prim f (2*m) = prim f m - f m := by
        rw [prim,ite_eq_right (by omega : 2*m ≠ 0),show 2*m/2 = m by omega]
      rw [delta2,z]; ring
    have u (j m : ℕ) (hm : 0 < m) : (delta2^[j]) (delta2 (prim f)) m = (delta2^[j]) f m := by
      induction j generalizing m with
      | zero => exact t m hm
      | succ j hi =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',delta2,delta2,
          hi m hm,hi (2*m) (by omega)]
    rw [Function.iterate_succ_apply,u d n hn,h n hn]
def y (f : ℕ → ℝ) := view f (fun _ => 0) (fun _ => 0) (fun _ => 1)
def folded (f : ℕ → ℝ) (n : ℕ) := 128*arcsin (sin (π*f n/128))/π

theorem formula (d J : ℕ) (f : ℕ → ℝ) :
    estimate d (y f) J = (sums J)^[d+2] (folded ((delta2^[d]) f)) := by
  have e (r : ℕ) (w : ℕ → ℝ) :
      finiteRead r (y w) J = (sums J)^[r] (folded ((delta2^[r]) w)) := by
    induction r generalizing w with
    | zero =>
      funext n
      simp [finiteRead,decode,y,view,coordinates _ _ (map_one _),folded]
    | succ r ih =>
      have z : turn (y w) = y (delta2 w) := by
        unfold y
        rw [step _ _ _ _ (fun _ => map_one _)]
        rw [show delta2 (fun _ => 0) = fun _ => 0 by funext m; simp [delta2]]
      simp only [finiteRead,z,ih,Function.iterate_succ_apply' (sums J),Function.iterate_succ_apply delta2]
      rfl
  rw [estimate,e,Function.iterate_succ_apply',Function.iterate_succ_apply' (sums J) d]
  rfl

theorem necessary (d j n k : ℕ) (hn : 0 < n) (hk : k ≤ (d+2)*(j+1)-2) :
    ∃ f w : ℕ → ℝ, (∀ m, m ≠ 2^k*n → y w m = y f m) ∧
      estimate d (y w) (j+1) n < estimate d (y f) (j+1) n := by
  obtain ⟨f,hf⟩ := peak d
  let i := k-d
  let u := fun m : ℕ => if m = 2^k*n then (-1:ℝ)^k else 0
  have pos : 0 < (-1:ℝ)^k*u (2^k*n) := by
    simp only [u,ite_true,← sq]
    positivity
  have sign (a : ℕ) : 0 ≤ (-1:ℝ)^a*u (2^a*n) := by
    by_cases h : 2^a*n = 2^k*n
    · have e : a = k := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
        (Nat.eq_of_mul_eq_mul_right hn h)
      subst a
      exact pos.le
    · simp [u,h]
  let c := (delta2^[d]) u (2^i*n)
  have hc : c ≠ 0 := by
    have t := (alt d n u sign i).2 k (by unfold i; omega) (by unfold i; omega) pos
    exact right_ne_zero_of_mul (ne_of_gt t)
  let t := -64/c
  let w := fun m => f m + t*u m
  have lin (r m : ℕ) : (delta2^[r]) w m = (delta2^[r]) f m + t*(delta2^[r]) u m := by
    induction r generalizing m with
    | zero => rfl
    | succ r ih =>
      simp only [Function.iterate_succ_apply',delta2,ih]
      ring
  have top (m : ℕ) (hm : 0 < m) : folded ((delta2^[d]) f) m = 64 := by
    rw [folded,hf m hm,show π*64/128 = π/2 by ring,sin_pi_div_two,arcsin_one]
    field_simp
    ring
  refine ⟨f,w,fun m hm => ?_,?_⟩
  · simp [y,view,w,u,hm]
  rw [formula,formula]
  have bound (m : ℕ) (hm : 0 < m) :
      folded ((delta2^[d]) w) m ≤ folded ((delta2^[d]) f) m := by
    rw [top m hm,folded,div_le_iff₀ pi_pos]
    linarith [arcsin_le_pi_div_two (sin (π*(delta2^[d]) w m/128))]
  apply (spread _ _ bound j (d+2)).2 n hn i
  · rw [Nat.mul_succ] at hk
    unfold i
    omega
  · have z : (delta2^[d]) w (2^i*n) = 0 := by
      rw [lin,hf _ (by positivity)]
      change (64:ℝ) + -64/c*c = 0
      rw [div_mul_cancel₀ _ hc]
      ring
    rw [top _ (by positivity),folded,z]
    norm_num

#print axioms necessary
#print axioms spread
end
end NativeHopfEssential
