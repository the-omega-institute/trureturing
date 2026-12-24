/- GID: D5/S3/Combinatorics/Polycubes/FourPatternParityFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourPatternParityFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An exact star criterion for the maximal parity loss on four mixed patterns. -/
import D5.S3.Combinatorics.Polycubes.FourRowParityFill
import D5.S3.Combinatorics.Polycubes.FourPatternStar

/-! Omega original. Parity loss for four minimal feasible sets on four mixed groups. -/
set_option autoImplicit false
open Finset
open D5.S3.Combinatorics.Polycubes.FourPatternStar
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MembershipParityFill

open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

private theorem nearby (l u t : ℤ) (hp : (u-l) % 2 = 0)
    (hl : l ≤ t) (hu : t ≤ u) :
    ∃ v, parityOK l u v ∧ t-1 ≤ v ∧ v ≤ t+1 := by
  refine ⟨l+2*((t-l+1)/2), ?_⟩
  unfold parityOK
  omega

private theorem singleton_lower (e r L H : ℤ) (hr : e ≤ r)
    (hLH : L ≤ H) (heL : e ≤ L)
    (t a b c d : ℝ) (ha : (L : ℝ) ≤ a)
    (hc : (e : ℝ) ≤ c) (hd : (e : ℝ) ≤ d)
    (s₁ : t ≤ a-b-c-d) (s₂ : t ≤ -a+b-c-d)
    (s₃ : t ≤ -a-b+c-d) :
    ∃ x y : ℤ, parityOK L H x ∧ parityOK e r y ∧
      t ≤ (x : ℝ) - 3*y ∧ t ≤ -(x : ℝ) - y := by
  have ht : t ≤ -(L : ℝ)-(e : ℝ) := by linarith
  have heL' : (e : ℝ) ≤ L := by exact_mod_cast heL
  refine ⟨L,e,⟨le_rfl, hLH, by simp⟩,⟨le_rfl,hr,by simp⟩,?_⟩
  constructor <;> linarith

private theorem complements (e r L H : ℤ) (hr : e ≤ r) (hp : (r-e) % 2 = 0)
    (hpX : (H-L) % 2 = 0) (hH : r ≤ H) (hLH : L ≤ H)
    (t a b c d : ℝ) (ha : (L : ℝ) ≤ a)
    (hb : b ≤ r) (hc : c ≤ r) (hd : d ≤ r)
    (s₁ : t ≤ -a+b+c+d) (s₂ : t ≤ a-b+c+d)
    :
    ∃ x y : ℤ, parityOK L H x ∧ parityOK e r y ∧
      t - 1 ≤ -(x : ℝ) + 3*y ∧ t - 1 ≤ (x : ℝ) + y := by
  have ht : t ≤ 2*(r : ℝ) := by linarith [s₁,s₂]
  have htL : t ≤ 3*(r : ℝ)-L := by linarith
  by_cases h : r < L
  · refine ⟨L,r,⟨le_rfl,hLH,by simp⟩,⟨hr,le_rfl,hp⟩,?_⟩
    have h' : (r : ℝ) < L := by exact_mod_cast h
    constructor <;> linarith
  obtain ⟨x,hx,hx₁,hx₂⟩ := nearby L H r hpX (by omega) hH
  refine ⟨x,r,hx,⟨hr,le_rfl,hp⟩,?_⟩
  have h₁ : (r : ℝ)-1 ≤ x := by exact_mod_cast hx₁
  have h₂ : (x : ℝ) ≤ (r : ℝ)+1 := by exact_mod_cast hx₂
  constructor <;> linarith

private theorem triangle_leaf (e r L H : ℤ) (he : 0 ≤ e) (hr : 2*e ≤ r)
    (hp : (r-e) % 2 = 0) (hLH : L ≤ H) (heL : e ≤ L)
    (t a b c d : ℝ) (hb : (L : ℝ) ≤ b)
    (s₁ : t ≤ -a-b+c+d) (s₄ : t ≤ a-b-c-d) :
    ∃ x : ℤ, parityOK e r x ∧ parityOK L H L ∧ parityOK e r e ∧
      t - 1 ≤ -(x : ℝ) - L + 2*e ∧ t - 1 ≤ -(x : ℝ) + L ∧
      t - 1 ≤ (x : ℝ) - L - 2*e := by
  obtain ⟨x,hx,hx₁,hx₂⟩ := nearby e r (2*e) hp (by omega) hr
  have ht : t ≤ -(L : ℝ) := by linarith [hb,s₁,s₄]
  have h₁ : 2*(e : ℝ)-1 ≤ x := by exact_mod_cast hx₁
  have h₂ : (x : ℝ) ≤ 2*(e : ℝ)+1 := by exact_mod_cast hx₂
  have h₃ : (e : ℝ) ≤ L := by exact_mod_cast heL
  exact ⟨x,hx,⟨le_rfl,hLH,by simp⟩,⟨le_rfl,by omega,by simp⟩,by linarith,by linarith,by linarith⟩

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill

namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

private def Roundable (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows) (δ : ℝ := 1) : Prop :=
  ∀ t : ℝ, ∀ x, Bounds r n x → (∀ S ∈ R, t ≤ RowScore S x) →
    ∃ z, GoodGrid r n z ∧ ∀ S ∈ R, t - δ ≤ RowScore S (fun i => z i)

private theorem symmetric (R : FourPatterns.Rows) (p : Equiv.Perm (Fin 4))
    (hp : FourPatterns.liftRows p R = R) (r : ℕ) (n : Fin 4 → ℕ)
    {δ : ℝ} (h : Roundable r (n ∘ p) R δ) : Roundable r n R δ := by
  intro t x hx hs
  have hscore (S : Finset (Fin 4)) (v : Fin 4 → ℝ) :
      RowScore S (v ∘ p) = RowScore (S.image p) v := by
    unfold RowScore
    rw [← Equiv.sum_comp p (fun i => (if i ∈ S.image p then (1 : ℝ) else -1) * v i)]
    simp [mem_image, p.injective.eq_iff]
  obtain ⟨z,hz,hzrows⟩ := h t (x ∘ p) (fun i => hx (p i)) (by
    intro S hS
    rw [hscore]
    apply hs
    rw [← hp]
    exact mem_image_of_mem _ hS)
  refine ⟨z ∘ p.symm, fun i => ?_, fun S hS => ?_⟩
  · simpa [Function.comp_def] using hz (p.symm i)
  · rw [← hp] at hS
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    rw [← hscore]
    simpa [Function.comp_def] using hzrows U hU

private theorem grid_small (r : ℕ) (hr : r < 2) (n : Fin 4 → ℕ) (R : FourPatterns.Rows) :
    Roundable r n R := by
  intro t x hx hs
  have h : r%2 = r := by omega
  let z (i : Fin 4) : ℤ := n i * (r : ℤ)
  refine ⟨z,fun i => ?_,fun S hS => ?_⟩
  · simp [parityOK,z,h]
  · have heq : (fun i => (z i : ℝ)) = x := by
      funext i
      have hi := hx i
      rw [h] at hi
      exact le_antisymm hi.1 hi.2
    rw [heq]
    linarith [hs S hS]

private theorem row_expr (S : Finset (Fin 4)) (v : Fin 4 → ℝ) :
    RowScore S v =
      (if 0 ∈ S then v 0 else -v 0) + (if 1 ∈ S then v 1 else -v 1) +
      (if 2 ∈ S then v 2 else -v 2) + (if 3 ∈ S then v 3 else -v 3) := by
  simp only [RowScore, Fin.sum_univ_four, ite_mul, one_mul, neg_one_mul]

private theorem endpoints (r k : ℕ) (hk : 0 < k) :
    (r%2 : ℕ) ≤ k * (r%2) ∧ r ≤ k*r ∧
      (k : ℤ) * (r%2 : ℕ) ≤ k * (r : ℤ) ∧
      ((k : ℤ) * (r : ℤ) - k * (r%2 : ℕ)) % 2 = 0 := by
  refine ⟨Nat.le_mul_of_pos_left _ hk, Nat.le_mul_of_pos_left _ hk, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  · rw [span k r]
    omega

private theorem round_singletons (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 0) (h1 : n 1 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.singletonRows 0 := by
  intro t x hx hs
  obtain ⟨hL,_,hLH,_⟩ := endpoints r (n 0) hn
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h1,h2,h3, Nat.cast_one, one_mul] at h₁ h₂ h₃
  have a := hs {0} (by decide)
  have b := hs {1} (by decide)
  have c := hs {2} (by decide)
  have d := hs {3} (by decide)
  simp only [row_expr] at a b c d
  norm_num at a b c d
  obtain ⟨u,v,hu,hv,hx₀,hx₁⟩ := singleton_lower (r%2) r ((n 0 : ℤ) * (r%2 : ℕ))
    (n 0 * (r : ℤ)) (by omega) hLH (by exact_mod_cast hL)
    t (x 0) (x 1) (x 2) (x 3) h₀.1 h₂.1 h₃.1 (by linarith) (by linarith) (by linarith)
  refine ⟨![u,v,v,v], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h1,h2,h3,Int.natCast_emod] at hu hv ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.singletonRows, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill


namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

/-- Balance the two singleton coordinates around the sum of the end groups.
Their difference can be kept within two while the sum is within one. -/
private theorem tail_outer (e r A B C D : ℤ) (he : 0 ≤ e) (hr : 2*e ≤ r)
    (hp : (r-e) % 2 = 0) (hC : e ≤ C)
    (hAB : A ≤ B) (hCD : C ≤ D) (hB : r ≤ B)
    (hpX : (B-A) % 2 = 0)
    (t a b c d : ℝ) (ha : (A : ℝ) ≤ a)
    (hb : b ≤ r) (hc : c ≤ r) (hd : (C : ℝ) ≤ d)
    (s₁ : t ≤ a+b-c-d)
    (s₃ : t ≤ -a+b+c-d) (s₄ : t ≤ a-b-c+d) :
    ∃ x y z : ℤ, parityOK A B x ∧ parityOK e r y ∧ parityOK e r z ∧
      parityOK C D C ∧
      t - 1 ≤ (x : ℝ)+y-z-C ∧ t - 1 ≤ (x : ℝ)-y+z-C ∧
      t - 1 ≤ -(x : ℝ)+y+z-C ∧ t - 1 ≤ (x : ℝ)-y-z+C := by
  have hzero : t ≤ 0 := by linarith [s₃,s₄]
  have hcatch : t ≤ (r : ℝ)-C := by linarith [s₁,s₃]
  have hlower : t ≤ 2*(r : ℝ)-A-C := by linarith
  have hce : parityOK C D C := ⟨le_rfl,hCD,by simp⟩
  have hrr : parityOK e r r := ⟨by omega,le_rfl,hp⟩
  by_cases h : r ≤ A ∧ 2*r < A+C
  · have h₁ : (r : ℝ) ≤ A := by exact_mod_cast h.1
    have h₂ : 2*(r : ℝ) < (A : ℝ)+C := by exact_mod_cast h.2
    exact ⟨A,r,r,⟨le_rfl,hAB,by simp⟩,hrr,hrr,hce,by linarith,by linarith,
      by linarith,by linarith⟩
  by_cases h' : r ≤ C ∧ A ≤ r
  · obtain ⟨x,hx,hx₁,hx₂⟩ := nearby A B r hpX h'.2 hB
    have h₁ : (r : ℝ)-1 ≤ x := by exact_mod_cast hx₁
    have h₂ : (x : ℝ) ≤ (r : ℝ)+1 := by exact_mod_cast hx₂
    have h₃ : (r : ℝ) ≤ C := by exact_mod_cast h'.1
    exact ⟨x,r,r,hx,hrr,hrr,hce,by linarith,by linarith,by linarith,by linarith⟩
  have hx : ∃ x, parityOK A B x ∧ C+1 ≤ x ∧ x+C ≤ 2*r := by
    by_cases hAC : C < A
    · exact ⟨A,⟨le_rfl,hAB,by simp⟩,by omega,by omega⟩
    · refine ⟨A+2*((C+2-A)/2), ?_⟩
      unfold parityOK
      omega
  obtain ⟨x,hx,hxc,hxr⟩ := hx
  let y := e+2*((x+C-2*e+1)/4)
  let z := e+2*((x+C-2*e+3)/4)
  have hy : parityOK e r y := by unfold y parityOK; omega
  have hz : parityOK e r z := by unfold z parityOK; omega
  have hsum : x+C-1 ≤ y+z ∧ y+z ≤ x+C+1 := by dsimp [y,z]; omega
  have hgap : y ≤ z ∧ z ≤ y+2 := by dsimp [y,z]; omega
  have h₁ : (C : ℝ)+1 ≤ x := by exact_mod_cast hxc
  have h₂ : (x : ℝ)+C-1 ≤ (y : ℝ)+z := by exact_mod_cast hsum.1
  have h₃ : (y : ℝ)+z ≤ (x : ℝ)+C+1 := by exact_mod_cast hsum.2
  have h₄ : (y : ℝ) ≤ z := by exact_mod_cast hgap.1
  have h₅ : (z : ℝ) ≤ (y : ℝ)+2 := by exact_mod_cast hgap.2
  exact ⟨x,y,z,hx,hy,hz,hce,by linarith,by linarith,by linarith,by linarith⟩

private theorem tail_inner (e r L H : ℤ) (he : 0 ≤ e) (hr : 2*e ≤ r)
    (hp : (r-e) % 2 = 0) (hL : e ≤ L) (hLH : L ≤ H)
    (t a b c d : ℝ) (ha : a ≤ r) (hb : (L : ℝ) ≤ b)
    (s₂ : t ≤ a-b+c-d) (s₃ : t ≤ -a+b+c-d) (s₄ : t ≤ a-b-c+d) :
    ∃ z : ℤ, parityOK e r z ∧ parityOK L H L ∧ parityOK e r r ∧ parityOK e r e ∧
      t - 1 ≤ (r : ℝ)+L-z-e ∧ t - 1 ≤ (r : ℝ)-L+z-e ∧
      t - 1 ≤ -(r : ℝ)+L+z-e ∧ t - 1 ≤ (r : ℝ)-L-z+e := by
  have hzero : t ≤ 0 := by linarith [s₃,s₄]
  have ht : t ≤ (r : ℝ)-L := by linarith [s₂,s₄]
  have hLgrid : parityOK L H L := ⟨le_rfl,hLH,by simp⟩
  have hrr : parityOK e r r := ⟨by omega,le_rfl,hp⟩
  have hee : parityOK e r e := ⟨le_rfl,by omega,by simp⟩
  have hL' : (e : ℝ) ≤ L := by exact_mod_cast hL
  by_cases h : r < L
  · have h₁ : (r : ℝ) < L := by exact_mod_cast h
    have h₂ : (e : ℝ) ≤ r := by exact_mod_cast (show e ≤ r by omega)
    exact ⟨e,hee,hLgrid,hrr,hee,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨z,hz,hz₁,hz₂⟩ := nearby e r (r+e-L) hp (by omega) (by omega)
  have h₁ : (r : ℝ)+e-L-1 ≤ z := by exact_mod_cast hz₁
  have h₂ : (z : ℝ) ≤ (r : ℝ)+e-L+1 := by exact_mod_cast hz₂
  have h₃ : (e : ℝ) ≤ z := by exact_mod_cast hz.1
  exact ⟨z,hz,hLgrid,hrr,hee,by linarith,by linarith,by linarith,by linarith⟩


private theorem round_complements (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 0) (h1 : n 1 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.tripleRows := by
  intro t x hx hs
  let e : ℤ := (r % 2 : ℕ)
  let L : ℤ := n 0 * e
  let H : ℤ := n 0 * (r : ℤ)
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 0) hn
  have hL : e ≤ L := by
    dsimp only [e,L]
    exact_mod_cast hL₀
  have hH : (r : ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h1,h2,h3, Nat.cast_one, one_mul] at h₀ h₁ h₂ h₃
  have s0 := hs {1,2,3} (by decide)
  have s1 := hs {0,2,3} (by decide)
  have s2 := hs {0,1,3} (by decide)
  have s3 := hs {0,1,2} (by decide)
  norm_num [row_expr] at s0 s1 s2 s3
  obtain ⟨u,v,hu,hv,hx₀,hx₁⟩ := complements e r L H (by omega) (by omega) hpX hH hLH
    t (x 0) (x 1) (x 2) (x 3) h₀.1 h₁.2 h₂.2 h₃.2 (by linarith) (by linarith)
  refine ⟨![u,v,v,v], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h1,h2,h3,Int.natCast_emod,e,L,H] at hu hv ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.tripleRows, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem round_triangle_leaf (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 1) (h0 : n 0 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.triangleAndSingleton := by
  intro t x hx hs
  let e : ℤ := (r % 2 : ℕ)
  let L : ℤ := n 1 * e
  let H : ℤ := n 1 * (r : ℤ)
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 1) hn
  have hL : e ≤ L := by
    dsimp only [e,L]
    exact_mod_cast hL₀
  have hH : (r : ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h0,h2,h3, Nat.cast_one, one_mul] at h₀ h₁ h₂ h₃
  have s0 := hs {2,3} (by decide)
  have s1 := hs {1,3} (by decide)
  have s2 := hs {1,2} (by decide)
  have s3 := hs {0} (by decide)
  norm_num [row_expr] at s0 s1 s2 s3
  obtain ⟨u,hu,hLgrid,hegrid,hx₀,hx₁,hx₂⟩ := triangle_leaf e r L H (by omega) (by omega) (by omega) hLH hL
    t (x 0) (x 1) (x 2) (x 3) h₁.1 (by linarith) (by linarith)
  refine ⟨![u,L,e,e], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h0,h2,h3,Int.natCast_emod,e,L,H] at hu hLgrid hegrid ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.triangleAndSingleton, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem round_tail_inner (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn : 0 < n 1) (h0 : n 0 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Roundable r n FourPatterns.triangleAndTail := by
  intro t x hx hs
  let e : ℤ := (r % 2 : ℕ)
  let L : ℤ := n 1 * e
  let H : ℤ := n 1 * (r : ℤ)
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 1) hn
  have hL : e ≤ L := by
    dsimp only [e,L]
    exact_mod_cast hL₀
  have hH : (r : ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [h0,h2,h3, Nat.cast_one, one_mul] at h₀ h₁ h₂ h₃
  have s0 := hs {0,2} (by decide)
  have s1 := hs {1,2} (by decide)
  have s2 := hs {0,3} (by decide)
  norm_num [row_expr] at s0 s1 s2
  obtain ⟨u,hu,hLgrid,hrgrid,hegrid,hx₀,hx₁,hx₂,hx₃⟩ := tail_inner e r L H (by omega) (by omega) (by omega) hL hLH
    t (x 0) (x 1) (x 2) (x 3) h₀.2 h₁.1 (by linarith) (by linarith) (by linarith)
  refine ⟨![r,L,u,e], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h0,h2,h3,Int.natCast_emod,e,L,H] at hu hLgrid hrgrid hegrid ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.triangleAndTail, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem round_tail_outer (r : ℕ) (hr : 2 ≤ r) (n : Fin 4 → ℕ)
    (hn0 : 0 < n 0) (hn3 : 0 < n 3) (h1 : n 1 = 1) (h2 : n 2 = 1) :
    Roundable r n FourPatterns.triangleAndTail := by
  intro t x hx hs
  let e : ℤ := (r%2 : ℕ)
  let A : ℤ := n 0 * e
  let B : ℤ := n 0 * (r : ℤ)
  let C : ℤ := n 3 * e
  let D : ℤ := n 3 * (r : ℤ)
  obtain ⟨_,hB₀,hAB,hpX⟩ := endpoints r (n 0) hn0
  obtain ⟨hC₀,_,hCD,_⟩ := endpoints r (n 3) hn3
  have hC : e ≤ C := by dsimp only [e,C]; exact_mod_cast hC₀
  have hB : (r : ℤ) ≤ B := by dsimp only [B]; exact_mod_cast hB₀
  have h₁ := hx 1
  have h₂ := hx 2
  simp only [h1,h2,Nat.cast_one,one_mul] at h₁ h₂
  have s0 := hs {0,1} (by decide)
  have s1 := hs {0,2} (by decide)
  have s2 := hs {1,2} (by decide)
  have s3 := hs {0,3} (by decide)
  norm_num [row_expr] at s0 s1 s2 s3
  obtain ⟨a,b,c,ha,hb,hc,hd,hx₀,hx₁,hx₂,hx₃⟩ := tail_outer e r A B C D
    (by omega) (by omega) (by omega) hC hAB hCD hB hpX t (x 0) (x 1) (x 2) (x 3)
    (hx 0).1 h₁.2 h₂.2 (hx 3).1 (by linarith) (by linarith) (by linarith)
  refine ⟨![a,b,c,C], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [h1,h2,Int.natCast_emod,e,A,B,C,D] at ha hb hc hd ⊢ <;> assumption
  · intro S hS
    simp only [FourPatterns.triangleAndTail, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith

private theorem allowed_plain (L : Finset (Fin 4))
    (h : Allowed FourPatterns.singletonRows L ∨ Allowed FourPatterns.tripleRows L) :
    ∃ i, L ⊆ {i} := by
  revert L
  decide

private theorem allowed_triangle (L : Finset (Fin 4))
    (h : Allowed FourPatterns.triangleAndSingleton L) :
    L ⊆ {0} ∨ L ⊆ {1} ∨ L ⊆ {2} ∨ L ⊆ {3} := by
  revert L
  decide

private theorem triangle_scores (r : ℕ) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (h0 : n 0 = 1)
    (hAllowed : Allowed FourPatterns.triangleAndSingleton (univ.filter (fun i => 1 < n i)))
    (ho : r%2 = 1) :
    let L : ℤ := (n 1:ℤ) + n 2 + n 3 - 2
    Scores r n FourPatterns.triangleAndSingleton (-(L:ℝ) - if r = 1 then 1 else 0) (-L-1) := by
  intro L
  let A := univ.filter (fun i => 1 < n i)
  have single (i : Fin 4) (hi : i ∉ A) : n i = 1 := by
    simp [A] at hi
    exact le_antisymm hi (hn i)
  have h₁ : 1 ≤ n 1 := hn 1
  have h₂ : 1 ≤ n 2 := hn 2
  have h₃ : 1 ≤ n 3 := hn 3
  have hmax : L = n 1 ∨ L = n 2 ∨ L = n 3 := by
    dsimp [L]
    rcases allowed_triangle A hAllowed with h|h|h|h
    · have h2 := single 2 (fun ha => by simpa using h ha)
      have h3 := single 3 (fun ha => by simpa using h ha)
      omega
    · have h2 := single 2 (fun ha => by simpa using h ha)
      have h3 := single 3 (fun ha => by simpa using h ha)
      omega
    · have h1 := single 1 (fun ha => by simpa using h ha)
      have h3 := single 3 (fun ha => by simpa using h ha)
      omega
    · have h1 := single 1 (fun ha => by simpa using h ha)
      have h2 := single 2 (fun ha => by simpa using h ha)
      omega
  have hL : (L:ℝ) = n 1 + (n 2:ℝ) + n 3 - 2 := by dsimp [L]; push_cast; rfl
  have hN (i : Fin 4) : (n i:ℤ) ≤ (n i:ℤ)*r := by
    exact le_mul_of_one_le_right (by positivity) (by omega)
  let c : ℝ := if r = 1 then 1 else 2
  refine ⟨⟨![c,n 1,n 2,n 3],?_,?_⟩,?_,⟨![1,(n 1:ℤ),n 2,n 3],?_,?_⟩,?_⟩
  · intro i
    have h := hN i
    fin_cases i <;> simp [h0,ho] at h ⊢
    · have hbound : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      by_cases hr : r = 1
      · simpa [c, hr]
      · have htwo : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
        simp [c, hr, htwo]
    all_goals exact_mod_cast h
  · intro S hS
    simp only [FourPatterns.triangleAndSingleton,mem_insert,mem_singleton] at hS
    have h1' : (1:ℝ) ≤ n 1 := by exact_mod_cast h₁
    have h2' : (1:ℝ) ≤ n 2 := by exact_mod_cast h₂
    have h3' : (1:ℝ) ≤ n 3 := by exact_mod_cast h₃
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr,c] <;> split <;> linarith
  · intro t x hx hs
    have b := (hx 1).1
    have c := (hx 2).1
    have d := (hx 3).1
    simp [ho] at b c d
    have s₀ := hs {0} (by decide)
    have s₁ := hs {2,3} (by decide)
    have s₂ := hs {1,3} (by decide)
    have s₃ := hs {1,2} (by decide)
    norm_num [row_expr] at s₀ s₁ s₂ s₃
    split
    · rename_i hr
      have ha := (hx 0).2
      simp [h0,hr] at ha
      linarith
    · rcases hmax with h|h|h <;> rw [h] <;> push_cast <;> linarith
  · intro i
    have h := hN i
    fin_cases i <;> simp [h0,ho,parityOK] at h ⊢ <;> omega
  · intro S hS
    simp only [FourPatterns.triangleAndSingleton,mem_insert,mem_singleton] at hS
    have h1' : (1:ℝ) ≤ n 1 := by exact_mod_cast h₁
    have h2' : (1:ℝ) ≤ n 2 := by exact_mod_cast h₂
    have h3' : (1:ℝ) ≤ n 3 := by exact_mod_cast h₃
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> linarith
  · intro p z hz hs
    have h0' := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    simp only [h0,ho,Nat.cast_one,mul_one,parityOK] at h0' h1 h2 h3
    have s₀ := hs {0} (by decide)
    have s₁ := hs {2,3} (by decide)
    have s₂ := hs {1,3} (by decide)
    have s₃ := hs {1,2} (by decide)
    norm_num [row_expr] at s₀ s₁ s₂ s₃
    have a : p ≤ z 0-z 1-z 2-z 3 := by
      exact_mod_cast (show (p:ℝ) ≤ (z 0:ℝ)-z 1-z 2-z 3 by linarith)
    have b : p ≤ -z 0-z 1+z 2+z 3 := by
      exact_mod_cast (show (p:ℝ) ≤ -(z 0:ℝ)-z 1+z 2+z 3 by linarith)
    have c : p ≤ -z 0+z 1-z 2+z 3 := by
      exact_mod_cast (show (p:ℝ) ≤ -(z 0:ℝ)+z 1-z 2+z 3 by linarith)
    have d : p ≤ -z 0+z 1+z 2-z 3 := by
      exact_mod_cast (show (p:ℝ) ≤ -(z 0:ℝ)+z 1+z 2-z 3 by linarith)
    have p0 : p ≤ -L := by rcases hmax with h|h|h <;> omega
    by_contra! hp
    dsimp [L] at *
    omega


private theorem allowed_tail (L : Finset (Fin 4))
    (h : Allowed FourPatterns.triangleAndTail L) :
    L ⊆ {0,3} ∨ L ⊆ {1} ∨ L ⊆ {2} := by
  revert L
  decide

/-- Only comparable incidence columns may repeat. The five representatives
therefore need a single exceptional group, except for the two ends of the tail. -/
private theorem other_zero (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows)
    (hn : ∀ i, 0 < n i) (hAllowed : Allowed R (univ.filter (fun i => 1 < n i)))
    (hR : R = FourPatterns.singletonRows ∨ R = FourPatterns.triangleAndSingleton ∨
      R = FourPatterns.triangleAndTail ∨ R = FourPatterns.starAndTriple ∨ R = FourPatterns.tripleRows)
    (hzero : R = FourPatterns.singletonRows ∨ (r%2 = 0 ∧ R ≠ FourPatterns.starAndTriple))
    (t : ℝ) (x : Fin 4 → ℝ) (hx : Bounds r n x) (hs : ∀ S ∈ R, t ≤ RowScore S x) :
    ∃ z, GoodGrid r n z ∧ ∀ S ∈ R, t ≤ RowScore S (fun i => z i) := by
  let Q := univ.filter (fun i => 1 < n i)
  have single (i : Fin 4) (hi : i ∉ Q) : n i = 1 := by
    simp [Q] at hi
    exact le_antisymm hi (hn i)
  have sep (h : r%2 = 0) (a b : Finset (Fin 4)) (ha : a ∈ R) (hb : b ∈ R)
      (hab : Disjoint a b) : ∃ z, GoodGrid r n z ∧ ∀ S ∈ R, t ≤ RowScore S (fun i => z i) := by
    have h0 (i : Fin 4) : 0 ≤ x i := by simpa [h] using (hx i).1
    have hsum : RowScore a x + RowScore b x ≤ 0 := by
      unfold RowScore
      rw [← sum_add_distrib]
      apply sum_nonpos
      intro i _
      have h' := h0 i
      by_cases hi : i ∈ a
      · have hj := disjoint_left.mp hab hi
        simp [hi,hj]
      · by_cases hj : i ∈ b
        · simp [hi,hj]
        · simp [hi,hj]
          linarith
    refine ⟨fun _ => 0,fun i => ?_,fun S _ => ?_⟩
    · simp [parityOK,h]
      positivity
    · simp [RowScore]
      linarith [hs a ha,hs b hb]
  rcases hR with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨i,hi⟩ := allowed_plain Q (Or.inl hAllowed)
    let p := Equiv.swap 0 i
    have h (r' : ℕ) (hr : r' < 2) : Roundable r' n FourPatterns.singletonRows 0 := by
      intro t x hx hs
      have hr' : r'%2 = r' := by omega
      let z (i : Fin 4) : ℤ := n i * (r' : ℤ)
      refine ⟨z,fun i => by simp [parityOK,z,hr'],fun S hS => ?_⟩
      have heq : (fun i => (z i : ℝ)) = x := by
        funext i
        have hi := hx i
        rw [hr'] at hi
        exact le_antisymm hi.1 hi.2
      simpa [heq] using hs S hS
    have hround : Roundable r n FourPatterns.singletonRows 0 := by
      by_cases hr : r < 2
      · exact h r hr
      refine symmetric _ p ((by decide : ∀ j, FourPatterns.liftRows
        (Equiv.swap 0 j) FourPatterns.singletonRows = FourPatterns.singletonRows) i) r n ?_
      apply round_singletons r (by omega) (n ∘ p) (hn (p 0))
      all_goals apply single
      all_goals intro h
      all_goals have hm := mem_singleton.mp (hi h)
      all_goals have hswap := p.injective (hm.trans (Equiv.swap_apply_left 0 i).symm)
      all_goals norm_num at hswap
    obtain ⟨z,hz,hrows⟩ := hround t x hx hs
    exact ⟨z,hz,fun S hS => by simpa using hrows S hS⟩
  · exact sep (hzero.resolve_left (by decide)).1 {0} {1,2} (by decide) (by decide) (by decide)
  · exact sep (hzero.resolve_left (by decide)).1 {0,3} {1,2} (by decide) (by decide) (by decide)
  · exact ((hzero.resolve_left (by decide)).2 rfl).elim
  · have he := (hzero.resolve_left (by decide)).1
    obtain ⟨i,hi⟩ := allowed_plain Q (Or.inr hAllowed)
    have hle (j : Fin 4) (hj : j ≠ i) : x j ≤ (r:ℝ) := by
      have hn' := single j (fun h => hj (mem_singleton.mp (hi h)))
      simpa [hn'] using (hx j).2
    have s₀ := hs {1,2,3} (by decide)
    have s₁ := hs {0,2,3} (by decide)
    have s₂ := hs {0,1,3} (by decide)
    have s₃ := hs {0,1,2} (by decide)
    norm_num [row_expr] at s₀ s₁ s₂ s₃
    have hU : t ≤ 2*(r:ℝ) := by
      fin_cases i
      · linarith [hle 1 (by decide),hle 2 (by decide)]
      · linarith [hle 0 (by decide),hle 2 (by decide)]
      · linarith [hle 0 (by decide),hle 1 (by decide)]
      · linarith [hle 0 (by decide),hle 1 (by decide)]
    refine ⟨fun _ => r,fun j => ?_,fun S hS => ?_⟩
    · have h := (endpoints r _ (hn j)).2.1
      unfold parityOK
      rw [he]
      simp only [Nat.cast_zero,mul_zero,sub_zero]
      exact ⟨by omega,by exact_mod_cast h,by omega⟩
    · simp only [FourPatterns.tripleRows,mem_insert,mem_singleton] at hS
      rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> linarith


private theorem round_classified (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows)
    (hn : ∀ i, 0 < n i) (hAllowed : Allowed R (univ.filter (fun i => 1 < n i)))
    (hR : R = FourPatterns.singletonRows ∨ R = FourPatterns.triangleAndSingleton ∨
      R = FourPatterns.triangleAndTail ∨ R = FourPatterns.starAndTriple ∨ R = FourPatterns.tripleRows)
    (hTriangle : R = FourPatterns.triangleAndSingleton → n 0 ≤ 1)
    (hStar : R = FourPatterns.starAndTriple → n 0 ≤ 1)
    (hNo : ¬ SharpCase r n R) :
    Roundable r n R := by
  by_cases hsmall : r < 2
  · exact grid_small r hsmall n R
  have hr : 2 ≤ r := by omega
  let L := univ.filter (fun i => 1 < n i)
  have single (i : Fin 4) (hi : i ∉ L) : n i = 1 := by
    simp [L] at hi
    exact le_antisymm hi (hn i)
  rcases hR with rfl|rfl|rfl|rfl|rfl
  · intro t x hx hs
    obtain ⟨z,hz,hrows⟩ := other_zero r n FourPatterns.singletonRows hn hAllowed
      (Or.inl rfl) (Or.inl rfl) t x hx hs
    exact ⟨z,hz,fun S hS => by linarith [hrows S hS]⟩
  · rcases allowed_triangle L hAllowed with h|h|h|h
    · exact round_triangle_leaf r hr n (hn 1) (by exact le_antisymm (hTriangle rfl) (hn 0))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a))
    · exact round_triangle_leaf r hr n (hn 1) (single _ (fun a => by simpa using h a))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a))
    · refine symmetric _ (Equiv.swap 1 2) (by decide) r n ?_
      apply round_triangle_leaf r hr (n ∘ Equiv.swap 1 2) (hn (Equiv.swap 1 2 1))
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
    · refine symmetric _ (Equiv.swap 1 3) (by decide) r n ?_
      apply round_triangle_leaf r hr (n ∘ Equiv.swap 1 3) (hn (Equiv.swap 1 3 1))
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
  · rcases allowed_tail L hAllowed with h|h|h
    · exact round_tail_outer r hr n (hn 0) (hn 3) (single _ (fun a => by simpa using h a))
        (single _ (fun a => by simpa using h a))
    · exact round_tail_inner r hr n (hn 1) (single _ (fun a => by simpa using h a))
        (single _ (fun a => by simpa using h a)) (single _ (fun a => by simpa using h a))
    · refine symmetric _ (Equiv.swap 1 2) (by decide) r n ?_
      apply round_tail_inner r hr (n ∘ Equiv.swap 1 2) (hn (Equiv.swap 1 2 1))
      all_goals apply single
      all_goals intro a
      all_goals have hm := mem_singleton.mp (h a)
      all_goals revert hm
      all_goals decide
  · intro t x hx hRows
    have hform := star_formula r n hn (le_antisymm (hStar rfl) (hn 0)) hAllowed
    obtain ⟨_,hU,⟨z,hz,hs⟩,_⟩ := hform.1
    have hupper := hU t x hx hRows
    have hle := hform.2.2.1 hNo
    exact ⟨z,hz,fun S hS => by linarith [hs S hS]⟩
  · obtain ⟨i,hi⟩ := allowed_plain L (Or.inr hAllowed)
    refine symmetric _ (Equiv.swap 0 i) ((by decide : ∀ j, FourPatterns.liftRows
      (Equiv.swap 0 j) FourPatterns.tripleRows = FourPatterns.tripleRows) i) r n ?_
    apply round_complements r hr (n ∘ Equiv.swap 0 i) (hn (Equiv.swap 0 i 0))
    all_goals apply single
    all_goals intro h
    all_goals have hm := mem_singleton.mp (hi h)
    all_goals have hswap := (Equiv.swap 0 i).injective (hm.trans (Equiv.swap_apply_left 0 i).symm)
    all_goals norm_num at hswap

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill


namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

/-- Transport one common legal vector from the labelled groups to the original
mixed-pattern type. No assumption on the relative order of the gaps is needed. -/
private theorem weighted_rounding {k : ℕ} (r : ℕ) (M : Finset (Finset (Fin k)))
    (e : mixed M ≃ Fin 4) (δ : ℝ)
    (hround : Roundable r (fun i => (axesAt M (e.symm i).val).card)
      (M.image (fun S => (FourPatternIncidence.rowOf M S).map e.toEmbedding)) δ)
    (t : ℝ) (x : mixed M → ℝ)
    (hx : ∀ i, (low M r i.val : ℝ) ≤ x i ∧ x i ≤ high M r i.val)
    (hs : ∀ S ∈ M, t ≤ ∑ i, (coefficient S i.val : ℝ) * x i) :
    ∃ z : mixed M → ℤ, (∀ i, parityOK (low M r i.val) (high M r i.val) (z i)) ∧
      ∀ S ∈ M, t - δ ≤ ∑ i, (coefficient S i.val : ℝ) * (z i : ℝ) := by
  let n (i : Fin 4) := (axesAt M (e.symm i).val).card
  have read (S : Finset (Fin k)) (v : Fin 4 → ℝ) :
      RowScore ((FourPatternIncidence.rowOf M S).map e.toEmbedding) v =
        ∑ i, (coefficient S i.val : ℝ) * v (e i) := by
    unfold RowScore
    rw [← Equiv.sum_comp e (fun i => (if i ∈ (FourPatternIncidence.rowOf M S).map e.toEmbedding
      then (1 : ℝ) else -1) * v i)]
    simp [coefficient,FourPatternIncidence.rowOf]
  obtain ⟨z,hz,hrows⟩ := hround t (x ∘ e.symm) (fun i => hx (e.symm i)) (by
    intro S hS
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    rw [read]
    simpa using hs U hU)
  refine ⟨z ∘ e,fun i => ?_,fun S hS => ?_⟩
  · simpa [n,low,high] using hz (e i)
  · have hrow := hrows _ (mem_image_of_mem (fun S => (FourPatternIncidence.rowOf M S).map e.toEmbedding) hS)
    rw [read] at hrow
    exact hrow

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill


open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

namespace D5.S3.Combinatorics.Polycubes.FourPatternParityFill

/-- The reduced rows are three pairs sharing a center and the opposite triple.
At the given odd radius, every group contains at most half the radius many axes, and the combined
mixed multiplicity has parity opposite to the integer part of half the radius. -/
def starParityObstruction {k : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ) : Prop :=
  ∃ p : mixed M ≃ Fin 4, SharpCase r (fun i => (axesAt M (p.symm i).val).card)
    (M.image (fun S => (FourPatternIncidence.rowOf M S).map p.toEmbedding))


/-- A four-member threshold antichain with at most four mixed groups has four
groups and is reachable. The extreme optimum loses exactly three halves in the
star parity case and at most one otherwise. Small radii and even radii with a
separating pair give equality with the original grid. The star and the singleton
opposite a triangle also give explicit score values. -/
theorem rectangle_four_patterns {d k : ℕ} (L₀ R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L₀ R)
    (M : Finset (Finset (Fin k)))
    (hm : M.card = 4) (hb : (mixed M).card ≤ 4)
    (hanti : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T) :
    let T := thresholdSigns (marginGap L₀ R ∘ e) (2 * (D : ℤ) - baseCapacity L₀ R)
    let F := T.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    let sharp := starParityObstruction M r
    let rows (p : mixed M ≃ Fin 4) := M.image (fun S => (FourPatternIncidence.rowOf M S).map p.toEmbedding)
    let IsStar (p : mixed M ≃ Fin 4) := rows p = FourPatterns.starAndTriple
    (mixed M).card = 4 ∧ (bilateralAxes L₀ R).card < D ∧ ∃ hS : (signFamily L₀ R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily L₀ R D) hS r : ℝ) ≤ x none ∧
        x none ≤ (gridLevel (signFamily L₀ R D) hS r : ℝ) + 3/2 ∧
        (x none = (gridLevel (signFamily L₀ R D) hS r : ℝ) + 3/2 ↔ sharp) ∧
        (¬ sharp → x none ≤ (gridLevel (signFamily L₀ R D) hS r : ℝ) + 1) ∧
        (r < 2 ∨ (r % 2 = 0 ∧ ∃ A B : M, ∀ W : mixed M, A.val ∉ W.val ∨ B.val ∉ W.val) →
          x none = (gridLevel (signFamily L₀ R D) hS r : ℝ)) ∧
        (∀ p : mixed M ≃ Fin 4, IsStar p →
          let n (i : Fin 4) := (axesAt M (p.symm i).val).card
          let L := leafFloor r n
          ∀ S : M, x none = offset S + starReal r L ∧
            (gridLevel (signFamily L₀ R D) hS r : ℝ) = offset S + (starGrid r L:ℝ)) ∧
        ((∃ p, rows p = FourPatterns.singletonRows) →
          x none = (gridLevel (signFamily L₀ R D) hS r : ℝ)) ∧
        (r%2 = 0 →
          ((∃ p, IsStar p) → x none - (gridLevel (signFamily L₀ R D) hS r : ℝ) = ((r/2)%2 : ℕ)) ∧
          ((¬ ∃ p, IsStar p) → x none = (gridLevel (signFamily L₀ R D) hS r : ℝ))) ∧
        (∀ p : mixed M ≃ Fin 4, rows p = FourPatterns.triangleAndSingleton →
          r%2 = 1 →
            let n (i : Fin 4) := (axesAt M (p.symm i).val).card
            let L := leafFloor r n
            ∀ S : M, x none = offset S - L - (if r = 1 then 1 else 0) ∧
              (gridLevel (signFamily L₀ R D) hS r : ℝ) = offset S - L - 1) := by
  classical
  intro T F hMF hgen a offset K sharp rows IsStar
  have hM : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨hMixed,hEmpty,⟨p,hR⟩,hAll⟩ :=
    FourPatternIncidence.classification (marginGap L₀ R ∘ e)
      (2 * (D : ℤ) - baseCapacity L₀ R) M hm hb hanti hMF hgen
  have hDist : (bilateralAxes L₀ R).card < D := by
    have hGap : (∑ i, marginGap L₀ R (e i)) =
        ∑ i ∈ bilateralAxes L₀ R, |(L₀ i : ℤ) - R i| := by
      calc
        _ = ∑ i : Axis L₀ R, marginGap L₀ R i := e.sum_comp (marginGap L₀ R)
        _ = _ := sum_coe_sort (bilateralAxes L₀ R) (fun i => |(L₀ i : ℤ) - R i|)
    change -(∑ i, marginGap L₀ R (e i)) < 2 * (D : ℤ) - baseCapacity L₀ R at hEmpty
    rw [hGap] at hEmpty
    have hIndicator (g : Fin d → ℤ) : (∑ i, if i ∈ bilateralAxes L₀ R then g i else 0) =
        ∑ i ∈ bilateralAxes L₀ R, g i := by
      rw [← sum_filter]
      congr 1
      ext i
      simp
    have hBase : (2 : ℤ) * (bilateralAxes L₀ R).card ≤
        baseCapacity L₀ R - ∑ i ∈ bilateralAxes L₀ R, |(L₀ i : ℤ) - R i| := by
      calc
        _ = ∑ i ∈ bilateralAxes L₀ R, (2 : ℤ) := by simp [mul_comm]
        _ ≤ _ := by
          rw [← hIndicator (fun _ => 2), baseCapacity,
            ← hIndicator (fun i => |(L₀ i : ℤ) - R i|), ← sum_sub_distrib]
          apply sum_le_sum
          intro i _
          by_cases hi : i ∈ bilateralAxes L₀ R
          · have hm := mem_filter.mp hi
            simp only [hi, ite_true]
            rw [abs_eq_max_neg]
            have hLeft : 0 < L₀ i := hm.2.1
            have hRight : 0 < R i := hm.2.2
            omega
          · simp only [hi, ite_false, sub_zero]
            positivity
    omega
  have hk := hDist.le
  obtain ⟨hS,x,hx,hmax,hgrid,hcoarse⟩ :=
    D5.S3.Combinatorics.Polycubes.FourRowParityFill.four_group_rounding L₀ R D r e M
      hM hm.le hMF hgen
  refine ⟨hMixed,hDist,hS,x,hx,hmax,hgrid,?_⟩
  have hconst (S U : M) : offset S = offset U := by
    dsimp [offset]
    congr 1
    apply sum_congr rfl
    intro W hW
    have hWg := (mem_sdiff.mp hW).1
    have hWm := (mem_sdiff.mp hW).2
    by_cases hAll : W = M
    · simp [hAll,coefficient,S.property,U.property]
    · have hn : ¬ W.Nonempty := fun h => hWm (mem_filter.mpr ⟨hWg,h,hAll⟩)
      simp [not_nonempty_iff_eq_empty.mp hn,coefficient]
  let u : M := ⟨hM.choose,hM.choose_spec⟩
  have hbox := (mem_extremePoints_iff_left.mp hx).1
  have hrows (S : Finset (Fin k)) (hS : S ∈ M) :
      x none - offset u ≤ ∑ i : mixed M, (coefficient S i.val : ℝ) * x (some i) := by
    have h := hbox.2 ⟨S,hS⟩
    change x none ≤ offset ⟨S,hS⟩ + ∑ i, (coefficient S i.val : ℝ) * x (some i) at h
    rw [hconst _ u] at h
    linarith
  have hbound (p : mixed M ≃ Fin 4) (δ : ℝ)
      (hr : Roundable r (fun i => (axesAt M (p.symm i).val).card) (rows p) δ) :
      x none ≤ (gridLevel (signFamily L₀ R D) hS r : ℝ) + δ := by
    obtain ⟨z,hz,hzrows⟩ := weighted_rounding r M p δ hr (x none - offset u)
      (fun i => x (some i)) (fun i => hbox.1 i) hrows
    obtain ⟨y, hy, hsum⟩ := extend_mixed M r z hz
    let scores := M.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    have hscores := hM.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    let p := scores.min' hscores
    have hle : p ≤ gridLevel (signFamily L₀ R D) hS r := by
      apply (compressed_rectangle_scores L₀ R D r e hS hk M p hMF hgen).2
      exact ⟨y, hy, fun S hSm => min'_le scores _ (mem_image_of_mem _ hSm)⟩
    obtain ⟨S,hSm,hSscore⟩ := mem_image.mp (min'_mem scores hscores)
    change (∑ W ∈ groups M, coefficient S W * y W) = p at hSscore
    have hbound := hzrows S hSm
    have hread : (p : ℝ) = offset u + ∑ i : mixed M, (coefficient S i.val : ℝ) * (z i : ℝ) := by
      rw [← hSscore, hsum S, add_comm, ← hconst ⟨S,hSm⟩ u]
      dsimp [offset]
      push_cast
      rfl
    have hcast : (p : ℝ) ≤ (gridLevel (signFamily L₀ R D) hS r : ℝ) := by exact_mod_cast hle
    linarith only [hbound,hcast,hread]

  have hOne (hno : ¬ sharp) :
      x none ≤ (gridLevel (signFamily L₀ R D) hS r : ℝ) + 1 := by
    obtain ⟨hn,hAllow,hTri,hStar⟩ := hAll p
    exact hbound p 1 (round_classified r _ _ hn hAllow hR (fun h => (hTri h).le)
      (fun h => (hStar h).le) (fun h => hno ⟨p,h⟩))
  have hOther (q : mixed M ≃ Fin 4)
      (hq : rows q = FourPatterns.singletonRows ∨ rows q = FourPatterns.triangleAndSingleton ∨
        rows q = FourPatterns.triangleAndTail ∨ rows q = FourPatterns.starAndTriple ∨
        rows q = FourPatterns.tripleRows)
      (hzero : rows q = FourPatterns.singletonRows ∨ (r%2 = 0 ∧ rows q ≠ FourPatterns.starAndTriple)) :
      x none = (gridLevel (signFamily L₀ R D) hS r : ℝ) := by
    obtain ⟨hn,hAllow,_,_⟩ := hAll q
    have hround : Roundable r (fun i => (axesAt M (q.symm i).val).card) (rows q) 0 := by
      intro t v hv hs
      simpa [rows] using other_zero r _ _ hn hAllow hq hzero t v hv hs
    exact le_antisymm (by simpa using hbound q 0 hround) hgrid
  let g := gridLevel (signFamily L₀ R D) hS r
  have hScores (p : mixed M ≃ Fin 4) (shape : FourPatterns.Rows) (hshape : rows p = shape)
      (U : ℝ) (V : ℤ)
      (hScores : Scores r (fun i => (axesAt M (p.symm i).val).card) shape U V) :
      ∀ S : M, x none = offset S + U ∧ (g:ℝ) = offset S + V := by
    let n (i : Fin 4) := (axesAt M (p.symm i).val).card
    obtain ⟨⟨v,hv,hs⟩,hU,⟨z₀,hz₀,hzs⟩,hG⟩ := hScores
    have read (S : Finset (Fin k)) (v : Fin 4 → ℝ) :
        RowScore ((FourPatternIncidence.rowOf M S).map p.toEmbedding) v =
          ∑ i, (coefficient S i.val : ℝ) * v (p i) := by
      unfold RowScore
      rw [← Equiv.sum_comp p (fun i => (if i ∈ (FourPatternIncidence.rowOf M S).map p.toEmbedding
        then (1 : ℝ) else -1) * v i)]
      simp [coefficient,FourPatternIncidence.rowOf]
    have hmem (S : M) : (FourPatternIncidence.rowOf M S.val).map p.toEmbedding ∈
        shape := hshape ▸ mem_image_of_mem _ S.property
    let point : Option (mixed M) → ℝ := fun i => match i with
      | none => offset u + U
      | some j => v (p j)
    have hpoint : point ∈ K := by
      refine ⟨fun i => ?_,fun S => ?_⟩
      · simpa [point,low,high,n] using hv (p i)
      · have h := hs _ (hmem S)
        rw [read] at h
        change offset u + U ≤ offset S + ∑ i, (coefficient S.val i.val : ℝ) * v (p i)
        rw [hconst S u]
        exact add_le_add_right h _
    have hXR : x none = offset u + U := by
      apply le_antisymm _ (hmax point hpoint)
      have he := hU (x none - offset u) (fun i => x (some (p.symm i)))
        (fun i => by simpa [low,high,n] using hbox.1 (p.symm i)) (by
          intro S hS'
          rw [← hshape] at hS'
          obtain ⟨A,hA,rfl⟩ := mem_image.mp hS'
          rw [read]
          simpa using hrows A hA)
      linarith
    let c := ∑ W ∈ groups M \ mixed M, coefficient u.val W * fixedValue M r W
    have hOffset : (c:ℝ) = offset u := rfl
    have hgridLower : c+V ≤ g := by
      obtain ⟨y,hy,hsum⟩ := extend_mixed M r (z₀ ∘ p)
        (fun i => by simpa [n,low,high,parityOK] using hz₀ (p i))
      apply (compressed_rectangle_scores L₀ R D r e hS hk M (c+V) hMF hgen).mpr
      refine ⟨y,hy,fun S hS' => ?_⟩
      change c+V ≤ ∑ W ∈ groups M, coefficient S W*y W
      rw [hsum,add_comm]
      have h := hzs _ (hmem ⟨S,hS'⟩)
      rw [read] at h
      have hc' : ∑ W ∈ groups M \ mixed M, coefficient S W * fixedValue M r W = c :=
        Int.cast_injective (α := ℝ) (hconst ⟨S,hS'⟩ u)
      rw [hc']
      exact add_le_add_left (by exact_mod_cast h) _
    obtain ⟨y,hy,hscores⟩ := (compressed_rectangle_scores L₀ R D r e hS hk M g hMF hgen).mp le_rfl
    let z (i : mixed M) := y i.val
    have hz : ∀ i, parityOK (low M r i.val) (high M r i.val) (z i) :=
      fun i => hy _ (mem_filter.mp i.property).1
    have hz' : GoodGrid r n (z ∘ p.symm) := by
      intro i
      simpa [n,low,high] using hz (p.symm i)
    have hgridUpper : g-c ≤ V := by
      apply hG (g-c) (z ∘ p.symm) hz'
      intro S hS'
      rw [← hshape] at hS'
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hS'
      rw [read]
      have h := hscores U hU
      have hmixed : mixed M ⊆ groups M := filter_subset _ _
      change g ≤ ∑ W ∈ groups M, coefficient U W * y W at h
      rw [← sum_sdiff hmixed] at h
      have hfixed : ∑ W ∈ groups M \ mixed M, coefficient U W * y W ≤ c := by
        have hc' : ∑ W ∈ groups M \ mixed M, coefficient U W * fixedValue M r W = c :=
          Int.cast_injective (α := ℝ) (hconst ⟨U,hU⟩ u)
        rw [← hc']
        apply sum_le_sum
        intro W hW
        have hWg := (mem_sdiff.mp hW).1
        have hWm := (mem_sdiff.mp hW).2
        by_cases hAll : W = M
        · simpa [hAll,coefficient,hU,fixedValue] using (hy W hWg).2.1
        · have hn' : ¬ W.Nonempty := fun h => hWm (mem_filter.mpr ⟨hWg,h,hAll⟩)
          rw [fixedValue,ite_eq_right hAll]
          simpa [coefficient,not_nonempty_iff_eq_empty.mp hn'] using (hy W hWg).1
      have hle : g-c ≤ ∑ i : mixed M, coefficient U i.val * z i := by
        rw [sub_le_iff_le_add,add_comm]
        exact h.trans (add_le_add hfixed (sum_coe_sort (mixed M) (fun W => coefficient U W * y W)).symm.le)
      simpa [z] using (show (↑(g-c):ℝ) ≤ ∑ i : mixed M, (coefficient U i.val : ℝ) * z i by exact_mod_cast hle)
    have hP : (g:ℝ) = offset u + (V:ℝ) := by
      rw [← hOffset]
      exact_mod_cast (show g = c+V by omega)
    intro S
    rw [hconst S u]
    exact ⟨hXR,hP⟩
  have hStar (p : mixed M ≃ Fin 4) (hstar : IsStar p) :
      let n (i : Fin 4) := (axesAt M (p.symm i).val).card
      let L := leafFloor r n
      (∀ S : M, x none = offset S + starReal r L ∧ (g:ℝ) = offset S + (starGrid r L:ℝ)) ∧
      (x none = (g:ℝ) + 3/2 ↔ SharpCase r n FourPatterns.starAndTriple) ∧
      (r%2 = 0 → x none - (g:ℝ) = ((r/2)%2 : ℕ)) := by
    intro n L
    obtain ⟨hn,hAllow,_,hCenter⟩ := hAll p
    change Allowed (rows p) _ at hAllow
    rw [show rows p = FourPatterns.starAndTriple from hstar] at hAllow
    obtain ⟨hform,hgap,_,heven⟩ := star_formula r n hn (hCenter hstar) hAllow
    have h := hScores p _ hstar _ _ hform
    refine ⟨h,?_,fun hr => ?_⟩
    · rw [(h u).1,(h u).2,← hgap]
      constructor <;> intro h' <;> linarith
    · rw [(h u).1,(h u).2]
      linarith [heven hr]
  have hExact (hSharp : sharp) : x none = (g:ℝ) + 3/2 := by
    obtain ⟨p,hp⟩ := hSharp
    have hs := hp.1
    exact (hStar p hs).2.1.mpr (hs ▸ hp)

  refine ⟨?_,⟨?_,hExact⟩,hOne,?_,fun p hp => (hStar p hp).1,?_,?_,?_⟩
  · by_cases hs : sharp
    · exact (hExact hs).le
    · linarith [hOne hs]
  · intro heq
    by_contra hno
    linarith [hOne hno]
  · intro h
    have hzero : r < 2 ∨ (r % 2 = 0 ∧ ∃ A B : M, ∀ W : mixed M, A.val ∉ W.val ∨ B.val ∉ W.val) ∨
        (∃ S ∈ M, ∀ W : mixed M, S ∉ W.val) := h.imp id Or.inl
    rw [ite_eq_left hzero] at hcoarse
    exact le_antisymm (by simpa using hcoarse) hgrid
  · rintro ⟨q,hq⟩
    exact hOther q (Or.inl hq) (Or.inl hq)
  · intro hr
    constructor
    · rintro ⟨q,hq⟩
      exact (hStar q hq).2.2 hr
    · exact fun h => hOther p hR (Or.inr ⟨hr,fun he => h ⟨p,he⟩⟩)
  · intro q hq ho n L S
    obtain ⟨hn,hAllow,hCenter,_⟩ := hAll q
    change Allowed (rows q) _ at hAllow
    rw [hq] at hAllow
    have hc := hCenter hq
    have ht := hScores q _ hq _ _ (triangle_scores r n hn hc hAllow ho) S
    have hL : L = (n 1:ℤ) + n 2 + n 3 - 2 := by
      let A := univ.filter (fun i => 1 < n i)
      have single (i : Fin 4) (hi : i ∉ A) : n i = 1 := by
        simp [A] at hi
        exact le_antisymm hi (hn i)
      have h₁ : 1 ≤ n 1 := hn 1
      have h₂ : 1 ≤ n 2 := hn 2
      have h₃ : 1 ≤ n 3 := hn 3
      simp only [L,leafFloor,ho,Nat.cast_one,mul_one]
      rcases allowed_triangle A hAllow with h|h|h|h
      · rw [single 2 (fun ha => by simpa using h ha),single 3 (fun ha => by simpa using h ha)]
        omega
      · rw [single 2 (fun ha => by simpa using h ha),single 3 (fun ha => by simpa using h ha)]
        omega
      · rw [single 1 (fun ha => by simpa using h ha),single 3 (fun ha => by simpa using h ha)]
        omega
      · rw [single 1 (fun ha => by simpa using h ha),single 2 (fun ha => by simpa using h ha)]
        omega
    rw [hL]
    push_cast at ht ⊢
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

end D5.S3.Combinatorics.Polycubes.FourPatternParityFill
