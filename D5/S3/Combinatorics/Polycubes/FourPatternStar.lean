/- GID: D5/S3/Combinatorics/Polycubes/FourPatternStar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourPatternStar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact real and grid scores for four groups in a star. -/
import D5.S3.Combinatorics.Polycubes.FourPatternIncidence

/-! Omega original. Exact star scores on four labeled groups. -/
set_option autoImplicit false
open Finset
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MembershipParityFill

open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

namespace D5.S3.Combinatorics.Polycubes.FourPatternStar

def RowScore (S : Finset (Fin 4)) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, (if i ∈ S then (1 : ℝ) else -1) * x i

def GoodGrid (r : ℕ) (n : Fin 4 → ℕ) (z : Fin 4 → ℤ) : Prop :=
  ∀ i, parityOK (n i * (r%2 : ℕ)) (n i * (r : ℤ)) (z i)

def Bounds (r : ℕ) (n : Fin 4 → ℕ) (x : Fin 4 → ℝ) : Prop :=
  ∀ i, (((n i : ℤ) * (r%2 : ℕ) : ℤ) : ℝ) ≤ x i ∧ x i ≤ ((n i : ℤ)*(r : ℤ) : ℤ)

def SharpCase (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows) : Prop :=
  R = FourPatterns.starAndTriple ∧ r % 2 = 1 ∧ (∀ i, 2*n i ≤ r) ∧
    (r/2)%2 ≠ (∑ i, n i)%2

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

private theorem allowed_star (L : Finset (Fin 4))
    (h : Allowed FourPatterns.starAndTriple L ∨ Allowed FourPatterns.triangleAndSingleton L) :
    L ⊆ {0} ∨ L ⊆ {1} ∨ L ⊆ {2} ∨ L ⊆ {3} := by
  revert L
  decide

noncomputable def starReal (r L : ℤ) : ℝ := min ((r : ℝ)/2) ((r : ℝ)-L)
def starGrid (r L : ℤ) : ℤ :=
  if r < 2*L then r-L else r/2-(r/2-(L+3*(r%2)))%2

private theorem star_real_upper (r L : ℤ) (t a b c d : ℝ) (ha : a ≤ r) (hb : (L : ℝ) ≤ b)
    (s₀ : t ≤ a+b-c-d) (s₁ : t ≤ a-b+c-d) (s₂ : t ≤ a-b-c+d) (s₃ : t ≤ -a+b+c+d) :
    t ≤ starReal r L := le_min (by linarith) (by linarith)

private theorem star_real_lower (r L H : ℤ) (hr : 0 ≤ r) (he : r%2 ≤ L)
    (hH : r ≤ H) (hLH : L ≤ H) :
    ∃ b y : ℝ, (L : ℝ) ≤ b ∧ b ≤ H ∧ ((r%2 : ℤ) : ℝ) ≤ y ∧ y ≤ r ∧
      starReal r L ≤ (r:ℝ)+b-2*y ∧ starReal r L ≤ (r:ℝ)-b ∧
      starReal r L ≤ -(r:ℝ)+b+2*y := by
  by_cases hr' : r = 1
  · subst r
    norm_num at he
    have hL : (1:ℝ) ≤ L := by exact_mod_cast he
    refine ⟨L,1,le_rfl,by exact_mod_cast hLH,by norm_num,by norm_num,?_⟩
    rw [starReal,min_eq_right (by linarith : (↑(1:ℤ):ℝ)-L ≤ ↑(1:ℤ)/2)]
    simp only [Int.cast_one]
    exact ⟨by linarith,le_rfl,by linarith⟩
  have hHalf : (↑(r%2) : ℝ) ≤ (r:ℝ)/2 := by
    have h : 2*(r%2) ≤ r := by omega
    have h' : 2*(↑(r%2) : ℝ) ≤ r := by exact_mod_cast h
    linarith
  by_cases hl : r < 2*L
  · have hL : (r:ℝ)/2 < (L:ℝ) := by
      have h : (r:ℝ) < 2*(L:ℝ) := by exact_mod_cast hl
      linarith
    have hUpper : (L:ℝ) ≤ H := by exact_mod_cast hLH
    have hc : (r:ℝ)-L ≤ r := by exact_mod_cast (show r-L ≤ r by omega)
    have hE : (↑(r%2) : ℝ) ≤ L := by exact_mod_cast he
    have hM : max (↑(r%2) : ℝ) ((r:ℝ)-L) ≤ L := max_le hE (by linarith)
    have hR : (r:ℝ)/2 ≤ r := by
      have h : (0:ℝ) ≤ r := by exact_mod_cast (show 0 ≤ r by omega)
      linarith
    refine ⟨L,max (↑(r%2) : ℝ) ((r:ℝ)-L),le_rfl,hUpper,le_max_left _ _,max_le (hHalf.trans hR) hc,?_⟩
    have hY := le_max_right (↑(r%2) : ℝ) ((r:ℝ)-L)
    rw [starReal,min_eq_right (by linarith : (r:ℝ)-L ≤ (r:ℝ)/2)]
    exact ⟨by linarith,le_rfl,by linarith⟩
  · have hL : (L:ℝ) ≤ (r:ℝ)/2 := by
      have h : 2*(L:ℝ) ≤ (r:ℝ) := by exact_mod_cast (show 2*L ≤ r by omega)
      linarith
    have hR : (r:ℝ)/2 ≤ r := by
      have h : (0:ℝ) ≤ r := by exact_mod_cast (show 0 ≤ r by omega)
      linarith
    refine ⟨(r:ℝ)/2,(r:ℝ)/2,hL,hR.trans (by exact_mod_cast hH),hHalf,hR,?_⟩
    rw [starReal,min_eq_left (by linarith : (r:ℝ)/2 ≤ (r:ℝ)-L)]
    exact ⟨by linarith,by linarith,by linarith⟩

private theorem star_grid_upper (r L p a b c d : ℤ)
    (ha : parityOK (r%2) r a) (hb : (L ≤ b) ∧ (b-L)%2 = 0)
    (hc : (c-r%2)%2 = 0) (hd : (d-r%2)%2 = 0)
    (s₀ : p ≤ a+b-c-d) (s₁ : p ≤ a-b+c-d) (s₂ : p ≤ a-b-c+d) (s₃ : p ≤ -a+b+c+d) :
    p ≤ starGrid r L := by
  obtain ⟨_,hA,hP⟩ := ha
  obtain ⟨hB,hQ⟩ := hb
  unfold starGrid
  split
  · omega
  · have hp : p ≤ r/2 := by omega
    have hpar : (p-(L+3*(r%2)))%2 = 0 ∨ p < r/2 := by
      by_contra! h
      have h0 : p+1 ≤ a+b-c-d := by omega
      have h1 : p+1 ≤ a-b+c-d := by omega
      have h2 : p+1 ≤ a-b-c+d := by omega
      have h3 : p+1 ≤ -a+b+c+d := by omega
      omega
    omega

private theorem star_grid_lower (r L H : ℤ) (hr : 0 ≤ r) (he : r%2 ≤ L)
    (hH : r ≤ H) (hLH : L ≤ H) (hp : (H-L)%2 = 0)
    (hzero : r%2 = 0 → L = 0) :
    ∃ b y : ℤ, parityOK L H b ∧ parityOK (r%2) r y ∧
      starGrid r L ≤ r+b-2*y ∧ starGrid r L ≤ r-b ∧ starGrid r L ≤ -r+b+2*y := by
  unfold starGrid
  by_cases hr' : r = 1
  · subst r
    norm_num at he
    refine ⟨L,1,⟨le_rfl,hLH,by omega⟩,⟨by omega,le_rfl,by omega⟩,?_⟩
    rw [ite_eq_left (by omega : 1 < 2*L)]
    omega
  by_cases h : r < 2*L
  · rw [ite_eq_left h]
    by_cases hl : r-r%2 ≤ L
    · refine ⟨L,r%2,⟨le_rfl,hLH,by omega⟩,⟨le_rfl,by omega,by omega⟩,?_⟩
      omega
    · let y := r%2+2*((r-L-r%2+1)/2)
      refine ⟨L,y,⟨le_rfl,hLH,by omega⟩,?_⟩
      unfold y parityOK
      omega
  · rw [ite_eq_right h]
    let p := r/2-(r/2-(L+3*(r%2)))%2
    let b := r-p
    let y := p+((r%2-p)%2)
    refine ⟨b,y,?_⟩
    unfold b y p parityOK
    by_cases hh : r%2 = 0
    · have := hzero hh
      omega
    · omega


private theorem star_delta (r L : ℤ) (hr : 0 ≤ r)
    (hzero : r%2 = 0 → L = 0) :
    (starReal r L - starGrid r L = 3/2 ↔
      r%2 = 1 ∧ 2*L ≤ r ∧ (r/2)%2 ≠ (L+3)%2) ∧
    (r%2 = 0 → starReal r L - starGrid r L = ((r/2)%2 : ℤ)) := by
  unfold starReal starGrid
  by_cases h : r < 2*L
  · have h' : (r:ℝ)-L ≤ (r:ℝ)/2 := by
      have hcast : (r:ℝ) < 2*(L:ℝ) := by exact_mod_cast h
      linarith
    rw [min_eq_right h',ite_eq_left h,Int.cast_sub,sub_self]
    constructor
    · constructor
      · norm_num
      · omega
    · intro heven
      have hL := hzero heven
      omega
  rw [min_eq_left (by
    have hcast : 2*(L:ℝ) ≤ r := by exact_mod_cast (show 2*L ≤ r by omega)
    linarith : (r:ℝ)/2 ≤ (r:ℝ)-L),ite_eq_right h]
  have hdiv : (r:ℝ) = 2*((r/2:ℤ):ℝ) + ((r%2:ℤ):ℝ) := by
    exact_mod_cast (show r = 2*(r/2)+r%2 by omega)
  have heven (heven : r%2 = 0) : (r/2-(L+3*(r%2)))%2 = (r/2)%2 := by simp [hzero heven,heven]
  constructor
  · by_cases hr0 : r%2 = 0
    · rw [heven hr0,Int.cast_sub,hdiv,hr0]
      have hi : (r/2)%2 = 0 ∨ (r/2)%2 = 1 := by omega
      rcases hi with hi|hi <;> rw [hi] <;> constructor <;> intro h' <;> norm_num at h'
    · have hr1 : r%2 = 1 := by omega
      rw [hr1,Int.cast_sub,hdiv,hr1]
      have hi : (r/2-(L+3*(1:ℤ)))%2 = 0 ∨ (r/2-(L+3*(1:ℤ)))%2 = 1 := by omega
      rcases hi with hi|hi <;> rw [hi]
      · constructor
        · intro h'
          push_cast at h'
          linarith
        · intro h'
          obtain ⟨_,_,h'⟩ := h'
          omega
      · constructor
        · intro _
          exact ⟨rfl,by omega,by omega⟩
        · intro _
          push_cast
          ring
  · intro hr0
    rw [heven hr0,Int.cast_sub,hdiv,hr0]
    push_cast
    ring

def leafFloor (r : ℕ) (n : Fin 4 → ℕ) : ℤ :=
  (max (n 1) (max (n 2) (n 3)) : ℤ) * (r % 2 : ℕ)

def Scores (r : ℕ) (n : Fin 4 → ℕ) (R : FourPatterns.Rows) (u : ℝ) (g : ℤ) : Prop :=
  (∃ x, Bounds r n x ∧ ∀ S ∈ R, u ≤ RowScore S x) ∧
  (∀ t : ℝ, ∀ x, Bounds r n x → (∀ S ∈ R, t ≤ RowScore S x) → t ≤ u) ∧
  (∃ z, GoodGrid r n z ∧ ∀ S ∈ R, (g:ℝ) ≤ RowScore S (fun i => z i)) ∧
  (∀ p : ℤ, ∀ z, GoodGrid r n z → (∀ S ∈ R, (p:ℝ) ≤ RowScore S (fun i => z i)) → p ≤ g)

private theorem scores_perm (R : FourPatterns.Rows) (p : Equiv.Perm (Fin 4))
    (hp : FourPatterns.liftRows p R = R) (r : ℕ) (n : Fin 4 → ℕ) (u : ℝ) (g : ℤ)
    (h : Scores r (n ∘ p) R u g) : Scores r n R u g := by
  have hscore (S : Finset (Fin 4)) (v : Fin 4 → ℝ) :
      RowScore S (v ∘ p) = RowScore (S.image p) v := by
    unfold RowScore
    rw [← Equiv.sum_comp p (fun i => (if i ∈ S.image p then (1 : ℝ) else -1) * v i)]
    simp [mem_image, p.injective.eq_iff]
  have hforward (t : ℝ) (x : Fin 4 → ℝ) (hs : ∀ S ∈ R, t ≤ RowScore S x) :
      ∀ S ∈ R, t ≤ RowScore S (x ∘ p) := by
    intro S hS
    rw [hscore]
    apply hs
    rw [← hp]
    exact mem_image_of_mem _ hS
  have hback (t : ℝ) (x : Fin 4 → ℝ) (hs : ∀ S ∈ R, t ≤ RowScore S x) :
      ∀ S ∈ R, t ≤ RowScore S (x ∘ p.symm) := by
    intro S hS
    rw [← hp] at hS
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    rw [← hscore]
    simpa [Function.comp_def] using hs U hU
  obtain ⟨⟨v,hv,hs⟩,hreal,⟨z,hz,hzs⟩,hgrid⟩ := h
  refine ⟨⟨v ∘ p.symm,fun i => ?_,hback _ _ hs⟩,fun t x hx hr => ?_,
    ⟨z ∘ p.symm,fun i => ?_,hback _ _ hzs⟩,fun t x hx hr => ?_⟩
  · simpa [Function.comp_def] using hv (p.symm i)
  · exact hreal t (x ∘ p) (fun i => hx (p i)) (hforward _ _ hr)
  · simpa [Function.comp_def] using hz (p.symm i)
  · exact hgrid t (x ∘ p) (fun i => hx (p i)) (hforward _ _ hr)

private theorem star_labeled (r : ℕ) (n : Fin 4 → ℕ)
    (hn : 0 < n 1) (h0 : n 0 = 1) (h2 : n 2 = 1) (h3 : n 3 = 1) :
    Scores r n FourPatterns.starAndTriple (starReal r (leafFloor r n)) (starGrid r (leafFloor r n)) := by
  let L := leafFloor r n
  let H : ℤ := n 1 * (r : ℤ)
  have hl : L = (n 1 : ℤ) * (r%2 : ℕ) := by simp [L,leafFloor,h2,h3,Nat.one_le_iff_ne_zero.mpr hn.ne']
  obtain ⟨hL₀,hH₀,hLH,hpX⟩ := endpoints r (n 1) hn
  have hL : (r:ℤ)%2 ≤ L := by rw [hl]; exact_mod_cast hL₀
  have hH : (r:ℤ) ≤ H := by unfold H; exact_mod_cast hH₀
  have hLH' : L ≤ H := by rw [hl]; exact hLH
  have hp : (H-L)%2 = 0 := by rw [hl]; exact hpX
  have hzero : (r:ℤ)%2 = 0 → L = 0 := by
    intro h
    have h' : r%2 = 0 := by omega
    simp [hl,h']
  have hR : (0:ℤ) ≤ r := by omega
  obtain ⟨b,y,hb,hbu,hy,hyu,h₁,h₂,h₃⟩ := star_real_lower r L H hR hL hH hLH'
  obtain ⟨d,z,hd,hz,hd₁,hd₂,hd₃⟩ := star_grid_lower r L H hR hL hH hLH' hp hzero
  have he : parityOK ((r:ℤ)%2) r r := ⟨by omega,le_rfl,by omega⟩
  change Scores r n FourPatterns.starAndTriple (starReal r L) (starGrid r L)
  refine ⟨⟨![(r:ℝ),b,y,y],?_,?_⟩,?_,⟨![r,d,z,z],?_,?_⟩,?_⟩
  · intro i
    have hrr : ((r:ℤ)%2:ℤ) ≤ (r:ℤ) := by omega
    fin_cases i
    · simp [h0]
      exact_mod_cast hrr
    · simpa [hl,H] using And.intro hb hbu
    · simpa [h2,Int.natCast_emod] using And.intro hy hyu
    · simpa [h3,Int.natCast_emod] using And.intro hy hyu
  · intro S hS
    simp only [FourPatterns.starAndTriple, mem_insert, mem_singleton] at hS
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> push_cast at * <;> linarith
  · intro t x hx hs
    have ha := (hx 0).2
    have hb' := (hx 1).1
    simp only [h0,Nat.cast_one,one_mul,Int.cast_natCast] at ha
    rw [← hl] at hb'
    have s₀ := hs {0,1} (by decide)
    have s₁ := hs {0,2} (by decide)
    have s₂ := hs {0,3} (by decide)
    have s₃ := hs {1,2,3} (by decide)
    norm_num [row_expr] at s₀ s₁ s₂ s₃
    exact star_real_upper r L t (x 0) (x 1) (x 2) (x 3) ha hb' (by linarith) (by linarith) (by linarith) (by linarith)
  · intro i
    fin_cases i
    · simpa [h0,Int.natCast_emod] using he
    · simpa [hl,H] using hd
    · simpa [h2,Int.natCast_emod] using hz
    · simpa [h3,Int.natCast_emod] using hz
  · intro S hS
    simp only [FourPatterns.starAndTriple, mem_insert, mem_singleton] at hS
    have h1 : (starGrid r L : ℝ) ≤ r+(d:ℝ)-2*z := by exact_mod_cast hd₁
    have h2' : (starGrid r L : ℝ) ≤ r-(d:ℝ) := by exact_mod_cast hd₂
    have h3' : (starGrid r L : ℝ) ≤ -(r:ℝ)+d+2*z := by exact_mod_cast hd₃
    rcases hS with rfl|rfl|rfl|rfl <;> norm_num [row_expr] <;> linarith
  · intro p v hv hs
    have ha := hv 0
    have hb' := hv 1
    have hc := hv 2
    have hd' := hv 3
    simp only [h0,h2,h3,Nat.cast_one,one_mul,Int.natCast_emod] at ha hc hd'
    rw [← hl] at hb'
    have s₀ := hs {0,1} (by decide)
    have s₁ := hs {0,2} (by decide)
    have s₂ := hs {0,3} (by decide)
    have s₃ := hs {1,2,3} (by decide)
    norm_num [row_expr] at s₀ s₁ s₂ s₃
    exact star_grid_upper r L p (v 0) (v 1) (v 2) (v 3) ha ⟨hb'.1,hb'.2.2⟩ hc.2.2 hd'.2.2
      (by exact_mod_cast (show (p:ℝ) ≤ (v 0:ℝ)+v 1-v 2-v 3 by linarith))
      (by exact_mod_cast (show (p:ℝ) ≤ (v 0:ℝ)-v 1+v 2-v 3 by linarith))
      (by exact_mod_cast (show (p:ℝ) ≤ (v 0:ℝ)-v 1-v 2+v 3 by linarith))
      (by exact_mod_cast (show (p:ℝ) ≤ -(v 0:ℝ)+v 1+v 2+v 3 by linarith))


private theorem star_scores (r : ℕ) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (h0 : n 0 = 1)
    (hAllowed : Allowed FourPatterns.starAndTriple (univ.filter (fun i => 1 < n i))) :
    Scores r n FourPatterns.starAndTriple (starReal r (leafFloor r n)) (starGrid r (leafFloor r n)) := by
  let L := univ.filter (fun i => 1 < n i)
  have single (i : Fin 4) (hi : i ∉ L) : n i = 1 := by
    simp [L] at hi
    exact le_antisymm hi (hn i)
  rcases allowed_star L (Or.inl hAllowed) with h|h|h|h
  · exact star_labeled r n (hn 1) h0 (single _ (fun a => by simpa using h a))
      (single _ (fun a => by simpa using h a))
  · exact star_labeled r n (hn 1) h0 (single _ (fun a => by simpa using h a))
      (single _ (fun a => by simpa using h a))
  · have hL : leafFloor r (n ∘ Equiv.swap 1 2) = leafFloor r n := by
      simp [leafFloor, Equiv.swap_apply_of_ne_of_ne, max_left_comm]
    rw [← hL]
    refine scores_perm _ (Equiv.swap 1 2) (by decide) r n _ _ ?_
    apply star_labeled r (n ∘ Equiv.swap 1 2) (hn _) ?_ ?_ ?_
    · simpa [Equiv.swap_apply_of_ne_of_ne] using h0
    all_goals apply single
    all_goals intro a
    all_goals have hm := mem_singleton.mp (h a)
    all_goals revert hm
    all_goals decide
  · have hL : leafFloor r (n ∘ Equiv.swap 1 3) = leafFloor r n := by
      simp [leafFloor, Equiv.swap_apply_of_ne_of_ne, max_comm]
    rw [← hL]
    refine scores_perm _ (Equiv.swap 1 3) (by decide) r n _ _ ?_
    apply star_labeled r (n ∘ Equiv.swap 1 3) (hn _) ?_ ?_ ?_
    · simpa [Equiv.swap_apply_of_ne_of_ne] using h0
    all_goals apply single
    all_goals intro a
    all_goals have hm := mem_singleton.mp (h a)
    all_goals revert hm
    all_goals decide


private theorem star_le_one (r L : ℤ)
    (hn : ¬ (r%2 = 1 ∧ 2*L ≤ r ∧ (r/2)%2 ≠ (L+3)%2)) :
    starReal r L - starGrid r L ≤ 1 := by
  unfold starReal starGrid
  by_cases h : r < 2*L
  · rw [ite_eq_left h,Int.cast_sub]
    linarith [min_le_right ((r:ℝ)/2) ((r:ℝ)-L)]
  rw [ite_eq_right h,Int.cast_sub]
  have hdiv : (r:ℝ) = 2*((r/2:ℤ):ℝ) + ((r%2:ℤ):ℝ) := by
    exact_mod_cast (show r = 2*(r/2)+r%2 by omega)
  have hmin := min_le_left ((r:ℝ)/2) ((r:ℝ)-L)
  have hmax : min ((r:ℝ)/2) ((r:ℝ)-L) ≤ (2*((r/2:ℤ):ℝ) + ((r%2:ℤ):ℝ))/2 := by rw [← hdiv]; exact hmin
  have hp : r%2 = 0 ∨ r%2 = 1 := by omega
  rcases hp with hp|hp
  · have hi : (↑((r/2-(L+3*(r%2)))%2) : ℝ) ≤ 1 := by
      exact_mod_cast (show (r/2-(L+3*(r%2)))%2 ≤ 1 by omega)
    rw [hp,Int.cast_zero] at hmax
    linarith
  · have he : (r/2-(L+3*(r%2)))%2 = 0 := by omega
    rw [he,Int.cast_zero]
    rw [hp,Int.cast_one] at hmax
    linarith


private theorem star_gap (r : ℕ) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (h0 : n 0 = 1)
    (hAllowed : Allowed FourPatterns.starAndTriple (univ.filter (fun i => 1 < n i))) :
    let L := leafFloor r n
    let d := starReal r L - starGrid r L
    (d = 3/2 ↔ SharpCase r n FourPatterns.starAndTriple) ∧
    (¬ SharpCase r n FourPatterns.starAndTriple → starReal r L ≤ (starGrid r L : ℝ) + 1) ∧
    (r%2 = 0 → d = ((r/2)%2 : ℕ)) := by
  intro L d
  have hzero : (r:ℤ)%2 = 0 → L = 0 := by
    intro h
    have h' : r%2 = 0 := by omega
    simp [L,leafFloor,h']
  have hd := star_delta (r:ℤ) L (by omega) hzero
  have hOdd (hr : r%2 = 1) :
      (2*L ≤ (r:ℤ) ∧ ((r:ℤ)/2)%2 ≠ (L+3)%2) ↔
        (∀ i, 2*n i ≤ r) ∧ (r/2)%2 ≠ (∑ i, n i)%2 := by
    let a := max (n 1) (max (n 2) (n 3))
    have hL : L = a := by simp [L,leafFloor,hr,a]
    have ha₁ : n 1 ≤ a := le_max_left _ _
    have ha₂ : n 2 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
    have ha₃ : n 3 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
    have ha₀ : n 0 ≤ a := by rw [h0]; have h := hn 1; omega
    have h₁ : 1 ≤ n 1 := hn 1
    have h₂ : 1 ≤ n 2 := hn 2
    have h₃ : 1 ≤ n 3 := hn 3
    have hsum : (∑ i : Fin 4, n i) = a+3 := by
      let S := univ.filter (fun i => 1 < n i)
      have single (i : Fin 4) (h : i ∉ S) : n i = 1 := by
        simp [S] at h
        exact le_antisymm h (hn i)
      rw [Fin.sum_univ_four,h0]
      rcases allowed_star S (Or.inl hAllowed) with h|h|h|h
      · simp [a,single 1 (fun hz => by simpa using h hz),single 2 (fun hz => by simpa using h hz),
          single 3 (fun hz => by simpa using h hz)]
      · simp [a,single 2 (fun hz => by simpa using h hz),single 3 (fun hz => by simpa using h hz)]
        omega
      · simp [a,single 1 (fun hz => by simpa using h hz),single 3 (fun hz => by simpa using h hz)]
        omega
      · simp [a,single 1 (fun hz => by simpa using h hz),single 2 (fun hz => by simpa using h hz)]
        omega
    rw [hL,hsum]
    norm_cast
    constructor
    · rintro ⟨h, hp⟩
      refine ⟨fun i => ?_,hp⟩
      have hni : n i ≤ a := by
        fin_cases i
        · exact ha₀
        · exact ha₁
        · exact ha₂
        · exact ha₃
      omega
    · rintro ⟨h, hp⟩
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      refine ⟨?_,hp⟩
      dsimp [a]
      omega
  have hiff : d = 3/2 ↔ SharpCase r n FourPatterns.starAndTriple := by
    constructor
    · intro he
      obtain ⟨hr,hL,hP⟩ := hd.1.mp he
      have hr' : r%2 = 1 := by omega
      exact ⟨rfl,hr',(hOdd hr').mp ⟨hL,hP⟩⟩
    · rintro ⟨_,hr,hL,hP⟩
      exact hd.1.mpr ⟨by omega,(hOdd hr).mpr ⟨hL,hP⟩⟩
  refine ⟨hiff,?_,fun hr => ?_⟩
  · intro hp
    have hn : ¬ ((r:ℤ)%2 = 1 ∧ 2*L ≤ r ∧ ((r:ℤ)/2)%2 ≠ (L+3)%2) := by
      intro h
      exact hp (hiff.mp (hd.1.mpr h))
    have h := star_le_one (r:ℤ) L hn
    linarith
  · have he := hd.2 (by omega : (r:ℤ)%2 = 0)
    have he' : ((r:ℤ)/2)%2 = (((r/2)%2:ℕ):ℤ) := by omega
    rw [he'] at he
    exact he.trans (Int.cast_natCast _)



/-- The star has one central axis. Its leaves have positive multiplicities
with at most one repeated column. Both optima are attained. -/
theorem star_formula (r : ℕ) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (h0 : n 0 = 1)
    (hAllowed : Allowed FourPatterns.starAndTriple (univ.filter (fun i => 1 < n i))) :
    let L := leafFloor r n
    let u := starReal r L
    let g := starGrid r L
    Scores r n FourPatterns.starAndTriple u g ∧
    (u - g = 3/2 ↔ SharpCase r n FourPatterns.starAndTriple) ∧
    (¬ SharpCase r n FourPatterns.starAndTriple → u ≤ (g:ℝ) + 1) ∧
    (r%2 = 0 → u - g = ((r/2)%2 : ℕ)) :=
  ⟨star_scores r n hn h0 hAllowed,star_gap r n hn h0 hAllowed⟩

end D5.S3.Combinatorics.Polycubes.FourPatternStar
