/- GID: D5/S3/Observer/Conditioning/HalfTurnParityAntichains
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/HalfTurnParityAntichains
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Near a half-turn resonance, oriented parity antichains give the exact first radius admitting 36 noisy parity readings. -/
import D5.S3.Observer.Conditioning.QuarterTurnParityNoise
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Finset.SymmDiff

noncomputable section
namespace D5.S3.Observer.Conditioning.HalfTurnParityAntichains
open NonwrappingCubePhaseFits NoisyCubeIntegerAgreement
open scoped symmDiff

export QuarterTurnParityNoise (Preparation observed)
open QuarterTurnParityNoise (role trial)

/-- A third of the target contrast as step permits a simultaneous fit of three weight layers. -/
def thirdFit (d r : ℝ) : Preparation := ⟨d,r,((-d : ℝ) : Phase),fun _ => ((d/3 : ℝ) : Phase)⟩

private theorem sign_steps (p : Preparation) (many : Fintype.card (Word 6) < 2 * observed p) :
    ∀ i, ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ‖p.increments i - s • (p.x : Phase)‖ ≤ 2*p.radius := by
  intro i
  obtain ⟨x,hin,hx,hy⟩ := edge (trial p) p.radius i many
  let s := value (role (insert i x)) - value (role x)
  have hs : s=1 ∨ s= -1 := by
    have h : x.card % 2 = 0 ∨ x.card % 2 = 1 := by omega
    rcases h with h|h <;> simp [s,value,role,Finset.card_insert_of_notMem hin,Nat.add_mod,h]
  refine ⟨s,hs,?_⟩
  have eq : p.increments i - s • (p.x : Phase) =
      offsetError (trial p) (insert i x) - offsetError (trial p) x := by
    simp only [offsetError,trial,Finset.sum_insert hin,s,sub_smul]
    abel
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2 |>.trans_eq (by ring))

private def oriented (s : Word 6) (x : Word 6) := x ∆ s

private theorem orient_twice (s x : Word 6) : oriented s (oriented s x) = x := by
  ext i
  simp only [oriented,Finset.mem_symmDiff]
  tauto

private theorem orient_parity : ∀ s x : Word 6, (oriented s x).card % 2 = (s.card+x.card)%2 := by
  decide +kernel

private theorem orientation_sum (e : Fin 6 → ℤ) (sign : ∀ i, e i=1 ∨ e i= -1) (x : Word 6) :
    let s := Finset.univ.filter fun i => e i= -1
    (∑ i ∈ x, e i) = ((oriented s x).card : ℤ) - s.card := by
  intro s
  have coord (i : Fin 6) : (if i ∈ x then e i else 0) =
      (if i ∈ oriented s x then (1:ℤ) else 0) - (if i ∈ s then 1 else 0) := by
    rcases sign i with h|h <;> by_cases hx : i∈x <;> simp [s,oriented,Finset.mem_symmDiff,h,hx]
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => coord i)
  simpa [Finset.sum_sub_distrib] using eq

private theorem even_antichain_size (f : Finset (Word 6))
    (anti : IsAntichain (· ⊆ ·) (f : Set (Word 6))) (even : ∀ x ∈ f, x.card%2=0) : f.card ≤ 15 := by
  have lym := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜:=ℚ) anti
  have each (x : Word 6) (hx : x∈f) : (15:ℚ)⁻¹ ≤ ((Fintype.card (Fin 6)).choose x.card : ℚ)⁻¹ := by
    have top : x.card ≤ 6 := by simpa using x.card_le_univ
    have rank := even x hx
    have h : x.card=0 ∨ x.card=2 ∨ x.card=4 ∨ x.card=6 := by omega
    rcases h with h|h|h|h <;> norm_num [h,Nat.choose]
  have le := (Finset.sum_le_sum each).trans lym
  simp at le
  exact_mod_cast (show (f.card:ℚ) ≤ 15 by linarith)

private theorem split_size (f : Finset (Word 6))
    (anti : ∀ x ∈ f, ∀ y ∈ f, x ⊆ y → x.card%2=y.card%2 → y.card-x.card < 6 → x=y) : f.card ≤ 35 := by
  classical
  let even := f.filter fun x => x.card%2=0
  let odd := f.filter fun x => ¬x.card%2=0
  have od : IsAntichain (· ⊆ ·) (odd : Set (Word 6)) := by
    intro x hx y hy ne xy
    obtain ⟨ax,rx⟩ := Finset.mem_filter.mp hx
    obtain ⟨by',ry⟩ := Finset.mem_filter.mp hy
    have top : y.card≤6 := by simpa using y.card_le_univ
    exact ne (anti x ax y by' xy (by omega) (by omega))
  have left : even.card ≤ 15 := by
    by_cases emp : (∅ : Word 6) ∈ even
    · have subset : even ⊆ {∅,Finset.univ} := by
        intro z hz
        obtain ⟨zf,zp⟩ := Finset.mem_filter.mp hz
        by_cases high : z.card=6
        · have all : z=Finset.univ := Finset.eq_univ_of_card z (by simpa using high)
          simp [all]
        · have top : z.card≤6 := by simpa using z.card_le_univ
          have zero := anti ∅ (Finset.mem_filter.mp emp).1 z zf (Finset.empty_subset z)
            (by simpa using zp.symm) (by simp; omega)
          simp [←zero]
      have upper := Finset.card_le_card subset
      have pair : ({∅,Finset.univ} : Finset (Word 6)).card ≤ 2 := by decide +kernel
      omega
    · apply even_antichain_size even _ (fun _ hx => (Finset.mem_filter.mp hx).2)
      intro x hx y hy ne xy
      obtain ⟨xf,xp⟩ := Finset.mem_filter.mp hx
      obtain ⟨yf,yp⟩ := Finset.mem_filter.mp hy
      have xne : x ≠ ∅ := by rintro rfl; exact emp hx
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr xne)
      have top : y.card≤6 := by simpa using y.card_le_univ
      exact ne (anti x xf y yf xy (xp.trans yp.symm) (by omega))
  have right : odd.card ≤ 20 := by simpa [Nat.choose] using od.sperner
  have counts : even.card + odd.card = f.card := Finset.card_filter_add_card_filter_not _
  omega

private theorem change_count : ∀ s x y : Word 6, oriented s x ⊆ oriented s y →
    (different x y).card = (oriented s y).card - (oriented s x).card := by
  intro s x y xy
  have eq : different x y = oriented s y \ oriented s x := by
    ext i
    have h (h : i∈oriented s x) := xy h
    by_cases hs : i∈s <;> by_cases hx : i∈x <;> by_cases hy : i∈y <;>
      simp_all [different,oriented,Finset.mem_symmDiff]
  rw [eq,Finset.card_sdiff_of_subset xy]

private theorem no_even_chord (d r : ℝ) (dlo : 0 ≤ d) (dhi : d ≤ 3/22) (small : r < d/3)
    (h : ℕ) (choices : h=2 ∨ h=4) :
    2*(h+1:ℝ)*r < ‖(h:ℤ) • (d : Phase)‖ := by
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,UnitAddCircle.norm_eq]
  let j := round (((h:ℤ):ℝ)*d)
  change 2*((h:ℝ)+1)*r < |((h:ℤ):ℝ)*d - (j:ℝ)|
  have a := le_abs_self (((h:ℤ):ℝ)*d - (j:ℝ))
  have b := neg_le_abs (((h:ℤ):ℝ)*d - (j:ℝ))
  by_cases hj : j ≤ 0
  · have hj' : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    rcases choices with h|h <;> subst_vars <;> norm_num at a b ⊢ <;> linarith
  · have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    rcases choices with h|h <;> subst_vars <;> norm_num at a b ⊢ <;> linarith

private theorem middle_gap (d r : ℝ) (lo : 3/22 ≤ d) (small : r < (1-4*d)/10)
    (h : ℕ) (choices : h=2 ∨ h=4) : 2*(h+1:ℝ)*r < ‖(h:ℤ) • (d : Phase)‖ := by
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,UnitAddCircle.norm_eq]
  let j := round (((h:ℤ):ℝ)*d)
  change 2*((h:ℝ)+1)*r < |((h:ℤ):ℝ)*d - (j:ℝ)|
  have low := le_abs_self (((h:ℤ):ℝ)*d - (j:ℝ))
  have high := neg_le_abs (((h:ℤ):ℝ)*d - (j:ℝ))
  by_cases hj : j ≤ 0
  · have hj' : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    rcases choices with h|h <;> subst_vars <;> norm_num at low high ⊢ <;> linarith
  · have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    rcases choices with h|h <;> subst_vars <;> norm_num at low high ⊢ <;> linarith

private theorem antichain_bound (p : Preparation)
    (clear : ∀ h : ℕ, h=2 ∨ h=4 → 2*(h+1:ℝ)*p.radius < ‖(h:ℤ) • (p.x : Phase)‖) :
    observed p ≤ 35 := by
  classical
  by_contra! large
  have many : Fintype.card (Word 6) < 2*observed p := by simp [Word]; omega
  choose e sign close using sign_steps p many
  let neg := Finset.univ.filter fun i => e i= -1
  let err (i : Fin 6) := p.increments i-e i • (p.x:Phase)
  let keep := retained (trial p) p.radius
  let moved := keep.image (oriented neg)
  have inj : Function.Injective (oriented neg) := Function.LeftInverse.injective (orient_twice neg)
  have same : moved.card = observed p := Finset.card_image_of_injective _ inj
  have expand (a : Word 6) : (∑ i ∈ a, p.increments i) =
      (∑ i ∈ a,e i) • (p.x:Phase) + ∑ i ∈ a,err i := by
    simp only [err,Finset.sum_sub_distrib,Finset.sum_smul]
    abel
  have anti : ∀ x ∈ moved, ∀ y ∈ moved, x ⊆ y → x.card%2=y.card%2 → y.card-x.card<6 → x=y := by
    intro x hx y hy xy parity shortPair
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    by_contra differentWords
    let n := (oriented neg b).card-(oriented neg a).card
    have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨xy,differentWords⟩)
    have top : (oriented neg b).card ≤ 6 := by simpa using (oriented neg b).card_le_univ
    have choices : n=2 ∨ n=4 := by dsimp [n]; omega
    have hc : (different b a).card = n := by
      have reverse : different b a = different a b := by
        ext i
        simp only [different, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_comm
      rw [reverse,change_count neg a b xy]
    have sigA := orientation_sum e sign a
    have sigB := orientation_sum e sign b
    have ds : (∑ i∈b,e i)-(∑ i∈a,e i)=(n:ℤ) := by
      change (∑ i∈a,e i)=((oriented neg a).card:ℤ) - neg.card at sigA
      change (∑ i∈b,e i)=((oriented neg b).card:ℤ) - neg.card at sigB
      dsimp [n]
      omega
    have roleEq : role a=role b := by
      rw [orient_parity,orient_parity] at parity
      have eq : a.card%2=b.card%2 := by omega
      simp only [role,eq]
    have ident : (n:ℤ) • (p.x:Phase) =
        (offsetError (trial p) b-offsetError (trial p) a) -
        ((∑ i∈b,err i)-(∑ i∈a,err i)) := by
      simp only [offsetError,trial,roleEq,expand,← ds,sub_smul]
      abel
    have endNorm := (norm_sub_le (offsetError (trial p) b) (offsetError (trial p) a)).trans
      (add_le_add (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
    have bitNorm := sum_difference_bound err close b a
    rw [hc] at bitNorm
    have entire := (norm_sub_le _ _).trans (add_le_add endNorm bitNorm)
    rw [← ident] at entire
    have impossible := clear n choices
    linarith
  have tooFew := split_size moved anti
  omega


private def layers : Finset (Word 6) :=
  Finset.univ.filter fun s => s.card=2 ∨ s.card=4 ∨ s.card=5

private theorem layer_size : layers.card=36 := by decide +kernel

private theorem digits (x : Word 6) : (if role x then (1:ℤ) else 0) = (x.card%2:ℕ) := by
  have bound := Nat.mod_lt x.card (by decide : 0<2)
  by_cases h : x.card%2=1
  · simp [role,h]
  · have hz : x.card%2=0 := by omega
    simp [role,hz]

private theorem reaches (d r : ℝ) (lo : 0≤d) (hi : d≤3/22) (enough : d/3≤r) :
    36 ≤ observed (thirdFit d r) := by
  classical
  have bound : |d/3| ≤ (1:ℝ)/2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have circle : ‖((d/3 : ℝ) : Phase)‖ = d/3 := by
    rw [(AddCircle.norm_coe_eq_abs_iff (p:=(1:ℝ)) (by norm_num)).2 (by simpa using bound),
      abs_of_nonneg (by linarith)]
  have negCircle : ‖((-(d/3) : ℝ) : Phase)‖ = d/3 := by rw [AddCircle.coe_neg,norm_neg,circle]
  rw [←layer_size]
  change layers.card ≤ (Finset.univ.filter fun a : Word 6 =>
    ‖((-d : ℝ) : Phase) + (∑ _i∈a, ((d/3 : ℝ) : Phase)) -
      (if role a then (1:ℤ) else 0) • (d : Phase)‖ ≤ r).card
  apply Finset.card_le_card
  intro a ha
  obtain ⟨_,which⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [Finset.sum_const,←AddCircle.coe_nsmul,←AddCircle.coe_add,digits,←AddCircle.coe_zsmul,
    ←AddCircle.coe_sub,nsmul_eq_mul,zsmul_eq_mul]
  let residue := -d+(a.card:ℝ)*(d/3)-((a.card%2:ℕ):ℝ)*d
  change ‖(residue:Phase)‖≤r
  rcases which with h|h|h
  · have eq : residue = -(d/3) := by dsimp [residue]; rw [h]; norm_num; ring
    rw [eq,negCircle]
    exact enough
  · have eq : residue = d/3 := by dsimp [residue]; rw [h]; norm_num; ring
    rw [eq,circle]
    exact enough
  · have eq : residue = -(d/3) := by dsimp [residue]; rw [h]; norm_num; ring
    rw [eq,negCircle]
    exact enough

/-- The common-step fit hits every address of weight two or three at zero residual. -/
def middleFit (x r : ℝ) : Preparation :=
  ⟨x, r, ((-2*x : ℝ) : Phase), fun _ => (x : Phase)⟩

private theorem middleFit_lower (x r : ℝ) (hr : 0 ≤ r) : 35 ≤ observed (middleFit x r) := by
  classical
  let menu := Finset.univ.filter fun a : Word 6 => a.card = 2 ∨ a.card = 3
  have size : menu.card = 35 := by decide +kernel
  rw [← size]
  change menu.card ≤ (retained (trial (middleFit x r)) r).card
  apply Finset.card_le_card
  intro a ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change ‖((-2*x : ℝ) : Phase) + (∑ _i∈a, (x : Phase)) -
    (if role a then (1:ℤ) else 0) • (x : Phase)‖ ≤ r
  rw [Finset.sum_const, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, digits,
    ← AddCircle.coe_zsmul, ← AddCircle.coe_sub, nsmul_eq_mul, zsmul_eq_mul]
  let residue := -2*x+(a.card:ℝ)*x-((a.card%2:ℕ):ℝ)*x
  change ‖(residue : Phase)‖ ≤ r
  have zero : residue=0 := by
    rcases (Finset.mem_filter.mp ha).2 with h | h
    all_goals dsimp [residue]
    all_goals rw [h]
    all_goals norm_num
    all_goals ring
  simpa only [zero, AddCircle.coe_zero, norm_zero] using hr

private theorem short_integer_clearance (p : Preparation) (lo : 0 ≤ p.x) (hi : p.x ≤ 1/5)
    (small : p.radius < p.x/8) : separated 6 (trial p).contrast p.radius := by
  have pos (k : ℤ) (hk : 1 ≤ k) (hcap : k ≤ 4) :
      8*p.radius < ‖k • (p.x : Phase)‖ := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, UnitAddCircle.norm_eq]
    let j := round ((k : ℝ)*p.x)
    change 8*p.radius < |(k : ℝ)*p.x - (j : ℝ)|
    by_cases hj : j ≤ 0
    · have hreal : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      have lower := le_abs_self ((k : ℝ)*p.x - (j : ℝ))
      interval_cases k <;> norm_num at lower ⊢ <;> linarith
    · have hreal : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      have lower := neg_le_abs ((k : ℝ)*p.x - (j : ℝ))
      interval_cases k <;> norm_num at lower ⊢ <;> linarith
  intro _ k nonzero cap
  norm_num at cap ⊢
  obtain ⟨low, high⟩ := abs_le.mp cap
  by_cases hk : 0 < k
  · exact pos k hk high
  · simpa [trial] using pos (-k) (by omega) (by omega)

private theorem short_integer_bound (p : Preparation) (lo : 0 ≤ p.x) (hi : p.x ≤ 1/5)
    (nonneg : 0 ≤ p.radius) (small : p.radius < p.x/8) : observed p ≤ 35 := by
  obtain ⟨c, e, _, dominates⟩ :=
    (stable_agreement_comparison (⟨trial p, p.radius⟩ : Window 6) nonneg
      (short_integer_clearance p lo hi small)).1
  let z : Phase := ((1/5 : ℝ) : Phase)
  let t : Trial 6 := {trial p with contrast := z}
  let reference : QuarterTurnParityNoise.Preparation := ⟨1/5, 0, c • z, fun i => e i • z⟩
  have installed := install_le_noisy t (le_refl (0 : ℝ)) c e
  change integerScore (trial p) c e ≤ QuarterTurnParityNoise.observed reference at installed
  change observed p ≤ integerScore (trial p) c e at dominates
  by_contra! many
  have hits : 36 ≤ QuarterTurnParityNoise.observed reference := by omega
  have threshold := (QuarterTurnParityNoise.parity_noise_threshold reference
    (by norm_num [reference]) (by norm_num [reference]) (by norm_num [reference])).1 hits
  norm_num [reference] at threshold

private theorem middle_pointwise_bound (p : Preparation) (lo : 3/22 ≤ p.x) (hi : p.x ≤ 1/5)
    (small : p.radius < max ((1-4*p.x)/10) (p.x/8)) : observed p ≤ 35 := by
  rcases lt_max_iff.mp small with chord | integer
  · exact antichain_bound p (middle_gap p.x p.radius lo chord)
  · by_cases nonneg : 0 ≤ p.radius
    · exact short_integer_bound p (by linarith) hi nonneg integer
    · exact antichain_bound p (middle_gap p.x p.radius lo (by linarith))

private theorem middle_uniform_bound (p : Preparation) (lo : 3/22 ≤ p.x) (hi : p.x ≤ 1/5)
    (small : p.radius < 1/42) : observed p ≤ 35 := by
  apply middle_pointwise_bound p lo hi
  by_cases left : p.x ≤ 4/21
  · exact lt_max_of_lt_left (by linarith)
  · exact lt_max_of_lt_right (by linarith)


/-- On the first arc the third-step fit reaches the necessary radius. At any phase,
strict separation of the two even chords excludes a thirty-sixth hit. -/
def thresholdLaw (read : Preparation → ℕ) (p : Preparation) : Prop :=
  (0 ≤ p.x → p.x ≤ 3/22 → (36 ≤ read p → p.x/3 ≤ p.radius) ∧
    (p.x/3 ≤ p.radius → 36 ≤ read (thirdFit p.x p.radius))) ∧
  (3/22 ≤ p.x → p.radius < (1-4*p.x)/10 → read p ≤ 35) ∧
  (6*p.radius < ‖(2 : ℤ) • (p.x : Phase)‖ →
    10*p.radius < ‖(4 : ℤ) • (p.x : Phase)‖ → read p ≤ 35) ∧
  (3/22 ≤ p.x → p.x ≤ 1/5 →
    (p.radius < max ((1-4*p.x)/10) (p.x/8) → read p ≤ 35) ∧
    (p.radius < 1/42 → read p ≤ 35)) ∧
  (0 ≤ p.radius → 35 ≤ read (middleFit p.x p.radius))

/-- Through 3/22 the least admissible radius is x/3. Beyond 3/22 the upper bound
of 35 holds below (1−4x)/10, and the two circle-chord inequalities apply at any phase.
On [3/22,1/5] the integer comparison gives the second bound x/8 and a uniform radius
of 1/42. The common-step fit realizes at least 35 hits at every nonnegative radius. -/
theorem half_turn_noise_threshold (p : Preparation) : thresholdLaw observed p := by
  refine ⟨?_, ?_, ?_, ?_, middleFit_lower p.x p.radius⟩
  · intro lo short
    refine ⟨?_, reaches p.x p.radius lo short⟩
    intro yes
    by_contra! below
    have cap := antichain_bound p (no_even_chord p.x p.radius lo short below)
    omega
  · intro start narrow
    exact antichain_bound p (middle_gap p.x p.radius start narrow)
  · intro two four
    apply antichain_bound
    intro h choices
    rcases choices with rfl | rfl
    · norm_num at two ⊢
      exact two
    · norm_num at four ⊢
      exact four
  · intro lo hi
    exact ⟨middle_pointwise_bound p lo hi, middle_uniform_bound p lo hi⟩

end D5.S3.Observer.Conditioning.HalfTurnParityAntichains
