/- GID: D5/S3/Geometry/FrankTiles/PerronComponents
   generality: G
   mirror-B: D5/B/S3/Geometry/FrankTiles/PerronComponents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spectral radius and positive Perron weights of strongly connected principal blocks. -/

import D5.S3.Geometry.FrankTiles.SignedContactMatrix

/-! Spectral radius and positive Perron weights of strongly connected principal blocks. -/

section

set_option autoImplicit false
open scoped Matrix.Norms.Operator ENNReal NNReal Topology
open Filter Relation Set
open D5.S1.Digit.Infinite.ResetCodebook.Spectral

namespace FrankContact

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def contactReach (A : Matrix ι ι ℝ) (i j : ι) : Prop :=
  ReflTransGen (fun a b => 0 < A a b) i j

/-- The strongly connected component of a vertex in the positive-entry graph. -/
def contactComponent (A : Matrix ι ι ℝ) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j => contactReach A i j ∧ contactReach A j i

omit [DecidableEq ι] in
@[simp] theorem mem_contactComponent (A : Matrix ι ι ℝ) (i j : ι) :
    j ∈ contactComponent A i ↔ contactReach A i j ∧ contactReach A j i := by
  classical
  simp [contactComponent]

def componentMatrix (A : Matrix ι ι ℝ) (S : Finset ι) : Matrix (↥S) (↥S) ℝ :=
  A.submatrix Subtype.val Subtype.val

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_component {M : Type*} [AddCommMonoid M] (S : Finset ι) (f : ι → M) :
    (∑ i : ↥S, f i.val) = ∑ i ∈ S, f i :=
  (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

private theorem component_pow_le (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (S : Finset ι) (n : ℕ) (i j : ↥S) :
    (componentMatrix A S ^ n) i j ≤ (A ^ n) i.val j.val := by
  classical
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i.val = j.val
    · have : i = j := Subtype.ext hij
      simp [this]
    · have : i ≠ j := fun h => hij (congrArg Subtype.val h)
      simp [hij, this]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc
      _ ≤ ∑ a : ↥S, (A ^ n) i.val a.val * A a.val j.val :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (ih i a) (hA _ _)
      _ ≤ _ := by
        rw [sum_component S (fun a => (A ^ n) i.val a * A a j.val)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
          mul_nonneg (positive_pow A hA n _ _) (hA _ _)

private theorem componentRadius_le (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (S : Finset ι) [Nonempty (↥S)] :
    realRadius (componentMatrix A S) ≤ realRadius A := by
  classical
  let : Nonempty ι := Nonempty.map Subtype.val (inferInstance : Nonempty (↥S))
  apply le_of_tendsto_of_tendsto (gelfand (componentMatrix A S)) (gelfand A)
  apply Eventually.of_forall
  intro n
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
  rw [← map_pow, ← map_pow, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  let row (a : ι) := ∑ b, ‖(Complex.ofRealHom.mapMatrix (A ^ n)) a b‖₊
  refine le_trans ?_ (Finset.le_sup (f := row) (Finset.mem_univ i.val))
  calc
    _ ≤ ∑ j : ↥S, ‖(Complex.ofRealHom.mapMatrix (A ^ n)) i.val j.val‖₊ := by
      apply Finset.sum_le_sum
      intro j _
      apply NNReal.coe_le_coe.mp
      change ‖(((componentMatrix A S ^ n) i j : ℝ) : ℂ)‖ ≤ ‖(((A ^ n) i.val j.val : ℝ) : ℂ)‖
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (positive_pow (componentMatrix A S) (fun a b => hA a.val b.val) n i j),
        abs_of_nonneg (positive_pow _ hA _ _ _)]
      exact component_pow_le A hA S n i j
    _ ≤ _ := by
      rw [sum_component S (fun j => ‖(Complex.ofRealHom.mapMatrix (A ^ n)) i.val j‖₊)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => bot_le

/-- A strongly connected principal block carries some eigenvalue of maximum modulus.
Choose a sink among the components reached within the support of a top eigenvector. -/
private theorem exists_componentRadius_eq [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ∃ i : ι, realRadius (componentMatrix A (contactComponent A i)) = realRadius A := by
  classical
  let B := Complex.ofRealHom.mapMatrix A
  obtain ⟨z, hz, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius B
  have he : Module.End.HasEigenvalue B.toLin' z :=
    Module.End.HasEigenvalue.of_mem_spectrum (by simpa using hz)
  obtain ⟨u, hu, hne⟩ := he.exists_hasEigenvector
  have hm : B.mulVec u = z • u := Module.End.mem_eigenspace_iff.mp hu
  let support := Finset.univ.filter fun i => u i ≠ 0
  have hs : support.Nonempty := by
    by_contra! hn
    apply hne
    funext i
    change u i = 0
    by_contra hi
    have : i ∈ support := by simp [support, hi]
    simp [hn] at this
  let targets (i : ι) := support.filter (contactReach A i)
  obtain ⟨i, hi, hmin⟩ := support.exists_min_image (fun i => (targets i).card) hs
  let S := contactComponent A i
  have hii : i ∈ S := (mem_contactComponent ..).mpr ⟨.refl, .refl⟩
  let : Nonempty (↥S) := ⟨⟨i, hii⟩⟩
  have htarget {a b : ι} (ha : a ∈ S) (hab : 0 < A a b) (hb : u b ≠ 0) : b ∈ S := by
    have hib : contactReach A i b := ((mem_contactComponent ..).mp ha).1.tail hab
    have hbs : b ∈ support := by simp [support, hb]
    have hsub : targets b ⊆ targets i := by
      intro c hc
      obtain ⟨hc, hbc⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hc, hib.trans hbc⟩
    have heq : targets b = targets i := Finset.eq_of_subset_of_card_le hsub (hmin b hbs)
    have hit : i ∈ targets i := Finset.mem_filter.mpr ⟨hi, .refl⟩
    exact (mem_contactComponent ..).mpr ⟨hib, (Finset.mem_filter.mp (heq ▸ hit)).2⟩
  let BS := Complex.ofRealHom.mapMatrix (componentMatrix A S)
  let uS : ↥S → ℂ := u ∘ Subtype.val
  have huS : BS.mulVec uS = z • uS := by
    funext a
    calc
      _ = ∑ j ∈ S, B a.val j * u j := sum_component S (fun j => B a.val j * u j)
      _ = ∑ j, B a.val j * u j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        by_contra hn
        obtain ⟨hB, hu⟩ := mul_ne_zero_iff.mp hn
        have hpos : 0 < A a.val b := lt_of_le_of_ne (hA _ _) (fun h => hB (by simp [B, ← h]))
        exact hb (htarget a.property hpos hu)
      _ = _ := congrFun hm a.val
  have huS0 : uS ≠ 0 := by
    intro heq
    have hz0 : u i = 0 := congrFun heq ⟨i, hii⟩
    exact (show u i ≠ 0 by simpa [support] using hi) hz0
  have heS : Module.End.HasEigenvalue BS.toLin' z :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr huS, huS0⟩
  have hzS : z ∈ spectrum ℂ BS := by simpa using heS.mem_spectrum
  refine ⟨i, le_antisymm (componentRadius_le A hA S) ?_⟩
  unfold realRadius
  rw [← hr]
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm BS))
    (show (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ BS from by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun w _ => (‖w‖₊ : ℝ≥0∞)) z hzS)

theorem signedComponentRadius_le_contactRadius (k : ℕ) (hk : 0 < k) (s : SignedCore k) :
    realRadius (componentMatrix (signedContactMatrix k)
      (contactComponent (signedContactMatrix k) s))
      ≤ contactRadius k := by
  let : Nonempty (↥(contactComponent (signedContactMatrix k) s)) :=
    ⟨⟨s, (mem_contactComponent ..).mpr ⟨.refl, .refl⟩⟩⟩
  rw [← signedContactRadius_eq_contactRadius k hk]
  exact componentRadius_le _ (fun i j => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) _

theorem exists_signedComponentRadius_eq_contactRadius (k : ℕ) (hk : 0 < k) :
    ∃ s : SignedCore k,
      realRadius (componentMatrix (signedContactMatrix k)
        (contactComponent (signedContactMatrix k) s))
        = contactRadius k := by
  have hcore : 0 < (contactCoreStates k).card := by
    rw [contactCoreStates_card k]
    exact Nat.mul_pos (by decide) (size_pos hk)
  let : Nonempty (SignedCore k) := by
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcore
    exact ⟨⟨s, hs⟩⟩
  rw [← signedContactRadius_eq_contactRadius k hk]
  exact exists_componentRadius_eq _
    (fun i j => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)

end

end FrankContact

end

section

set_option autoImplicit false
open scoped Matrix.Norms.Operator ENNReal NNReal Topology
open Filter Relation
open D5.S1.Digit.Infinite.ResetCodebook.Spectral

namespace FrankContact

noncomputable section

private theorem perron_radius_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (n : ℕ) (hn : 0 < n) :
    realRadius (A ^ n) = realRadius A ^ n := by
  have hmap := map_pow Complex.ofRealHom.mapMatrix A n
  have hsub : Tendsto (fun m : ℕ => n * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hn) tendsto_id
  have hlimit := ((gelfand A).comp hsub).pow n
  apply tendsto_nhds_unique (gelfand (A ^ n))
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  dsimp only [Function.comp_def]
  rw [hmap, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
private theorem mulVec_mono (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {v w : ι → ℝ} (h : v ≤ w) : A.mulVec v ≤ A.mulVec w :=
  fun _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA _ _)

private theorem weighted_rate_le_radius (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (v : ι → ℝ) (hpos : ∃ i, 0 < v i)
    (q : ℝ) (hq : 0 ≤ q) (h : q • v ≤ A.mulVec v) : q ≤ realRadius A := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  obtain ⟨j, hj⟩ := hpos
  have hi0 : 0 < v i := hj.trans_le (hi j (Finset.mem_univ _))
  have hp (n : ℕ) : q ^ n • v ≤ (A ^ n).mulVec v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show A ^ (n + 1) = A * A ^ n from pow_succ' A n, ← Matrix.mulVec_mulVec]
      refine le_trans ?_ (mulVec_mono A hA ih)
      rw [Matrix.mulVec_smul, pow_succ, mul_smul]
      exact fun a => mul_le_mul_of_nonneg_left (h a) (pow_nonneg hq n)
  have hn (n : ℕ) : q ^ n ≤ ‖Complex.ofRealHom.mapMatrix A ^ n‖ := by
    rw [← map_pow, Matrix.linfty_opNorm_def]
    let f (a : ι) := ∑ b, ‖Complex.ofRealHom.mapMatrix (A ^ n) a b‖₊
    have hs := NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ i))
    refine le_trans ?_ hs
    apply le_of_mul_le_mul_right _ hi0
    calc
      _ ≤ (A ^ n).mulVec v i := hp n i
      _ ≤ ∑ b, (A ^ n) i b * v i :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (hi b (Finset.mem_univ _)) (positive_pow A hA n i b)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        simp only [f, NNReal.coe_sum, coe_nnnorm]
        apply Finset.sum_congr rfl
        intro b _
        change _ = ‖(((A ^ n) i b : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (positive_pow A hA n i b)]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (gelfand A)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
  have hroot := Real.rpow_le_rpow (pow_nonneg hq n) (hn n) (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast hq hn0.ne'] at hroot
  simpa only [one_div] using hroot

/-- At radius one, a nonzero nonnegative subeigenvector on a strongly connected
positive-entry graph must be a strictly positive fixed vector. -/
private theorem exists_positive_fixed_of_radius_one
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, contactReach A i j) (hρ : realRadius A = 1) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A.mulVec v = v := by
  classical
  obtain ⟨v, hv, ⟨j, hj⟩, h⟩ := exists_radius_weight A hA
  have hsub : v ≤ A.mulVec v := by
    intro i
    change v i ≤ ∑ j, A i j * v j
    simpa only [hρ, one_mul] using h i
  let u (n : ℕ) := (A ^ n).mulVec v
  have hu0 : u 0 = v := by simp [u]
  have hsu (n : ℕ) : u (n + 1) = A.mulVec (u n) := by
    simp [u, pow_succ', Matrix.mulVec_mulVec]
  have hmono : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    rw [show u (n + 1) = (A ^ n).mulVec (A.mulVec v) by
      simp [u, pow_succ, Matrix.mulVec_mulVec]]
    exact mulVec_mono _ (positive_pow A hA n) hsub
  have hvu (n : ℕ) : v ≤ u n := hu0 ▸ hmono (Nat.zero_le n)
  have hfix : A.mulVec v = v := by
    by_contra hn
    obtain ⟨t, ht⟩ : ∃ t, v t < u 1 t := by
      by_contra! h'
      apply hn
      apply le_antisymm _ hsub
      intro b
      simpa only [hsu, hu0] using h' b
    have hall (a : ι) : ∃ n : ℕ, v a < u n a := by
      have ha := hconn a t
      induction ha using ReflTransGen.head_induction_on with
      | refl => exact ⟨1, ht⟩
      | @head b c hbc path ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n + 1, (hsub b).trans_lt ?_⟩
        rw [hsu]
        apply Finset.sum_lt_sum
        · exact fun x _ => mul_le_mul_of_nonneg_left (hvu n x) (hA _ _)
        · exact ⟨c, Finset.mem_univ _, mul_lt_mul_of_pos_left hn hbc⟩
    choose n hn using hall
    let N := Finset.univ.sup n
    have hstrict (a : ι) : v a < u N a :=
      (hn a).trans_le (hmono (Finset.le_sup (f := n) (Finset.mem_univ a)) a)
    have hN : N ≠ 0 := by
      intro he
      have := hstrict j
      simp [he, hu0] at this
    let f (a : ι) := (u N a + 1) / (v a + 1)
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    let q := f a
    have hq : 1 < q := (lt_div_iff₀ (by linarith [hv a])).mpr (by linarith [hstrict a])
    have hqv : q • v ≤ (A ^ N).mulVec v := by
      intro b
      have hh : q * (v b + 1) ≤ u N b + 1 :=
        (le_div_iff₀ (by linarith [hv b])).mp (ha b (Finset.mem_univ _))
      change q * v b ≤ u N b
      linarith
    have hl := weighted_rate_le_radius (A ^ N) (positive_pow A hA N) v ⟨j, hj⟩ q
      (by linarith) hqv
    have hub : realRadius (A ^ N) ≤ 1 := by
      rw [perron_radius_pow A N (Nat.pos_of_ne_zero hN), hρ, one_pow]
    exact hq.not_ge (hl.trans hub)
  refine ⟨v, fun a => ?_, hfix⟩
  have ha := hconn a j
  induction ha using ReflTransGen.head_induction_on with
  | refl => exact hj
  | @head b c hbc path ih =>
    rw [← hfix]
    exact (mul_pos hbc ih).trans_le
      (Finset.single_le_sum (fun x _ => mul_nonneg (hA b x) (hv x)) (Finset.mem_univ c))

theorem exists_positive_perron_of_reach
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hconn : ∀ i j, contactReach A i j) (hr : 0 < realRadius A) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A.mulVec v = realRadius A • v := by
  let B := (realRadius A)⁻¹ • A
  have hB (i j : ι) : 0 ≤ B i j := mul_nonneg (inv_nonneg.mpr hr.le) (hA i j)
  have hconn' (i j : ι) : contactReach B i j := by
    have h := hconn i j
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail (mul_pos (inv_pos.mpr hr) he)
  have hρ : realRadius B = 1 := by
    have h := radius_smul A (realRadius A)⁻¹ (inv_nonneg.mpr hr.le)
    change realRadius B = (realRadius A)⁻¹ * realRadius A at h
    rw [h, inv_mul_cancel₀ hr.ne']
  obtain ⟨v, hv, h⟩ := exists_positive_fixed_of_radius_one B hB hconn' hρ
  change ((realRadius A)⁻¹ • A).mulVec v = v at h
  rw [Matrix.smul_mulVec] at h
  refine ⟨v, hv, ?_⟩
  simpa only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using
    congrArg (fun w : ι → ℝ => realRadius A • w) h

omit [DecidableEq ι] [Nonempty ι] in
theorem component_reach (A : Matrix ι ι ℝ) (i : ι)
    (a b : ↥(contactComponent A i)) :
    contactReach (componentMatrix A (contactComponent A i)) a b := by
  have ha := (mem_contactComponent A i a.val).mp a.property
  have hb := (mem_contactComponent A i b.val).mp b.property
  have hpath := ha.2.trans hb.1
  have liftPath {j : ι} (p : contactReach A j b.val) :
      ∀ hj : j ∈ contactComponent A i,
        contactReach (componentMatrix A (contactComponent A i)) ⟨j, hj⟩ b := by
    induction p using ReflTransGen.head_induction_on with
    | refl => intro h; exact .refl
    | @head c d hcd hdb ih =>
      intro hc
      have hid := ((mem_contactComponent A i c).mp hc).1.tail hcd
      have hd : d ∈ contactComponent A i := (mem_contactComponent A i d).mpr ⟨hid, hdb.trans hb.2⟩
      have he : 0 < componentMatrix A (contactComponent A i) ⟨c, hc⟩ ⟨d, hd⟩ := hcd
      exact (ih hd).head he
  exact liftPath hpath a.property

end

end FrankContact

end
