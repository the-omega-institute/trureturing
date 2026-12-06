/- GID: D5/S3/Entropy/Thermodynamics/OscillatorWitnessCone
   generality: G
   mirror-B: D5/B/S3/Entropy/Thermodynamics/OscillatorWitnessCone
   mirror-E: none(waiver:countably-infinite-energy-spectrum)
   anchors: []
   utility: none
   digest: All integrable work-score inequalities of a single thermal oscillator are detected by two jumps. -/
import Mathlib

noncomputable section
namespace D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone

/-- Number transitions with unit incoming and outgoing mass at each number level. -/
structure Kernel where
  entry : ℕ → ℕ → ℝ
  nonneg : ∀ n m, 0 ≤ entry n m
  rows : ∀ n, HasSum (entry n) 1
  cols : ∀ m, HasSum (fun n => entry n m) 1

def perm (σ : Equiv.Perm ℕ) : Kernel where
  entry n m := if σ n = m then 1 else 0
  nonneg _ _ := by split_ifs <;> norm_num
  rows n := by simpa [eq_comm] using (hasSum_ite_eq (σ n) (1:ℝ))
  cols m := by
    simp_rw [← σ.eq_symm_apply]
    simpa only [eq_comm] using (hasSum_ite_eq (σ.symm m) (1:ℝ))

def weight (q : ℝ) (K : Kernel) (x : ℕ × ℕ) := (1-q) * q^x.1 * K.entry x.1 x.2

private def jump (x : ℕ × ℕ) : ℤ := (x.2 : ℤ) - x.1

/-- Mean score from a number measurement before and after the drive. -/
def score (q : ℝ) (K : Kernel) (f : ℤ → ℝ) (x : ℕ × ℕ) := weight q K x * f (jump x)

private theorem thermal_mass {q : ℝ} (hq : 0<q) (ho : q<1) :
    HasSum (fun n : ℕ => (1-q)*q^n) 1 := by
  convert (hasSum_geometric_of_lt_one hq.le ho).mul_left (1-q) using 1
  field_simp

private theorem mass {q : ℝ} (hq : 0<q) (ho : q<1) (K : Kernel) : HasSum (weight q K) 1 := by
  have hr n : HasSum (fun m => weight q K (n,m)) ((1-q)*q^n) := by
    simpa [weight] using (K.rows n).mul_left ((1-q)*q^n)
  have ht : (fun n => ∑' m, weight q K (n,m)) = fun n => (1-q)*q^n := funext (fun n => (hr n).tsum_eq)
  have hs : Summable (weight q K) := (summable_prod_of_nonneg
    (fun x => mul_nonneg (mul_nonneg (sub_nonneg.mpr ho.le) (pow_nonneg hq.le _)) (K.nonneg _ _))).mpr
      ⟨fun n => (hr n).summable, by change Summable (fun n => ∑' m, weight q K (n,m)); rw [ht]; exact (thermal_mass hq ho).summable⟩
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod, ht, (thermal_mass hq ho).tsum_eq]

private theorem balance {q : ℝ} (hq : 0<q) (ho : q<1) (K : Kernel) :
    HasSum (score q K (fun k => q^k)) 1 := by
  let rev : Kernel := ⟨fun n m => K.entry m n, fun n m => K.nonneg m n, K.cols, K.rows⟩
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (mass hq ho rev)
  convert h using 1
  funext ⟨n,m⟩
  simp [score,weight,jump,rev,zpow_sub₀ hq.ne',div_eq_mul_inv]
  field_simp

private theorem affine_mean {q : ℝ} (hq : 0<q) (ho : q<1) (K : Kernel)
    (a b : ℝ) : HasSum (score q K (fun k => a+b*(1-q^k))) a := by
  have h := ((mass hq ho K).mul_left a).add (((mass hq ho K).sub (balance hq ho K)).mul_left b)
  convert h using 1
  · funext x
    simp [score]
    ring
  · ring

private theorem slope {q : ℝ} (hq : 0<q) (ho : q<1) (f : ℤ → ℝ)
    (hz : 0 ≤ f 0) (hp : ∀ d e : ℕ, 0<d → 0<e →
      -f (-(e:ℤ))/(q^(-(e:ℤ))-1) ≤ f d/(1-q^d)) :
    ∃ b : ℝ, ∀ k : ℤ, b*(1-q^k) ≤ f k := by
  let low := fun e : ℕ => -f (-(e+1:ℕ):ℤ)/(q^(-(e+1:ℕ):ℤ)-1)
  let high := fun d : ℕ => f (d+1:ℕ)/(1-q^(d+1))
  have both (e d : ℕ) : low e ≤ high d := hp (d+1) (e+1) (by omega) (by omega)
  let b := sSup (Set.range low)
  have below (e : ℕ) : low e ≤ b := le_csSup ⟨high 0, by rintro _ ⟨i,rfl⟩; exact both i 0⟩ ⟨e,rfl⟩
  have above (d : ℕ) : b ≤ high d := csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact both i d)
  refine ⟨b, fun k => ?_⟩
  cases k with
  | ofNat n =>
    cases n with
    | zero => simpa using hz
    | succ d =>
      have pos : 0 < 1-q^(d+1) := sub_pos.mpr (pow_lt_one₀ hq.le ho (by omega))
      change b*(1-q^((d+1:ℕ):ℤ)) ≤ f (d+1:ℕ)
      simp only [zpow_natCast]
      exact (le_div_iff₀ pos).mp (above d)
  | negSucc e =>
    have ltq : q^(e+1) < 1 := pow_lt_one₀ hq.le ho (by omega)
    have gt : 0 < q^(-(e+1:ℕ):ℤ)-1 := by
      rw [zpow_neg, zpow_natCast]; exact sub_pos.mpr ((one_lt_inv₀ (pow_pos hq _)).mpr ltq)
    have h := (div_le_iff₀ gt).mp (below e)
    change b * (1 - q^(-(e+1:ℕ):ℤ)) ≤ f (-(e+1:ℕ):ℤ)
    linarith

/-- Rotate every consecutive block of d+e levels by d. -/
def rotation (d e : ℕ) [NeZero (e+d)] : Equiv.Perm ℕ :=
  (Nat.divModEquiv (e+d)).trans ((Equiv.prodCongr (Equiv.refl ℕ)
    (finAddFlip.trans (finCongr (Nat.add_comm d e)))).trans (Nat.divModEquiv (e+d)).symm)

private theorem rotation_step (d e : ℕ) [NeZero (e+d)] (n : ℕ) :
    jump (n,rotation d e n) = (d:ℤ) ∨ jump (n,rotation d e n) = -(e:ℤ) := by
  let j : Fin (e+d) := ⟨n%(e+d),Nat.mod_lt _ (NeZero.pos _)⟩
  have hn := Nat.div_add_mod' n (e+d)
  by_cases h : j.val < e
  · left
    have he : j = Fin.castAdd d ⟨j.val,h⟩ := rfl
    change ((↑((n/(e+d))*(e+d) + (finAddFlip j).val) : ℤ) - n) = _
    rw [he, finAddFlip_apply_castAdd]
    simp only [Fin.val_natAdd, j] at *
    omega
  · right
    have hx := j.isLt
    let l : Fin d := ⟨j.val-e, by omega⟩
    have he : j = Fin.natAdd e l := Fin.ext (by dsimp [l]; omega)
    change ((↑((n/(e+d))*(e+d) + (finAddFlip j).val) : ℤ) - n) = _
    have hv : (finAddFlip j).val = j.val-e := calc
      (finAddFlip j).val = (finAddFlip (Fin.natAdd e l)).val := congrArg (fun k => (finAddFlip k).val) he
      _ = j.val-e := by rw [finAddFlip_apply_natAdd]; rfl
    rw [hv]
    change ¬n%(e+d)<e at h
    change (↑((n/(e+d))*(e+d)+(n%(e+d)-e)) : ℤ)-n = -(e:ℤ)
    omega

/-- All absolutely summable scores on the selected class of drives have nonnegative mean. -/
def Valid (q : ℝ) (drives : Set Kernel) (f : ℤ → ℝ) : Prop :=
  ∀ K ∈ drives, Summable (score q K f) → 0 ≤ ∑' x, score q K f x

private theorem perm_interpolant {q : ℝ} (hq : 0<q) (ho : q<1) (σ : Equiv.Perm ℕ)
    (f : ℤ → ℝ) (a b : ℝ)
    (h : ∀ n, f (jump (n,σ n)) = a+b*(1-q^(jump (n,σ n)))) :
    HasSum (score q (perm σ) f) a := by
  convert affine_mean hq ho (perm σ) a b using 1
  funext ⟨n,m⟩
  by_cases he : σ n = m
  · subst m
    simp [score,h]
  · simp [score,weight,perm,he]

/-- A sharp dual characterization for any control class containing identity and the block rotations. -/
theorem witness_iff (q : ℝ) (hq : 0<q) (ho : q<1) (drives : Set Kernel)
    (hid : perm (Equiv.refl ℕ) ∈ drives)
    (hrot : ∀ d e : ℕ, (hd : 0<d) → (he : 0<e) →
      @perm (@rotation d e ⟨by omega⟩) ∈ drives) (f : ℤ → ℝ) :
    Valid q drives f ↔ 0 ≤ f 0 ∧ ∀ d e : ℕ, 0<d → 0<e →
      -f (-(e:ℤ))/(q^(-(e:ℤ))-1) ≤ f d/(1-q^d) := by
  constructor
  · intro valid
    have hi := perm_interpolant hq ho (Equiv.refl ℕ) f (f 0) 0 (by simp [jump])
    constructor
    · simpa only [hi.tsum_eq] using valid _ hid hi.summable
    · intro d e hd he
      have : NeZero (e+d) := ⟨by omega⟩
      let A := 1-q^d
      let B := q^(-(e:ℤ))-1
      have hA : 0<A := sub_pos.mpr (pow_lt_one₀ hq.le ho (by omega))
      have hB : 0<B := by
        dsimp [B]
        rw [zpow_neg,zpow_natCast]
        exact sub_pos.mpr ((one_lt_inv₀ (pow_pos hq _)).mpr (pow_lt_one₀ hq.le ho (by omega)))
      have den : 0<A+B := add_pos hA hB
      let a := (B*f d+A*f (-(e:ℤ)))/(A+B)
      let b := (f d-f (-(e:ℤ)))/(A+B)
      have hu : f d=a+b*A := by dsimp [a,b]; field_simp; ring
      have hl : f (-(e:ℤ))=a+b*(-B) := by dsimp [a,b]; field_simp; ring
      have hmean := perm_interpolant hq ho (rotation d e) f a b (by
        intro n
        rcases rotation_step d e n with h | h <;> rw [h]
        · simpa [A] using hu
        · simpa [B] using hl)
      have ha := valid _ (hrot d e hd he) hmean.summable
      rw [hmean.tsum_eq] at ha
      have hx : 0 ≤ B*f d+A*f (-(e:ℤ)) := by
        have := (le_div_iff₀ den).mp ha
        linarith
      change -f (-(e:ℤ))/B ≤ f d/A
      apply (div_le_div_iff₀ hB hA).mpr
      linarith
  · rintro ⟨hz,hp⟩ K _ habs
    obtain ⟨b,hb⟩ := slope hq ho f hz hp
    have hzero := affine_mean hq ho K 0 b
    rw [← hzero.tsum_eq]
    apply hzero.summable.tsum_le_tsum _ habs
    intro x
    apply mul_le_mul_of_nonneg_left
    · simpa using hb (jump x)
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ho.le) (pow_nonneg hq.le _)) (K.nonneg _ _)

end D5.S3.Entropy.Thermodynamics.OscillatorWitnessCone
