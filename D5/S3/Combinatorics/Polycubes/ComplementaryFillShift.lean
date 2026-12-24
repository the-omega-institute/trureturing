/- GID: D5/S3/Combinatorics/Polycubes/ComplementaryFillShift
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ComplementaryFillShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Odd lattice probes determine the least cooperative fill-time shift and first width. -/
import D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate

private theorem odd_grid_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty)
    (hOpp : ∃ σ ∈ A, -σ ∈ A) :
    (∃ r, Odd r ∧ gridLevel A hA r = 0) ↔
      ∃ y : ι → ℤ, (∀ i, Odd (y i)) ∧ ∀ σ ∈ A, 0 ≤ ∑ i, σ i * y i := by
  classical
  have max_attained (r : ℕ) : ∃ t : ι → Fin (r+1), probeMin A hA t = gridLevel A hA r := by
    have hm := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
    exact ⟨t, ht⟩
  constructor
  · rintro ⟨r, ⟨s, hs⟩, hr⟩
    obtain ⟨t, ht⟩ := max_attained r
    refine ⟨fun i => 2 * (t i).val - (r : ℤ), ?_, ?_⟩
    · intro i
      refine ⟨((t i).val : ℤ) - s - 1, ?_⟩
      change 2 * ((t i).val : ℤ) - (r : ℤ) = _
      omega
    · intro σ hσ
      change 0 ≤ probeDot t σ
      have hh := probeMin_le_dot A hA t hσ
      rwa [ht, hr] at hh
  · rintro ⟨y, hy, hscore⟩
    let k := ∑ i, (y i).natAbs
    let r := 2*k+1
    have hrNat : Odd r := ⟨k, rfl⟩
    have hrInt : Odd (r : ℤ) := by
      use (k : ℤ)
      simp [r]
    have hbox (i : ι) : |y i| ≤ (r : ℤ) := by
      have hi : (y i).natAbs ≤ k := Finset.single_le_sum (fun j _ => Nat.zero_le ((y j).natAbs))
        (Finset.mem_univ i)
      have hr : k ≤ r := by dsimp [r]; omega
      rw [← Int.natCast_natAbs]
      exact_mod_cast hi.trans hr
    obtain ⟨t, ht⟩ := exists_parity_probe r y hbox (fun i => (hy i).add_odd hrInt)
    have htl : 0 ≤ probeMin A hA t := by
      obtain ⟨τ, hτ, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t)))
      change probeDot t τ = probeMin A hA t at he
      rw [← he]
      simpa only [probeDot, ← ht] using hscore τ hτ
    have hLower : 0 ≤ gridLevel A hA r := htl.trans <|
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    obtain ⟨u, hu⟩ := max_attained r
    obtain ⟨σ, hσ, hnσ⟩ := hOpp
    have hp := probeMin_le_dot A hA u hσ
    have hn := probeMin_le_dot A hA u hnσ
    have hNeg : probeDot u (-σ) = -probeDot u σ := by
      simp [probeDot, neg_mul, Finset.sum_neg_distrib]
    rw [hNeg] at hn
    rw [hu] at hp hn
    refine ⟨r, hrNat, le_antisymm ?_ hLower⟩
    omega

private theorem least_tick_grid_identity {d : ℕ} (left right : Fin d → ℕ) (D r n : ℕ)
    (hk : (bilateralAxes left right).card ≤ D) (hA : (signFamily left right D).Nonempty)
    (hn : AttainableBy left right (r+1) D n)
    (hmin : ∀ m, AttainableBy left right (r+1) D m → n ≤ m) :
    (2 : ℤ) * n = 2 * (r+1) * D - (bilateralAxes left right).card * (r : ℤ) +
      gridLevel (signFamily left right D) hA r := by
  classical
  let A := signFamily left right D
  let k := (bilateralAxes left right).card
  let G : ℤ := 2 * (r+1) * D - k * (r : ℤ) + gridLevel A hA r
  have hchar (m : ℕ) : AttainableBy left right (r+1) D m ↔ G ≤ 2*(m : ℤ) := by
    rw [exact_timing_inequality left right D r m hk hA]
    change 2*(r+1)*D + gridLevel A hA r ≤ 2*(m : ℤ)+k*(r : ℤ) ↔ _
    dsimp only [G]
    omega
  have hmax := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmax
  change probeMin A hA t = gridLevel A hA r at ht
  have hbound := (abs_le.mp (probeMin_bound A hA (signFamily_coeff left right D) t)).1
  rw [ht] at hbound
  have hkcard : Fintype.card (Axis left right) = k := by simp [Axis,k]
  rw [hkcard] at hbound
  have hnonneg : 0 ≤ G := by
    have hd : (k : ℤ) ≤ D := by exact_mod_cast hk
    have hmul := mul_le_mul_of_nonneg_right hd (show 0 ≤ (r : ℤ) by positivity)
    dsimp only [G]
    nlinarith only [hbound, hmul, (show 0 ≤ (D : ℤ) by positivity)]
  have hinner := Finset.min'_mem _ (hA.image (probeDot t))
  obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hinner
  obtain ⟨σ, _, rfl⟩ := mem_signFamily.mp hs
  change probeDot t (reversedSign left right σ) = probeMin A hA t at hst
  let tt : Point d (r+1) := fun i =>
    if hi : i ∈ bilateralAxes left right then t ⟨i,hi⟩ else 0
  have htt : (fun i : Axis left right => tt i.val) = t := by
    funext i
    simp [tt,i.property]
  have hscore := savings_plus_dot left right σ r tt
  rw [htt, hst, ht] at hscore
  let v : ℤ := (r+1) * D - (∑ i ∈ bilateralAxes left right, probeValue σ tt i : ℕ)
  have hG : G = 2*v := by
    dsimp only [G,v,k]
    linarith only [hscore]
  have hv : 0 ≤ v := by omega
  have hvn : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv
  have hle : n ≤ v.toNat := hmin v.toNat ((hchar _).mpr (by rw [hvn,hG]))
  have hge := (hchar n).mp hn
  have hleZ : (n : ℤ) ≤ (v.toNat : ℤ) := by exact_mod_cast hle
  have hle' : (n : ℤ) ≤ v := hleZ.trans_eq hvn
  change 2 * (n : ℤ) = G
  omega

private theorem complementary_grid_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (hOpp : ∃ σ ∈ A, -σ ∈ A) :
    (∀ r, Even r → gridLevel A hA r = 0) ∧
    ∃ R, Odd R ∧
      (∀ r, Odd r → gridLevel A hA r ≤ gridLevel A hA R ∧
        (gridLevel A hA r = gridLevel A hA R ↔ R ≤ r)) ∧
      (gridLevel A hA R = 0 ↔
        ∃ y : ι → ℤ, (∀ i, Odd (y i)) ∧ ∀ σ ∈ A, 0 ≤ ∑ i, σ i * y i) := by
  classical
  let g := gridLevel A hA
  have hUpper (r : ℕ) : g r ≤ 0 := by
    have hm := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
    obtain ⟨σ, hσ, hnσ⟩ := hOpp
    have hp := probeMin_le_dot A hA t hσ
    have hn := probeMin_le_dot A hA t hnσ
    have hNeg : probeDot t (-σ) = -probeDot t σ := by
      simp [probeDot, neg_mul, Finset.sum_neg_distrib]
    change probeMin A hA t = g r at ht
    rw [hNeg] at hn
    rw [ht] at hp hn
    omega
  have hZero (r : ℕ) (hr : Even r) : g r = 0 := by
    let y : ι → ℤ := 0
    have hrInt : Even (r : ℤ) := by exact_mod_cast hr
    obtain ⟨t, ht⟩ := exists_parity_probe r y (fun _ => by simp [y])
      (fun _ => by simpa [y] using hrInt)
    have h := Finset.le_max' (Finset.univ.image (probeMin A hA (r := r))) (probeMin A hA t)
      (Finset.mem_image.mpr ⟨t, Finset.mem_univ _,rfl⟩)
    obtain ⟨σ, hσ, hm⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t)))
    change probeDot t σ = probeMin A hA t at hm
    have hz : probeDot t σ = 0 := by simp [probeDot, ← ht, y]
    rw [hz] at hm
    exact le_antisymm (hUpper r) (hm.trans_le h)
  have hStep (r : ℕ) : g r ≤ g (r+2) := by
    let u : ι → Fin 3 := fun _ => 1
    have hu (σ : ι → ℤ) : probeDot u σ = 0 := by norm_num [probeDot, u]
    simpa using grid_shift A hA r 2 0 u (fun σ _ => (hu σ).ge)
  have hMono {r s : ℕ} (hr : Odd r) (hs : Odd s) (hrs : r ≤ s) : g r ≤ g s := by
    have hd : Even (s-r) := by
      obtain ⟨x,hx⟩ := hr
      obtain ⟨y,hy⟩ := hs
      exact ⟨y-x,by omega⟩
    obtain ⟨a,ha⟩ := hd
    have he : s = r + 2*a := by omega
    rw [he]
    clear ha he
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show r + 2*(a+1) = (r+2*a)+2 by omega]
      exact ih.trans (hStep _)
  have hsome : ∃ m : ℕ, ∃ r : ℕ, Odd r ∧ g r = -(m : ℤ) :=
    ⟨(g 1).natAbs, 1, by decide, by rw [Int.natCast_natAbs, abs_of_nonpos (hUpper 1), neg_neg]⟩
  let m := Nat.find hsome
  have hhit : ∃ r : ℕ, Odd r ∧ g r = -(m : ℤ) := Nat.find_spec hsome
  let R := Nat.find hhit
  obtain ⟨hR,hRg⟩ := Nat.find_spec hhit
  have hbest (r : ℕ) (hr : Odd r) : g r ≤ -(m : ℤ) := by
    have he : g r = -((g r).natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonpos (hUpper r), neg_neg]
    have hm : m ≤ (g r).natAbs := Nat.find_min' hsome ⟨r,hr,he⟩
    rw [he]
    exact neg_le_neg (by exact_mod_cast hm)
  have hplateau (r : ℕ) (hr : Odd r) : g r = g R ↔ R ≤ r := by
    constructor
    · intro hh
      exact Nat.find_min' hhit ⟨hr, hh.trans hRg⟩
    · intro hh
      exact le_antisymm ((hbest r hr).trans_eq hRg.symm) (hMono hR hr hh)
  refine ⟨hZero, R, hR, fun r hr => ⟨(hbest r hr).trans_eq hRg.symm, hplateau r hr⟩, ?_⟩
  rw [← odd_grid_zero_iff A hA hOpp]
  constructor
  · intro hh
    exact ⟨R,hR,hh⟩
  · rintro ⟨r,hr,hh⟩
    have h := hbest r hr
    change g r = 0 at hh
    rw [hh, ← hRg] at h
    exact le_antisymm (hUpper R) h

private theorem complementary_grid_affine_classifier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset (ι → ℤ)) (hA : A.Nonempty) (hOpp : ∃ σ ∈ A, -σ ∈ A)
    (F : ℕ → ℕ) (k D : ℕ) (hk : k ≤ 2*D)
    (hF : ∀ r : ℕ, 2 * (F (r+1) : ℤ) =
      2 * (r+1) * D - (k : ℤ)*r + gridLevel A hA r) :
    (∀ r, Even r → gridLevel A hA r = 0) ∧
    ∃ R p : ℕ, Odd R ∧ (p = 1 ∨ p = 2) ∧
      (∀ r, Odd r → gridLevel A hA r ≤ gridLevel A hA R ∧
        (gridLevel A hA r = gridLevel A hA R ↔ R ≤ r)) ∧
      (p = 1 ↔ ∃ y : ι → ℤ, (∀ i, Odd (y i)) ∧ ∀ σ ∈ A, 0 ≤ ∑ i, σ i * y i) ∧
      ∀ r B a : ℕ, 0 < r → 0 < B →
        ((∀ b ≥ B, F (b+r) = F b+a) ↔
          p ∣ r ∧ R ≤ B ∧ 2*a = (2*D-k)*r) := by
  let g := gridLevel A hA
  obtain ⟨hZero,R,hR,hplateau,hCone⟩ := complementary_grid_profile A hA hOpp
  have hRpos : 0 < R := by obtain ⟨t,ht⟩ := hR; omega
  let c := 2*D-k
  have hc : (c : ℤ) = 2*(D : ℤ)-k := by
    dsimp [c]; rw [Nat.cast_sub hk]; push_cast; ring
  have hResid (b : ℕ) (hb : 0 < b) :
      2*(F b : ℤ) = (c : ℤ)*b+k+g (b-1) := by
    have hh := hF (b-1)
    rw [Nat.sub_add_cancel hb] at hh
    rw [hh, hc, Nat.cast_sub hb]
    ring
  have hTailValue (b : ℕ) (hb : R ≤ b) :
      g (b-1) = if Even (b-1) then 0 else g R := by
    by_cases he : Even (b-1)
    · rw [ite_eq_left he]; exact hZero _ he
    · rw [ite_eq_right he]
      have ho : Odd (b-1) := Nat.not_even_iff_odd.mp he
      have hb' : R ≤ b-1 := by
        obtain ⟨s,hs⟩ := hR
        obtain ⟨t,ht⟩ := ho
        omega
      exact (hplateau _ ho).2.2 hb'
  have hRec (b : ℕ) (hb : R ≤ b) : F (b+2) = F b+c := by
    have hmod : Even (b+2-1) ↔ Even (b-1) := by
      rw [Nat.even_iff,Nat.even_iff]
      omega
    have hb1 : 0 < b := by omega
    have hf := hResid b hb1
    have hf' := hResid (b+2) (by omega)
    rw [hTailValue _ hb] at hf
    rw [hTailValue _ (by omega)] at hf'
    simp only [hmod] at hf'
    push_cast at hf'
    linarith
  let H := detrend F 2 c
  let T := tailWord H R 2
  let p := leastShift T R 2
  let B₀ := onset H T R
  obtain ⟨hp, hp2, hGain, hClass⟩ := affine_shift_certificate F (by decide : 0 < 2) hRec
  change 0 < p at hp
  change p ∣ 2 at hp2
  change ∀ r, p ∣ r → 2 ∣ c*r at hGain
  change ∀ r B a, 0 < r → 0 < B →
    ((∀ b ≥ B, F (b+r) = F b+a) ↔ p ∣ r ∧ B₀ ≤ B ∧ 2*a = c*r) at hClass
  have hB : B₀ = R := by
    have hle := ((hClass 2 R c (by decide) hRpos).mp hRec).2.1
    refine le_antisymm hle ?_
    by_contra hlt
    have hBpos : 0 < B₀ := by unfold B₀ onset; omega
    have hpred : 0 < R-1 := by omega
    have hor : Odd (R-1-1) := by
      obtain ⟨s,hs⟩ := hR
      exact ⟨s-1, by omega⟩
    have hbad := (hClass 2 B₀ c (by decide) hBpos).mpr ⟨hp2, le_rfl, by ring⟩ (R-1) (by omega)
    have hscore := hResid (R-1) hpred
    have hscore' := hResid (R-1+2) (by omega)
    have hcast : ((R-1+2 : ℕ) : ℤ) = ((R-1 : ℕ) : ℤ)+2 := by push_cast; ring
    have hidx : R-1+2-1 = R := by omega
    rw [hbad, hcast, hidx] at hscore'
    push_cast at hscore'
    have hx : g (R-1-1) = g R := by linarith
    have hy := (hplateau _ hor).2.1 hx
    omega
  have hpCases : p = 1 ∨ p = 2 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hp2
    omega
  refine ⟨hZero, R, p, hR, hpCases, hplateau, ?_, ?_⟩
  · rw [← hCone]
    constructor
    · intro h
      obtain ⟨a,ha⟩ := hGain 1 (by simp [h])
      have hc1 := (hClass 1 R a (by decide) hRpos).mpr ⟨by simp [h], by rw [hB], ha.symm⟩
      have he : Even (R-1) := by
        obtain ⟨s,hs⟩ := hR
        exact ⟨s, by omega⟩
      have hf := hResid R hRpos
      have hf' := hResid (R+1) (by omega)
      have hz : g (R-1) = 0 := hZero _ he
      rw [hz] at hf
      rw [hc1 R le_rfl, Nat.add_sub_cancel] at hf'
      push_cast at hf'
      have haZ : (c : ℤ) = 2*(a : ℤ) := by exact_mod_cast (by simpa using ha)
      linarith
    · intro h
      change g R = 0 at h
      have htail (b : ℕ) (hb : R ≤ b) : g (b-1) = 0 := by simp [hTailValue b hb, h]
      have hinc (b : ℕ) (hb : R ≤ b) : 2*(F (b+1) : ℤ) = 2*(F b : ℤ)+c := by
        have hf := hResid b (by omega)
        have hf' := hResid (b+1) (by omega)
        rw [htail _ hb] at hf
        rw [htail _ (by omega)] at hf'
        push_cast at hf'
        linarith
      have hrle : F R ≤ F (R+1) := by have hh := hinc R le_rfl; omega
      let a := F (R+1)-F R
      have haZ : (a : ℤ) = F (R+1)-F R := Nat.cast_sub hrle
      have ha : 2*a = c := by
        have hh := hinc R le_rfl
        exact_mod_cast (show 2*(a : ℤ) = (c : ℤ) from by rw [haZ]; linarith)
      have hf (b : ℕ) (hb : R ≤ b) : F (b+1) = F b+a := by
        have hh := hinc b hb
        have ha' : 2*(a : ℤ) = (c : ℤ) := by exact_mod_cast ha
        omega
      have hdvd := ((hClass 1 R a (by decide) hRpos).mp hf).1
      exact Nat.dvd_one.mp hdvd
  · intro r B a hr hb
    simpa only [hB, c] using hClass r B a hr hb

/-- A complementary feasible pair puts the even-radius score at zero. The first
odd radius attaining the best odd score gives the first width of every eventual
affine shift. The least shift is one exactly when an all-odd probe lies in the
cone of the feasible sign inequalities. -/
theorem complementary_fill_shift_classifier {d : ℕ} (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D)
    (hOpp : ∃ σ : Fin d → Bool, feasible left right D σ ∧
      feasible left right D (fun i => !(σ i))) :
    let A := signFamily left right D
    ∃ hA : A.Nonempty, ∃ N : ℕ → ℕ, ∃ R p : ℕ,
      (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
        ∀ n, AttainableBy left right w D n → N w ≤ n) ∧
      (∀ r : ℕ, 2 * (N (r + 1) : ℤ) =
        2 * (r + 1) * D - ((bilateralAxes left right).card : ℤ) * r + gridLevel A hA r) ∧
      (∀ r, Even r → gridLevel A hA r = 0) ∧
      Odd R ∧ (p = 1 ∨ p = 2) ∧
      (∀ r, Odd r → gridLevel A hA r ≤ gridLevel A hA R ∧
        (gridLevel A hA r = gridLevel A hA R ↔ R ≤ r)) ∧
      (p = 1 ↔ ∃ y : Axis left right → ℤ, (∀ i, Odd (y i)) ∧ ∀ σ ∈ A, 0 ≤ ∑ i, σ i * y i) ∧
      ∀ r B a : ℕ, 0 < r → 0 < B →
        ((∀ b ≥ B, N (b+r) = N b+a) ↔
          p ∣ r ∧ R ≤ B ∧ 2*a = (2*D-(bilateralAxes left right).card)*r) := by
  classical
  let A := signFamily left right D
  obtain ⟨σ,hσ,hnσ⟩ := hOpp
  let u := reversedSign left right σ
  have hu : u ∈ A := mem_signFamily.mpr ⟨σ,hσ,rfl⟩
  have hv : reversedSign left right (fun i => !(σ i)) ∈ A :=
    mem_signFamily.mpr ⟨fun i => !(σ i),hnσ,rfl⟩
  have hneg : reversedSign left right (fun i => !(σ i)) = -u := by
    ext i
    cases hs : σ i.val <;> simp [reversedSign, u, hs]
  rw [hneg] at hv
  have hA : A.Nonempty := ⟨u,hu⟩
  have hne : (feasibleVectors left right D).Nonempty := ⟨signVector left right σ,σ,hσ,rfl⟩
  obtain ⟨_,_,_,_,N,hN,_⟩ := optimal_fill_rate left right D hk hne
  let k := (bilateralAxes left right).card
  have hN' (w : ℕ) (hw : 0 < w) :
      AttainableBy left right w D (N w) ∧ ∀ n, AttainableBy left right w D n → N w ≤ n :=
    ⟨(hN w hw).1,(hN w hw).2.1⟩
  have hEq (r : ℕ) : 2 * (N (r+1) : ℤ) = 2 * (r+1) * D -
      (k : ℤ)*r + gridLevel A hA r := by
    have hh := hN' (r+1) (by omega)
    exact least_tick_grid_identity left right D r _ hk hA hh.1 hh.2
  have hk' : k ≤ 2*D := by omega
  obtain ⟨hEven, R, p, hR, hp, hgrid, hOne, hAll⟩ :=
    complementary_grid_affine_classifier A hA ⟨u,hu,hv⟩ N k D hk' hEq
  exact ⟨hA, N, R, p, hN', hEq, hEven, hR, hp, hgrid, hOne, hAll⟩

end D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
