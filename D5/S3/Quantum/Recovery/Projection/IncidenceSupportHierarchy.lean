/- GID: D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy
   mirror-E: none(waiver:exact-support-truncated-incidence-cone)
   anchors: []
   utility: none
   digest: Exact support hierarchy for biregular physical incidence recovery rows. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace IncidenceSupportHierarchy
open IncidenceRecoveryCone
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def supportedProb (A : Finset I) (s : ℕ) (p : I → ℝ) : Prop :=
  prob p ∧ ∃ U : Finset I, U⊆A ∧ U.card≤s ∧ ∀ i, i∉U → p i=0

/-- Actual own and cross denominator of a constant-multiplicity row.
For the intended quantum model c=n min(n,k), v=n k. -/
def routeKernel (c v : ℝ) (a : I → J → I → ℝ) (j : J) (l i : I) : ℝ :=
  if i=l then a i j l/c else a i j l/v

def routeBudget (A : J → Finset I) (a : I → J → I → ℝ) : Prop :=
  (∀ i j l, 0≤a i j l) ∧
  (∀ i j l, i∉A j ∨ l∉A j → a i j l=0) ∧
  (∀ i, ∑ j,∑ l,a i j l=1)

def tests (A : J → Finset I) (s : ℕ) (c v t : ℝ)
    (a : I → J → I → ℝ) : Prop :=
  ∀ j p q, supportedProb (A j) s p → supportedProb (A j) s q →
    rowProbability t (routeKernel c v a j) p q

private theorem uniform_subset_bound (A : J → Finset I) (s : ℕ) (hs : 0<s)
    (c v t : ℝ) (hc : 0<c) (hcv : c≤v) (a : I → J → I → ℝ)
    (ha : routeBudget A a) (H : tests A s c v t a)
    (j : J) (U : Finset I) (hU : U⊆A j) (hcard : U.card=s) :
    (1-t)*c*(s:ℝ)^2 ≤ ∑ i∈U,∑ l,a i j l := by
  classical
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  let p : I → ℝ := fun i => if i∈U then 1/(s:ℝ) else 0
  have hp0 : ∀ i,0≤p i := by intro i; dsimp [p]; split <;> positivity
  have hsum : ∑ i,p i=1 := by
    dsimp [p]
    rw [← Finset.sum_filter]
    simp [hcard,hsR.ne']
  have hp : supportedProb (A j) s p :=
    ⟨⟨hp0,hsum⟩,U,hU,hcard.le,fun i hi => by simp [p,hi]⟩
  have h := H j p p hp hp
  unfold rowProbability at h
  have hroot (i : I) : Real.sqrt (p i*p i)=p i := by
    rw [←sq,Real.sqrt_sq (hp0 i)]
  simp_rw [hroot,hsum,one_pow] at h
  have hcoef (l i : I) : routeKernel c v a j l i≤a i j l/c := by
    unfold routeKernel
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_left (ha.1 i j l) hc hcv
  have hpq (l i : I) : p i*p l ≤ (if i∈U then 1/(s:ℝ)^2 else 0) := by
    by_cases hi : i∈U
    · by_cases hl : l∈U
      · simp only [p,hi,hl,if_true]
        ring_nf
        exact le_rfl
      · simp [p,hi,hl] <;> positivity
    · simp [p,hi]
  have hterm (l i : I) :
      routeKernel c v a j l i*p i*p l≤
        (if i∈U then a i j l/c/(s:ℝ)^2 else 0) := by
    calc
      _ ≤ (a i j l/c)*p i*p l :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hcoef l i) (hp0 i)) (hp0 l)
      _ = (a i j l/c)*(p i*p l) := by ring
      _ ≤ (a i j l/c)*(if i∈U then 1/(s:ℝ)^2 else 0) :=
        mul_le_mul_of_nonneg_left (hpq l i) (div_nonneg (ha.1 i j l) hc.le)
      _ = _ := by split <;> simp [div_eq_mul_inv]
  have hbound :
      (∑ l,∑ i,routeKernel c v a j l i*p i*p l)≤
      (∑ i∈U,∑ l,a i j l)/(c*(s:ℝ)^2) := by
    calc
      _ ≤ ∑ l,∑ i,if i∈U then a i j l/c/(s:ℝ)^2 else 0 :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => hterm l i
      _ = _ := by
        have hU' : Finset.univ.filter (fun i : I => i∈U)=U := by ext i; simp
        have he (l : I) :
            (∑ i : I,if i∈U then a i j l/c/(s:ℝ)^2 else 0)=
              ∑ i∈U,a i j l/c/(s:ℝ)^2 := by
          rw [←Finset.sum_filter,hU']
        simp_rw [he]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_div]
        ring
  have hle : 1-t≤(∑ i∈U,∑ l,a i j l)/(c*(s:ℝ)^2) := by linarith
  have hh := (le_div_iff₀ (mul_pos hc (sq_pos_of_pos hsR))).1 hle
  nlinarith only [hh]

private theorem subset_average (A : Finset I) (R s : ℕ)
    (hR : A.card=R) (hs : 0<s) (hsR : s≤R) (f : I → ℝ) (z : ℝ)
    (H : ∀ U⊆A, U.card=s → z≤∑ i∈U,f i) :
    (R:ℝ)*z≤(s:ℝ)*∑ i∈A,f i := by
  classical
  let V := A.powersetCard s
  let C := R.choose s
  let L := (R-1).choose (s-1)
  have hV : V.card=C := by simp [V,C,Finset.card_powersetCard,hR]
  have hL : ∀ i∈A, (V.filter fun U => i∈U).card=L := by
    intro i hi
    have h := Finset.card_filter_powersetCard_subset {i} A s (by simp [hi])
      (by simpa using Nat.succ_le_iff.mpr hs)
    simpa [V,L,hR,Finset.singleton_subset_iff] using h
  have hsum : (∑ U∈V,∑ i∈U,f i)=(L:ℝ)*∑ i∈A,f i := by
    calc
      _ = ∑ U∈V,∑ i∈A,if i∈U then f i else 0 := by
        apply Finset.sum_congr rfl
        intro U hU
        have hsub := (Finset.mem_powersetCard.mp hU).1
        rw [←Finset.sum_filter]
        have he : A.filter (fun i => i∈U)=U := by
          ext i
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2,fun h => ⟨hsub h,h⟩⟩
        rw [he]
      _ = ∑ i∈A,∑ U∈V,if i∈U then f i else 0 := Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_filter,Finset.sum_const,hL i hi,nsmul_eq_mul]
  have hh : (C:ℝ)*z≤(L:ℝ)*∑ i∈A,f i := by
    rw [←hsum,←hV]
    simpa [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum fun U (hU : U∈V) =>
        H U (Finset.mem_powersetCard.mp hU).1 (Finset.mem_powersetCard.mp hU).2)
  have hCL : R*L=C*s := by
    have hr : 0<R := lt_of_lt_of_le hs hsR
    simpa [C,L,Nat.sub_add_cancel (Nat.succ_le_iff.mpr hr),
      Nat.sub_add_cancel (Nat.succ_le_iff.mpr hs)] using
      Nat.add_one_mul_choose_eq (R-1) (s-1)
  have hCL' : (R:ℝ)*(L:ℝ)=(C:ℝ)*(s:ℝ) := by exact_mod_cast hCL
  have hLp : 0<(L:ℝ) := by
    exact_mod_cast (Nat.choose_pos (by omega : s-1≤R-1))
  apply (mul_le_mul_iff_right₀ hLp).1
  calc
    _ = (s:ℝ)*((C:ℝ)*z) := by nlinarith only [hCL',congrArg (fun x : ℝ => x*z) hCL']
    _ ≤ (s:ℝ)*((L:ℝ)*∑ i∈A,f i) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Exact lower certificate for the support-truncated row cone on
any actual finite biregular incidence support. No twin hypothesis. -/
theorem supported_routes_lower (A : J → Finset I) (R D s : ℕ)
    (hs : 0<s) (hsR : s≤R) (hD : 0<D)
    (hrow : ∀ j,(A j).card=R)
    (hcol : ∀ i,(Finset.univ.filter fun j => i∈A j).card=D)
    [Nonempty J] (c v t : ℝ) (hc : 0<c) (hcv : c≤v)
    (a : I → J → I → ℝ) (ha : routeBudget A a) (H : tests A s c v t a) :
    1-1/((D:ℝ)*c*(s:ℝ))≤t := by
  classical
  have htotal (j : J) :
      (R:ℝ)*((1-t)*c*(s:ℝ)^2)≤(s:ℝ)*∑ i∈A j,∑ l,a i j l :=
    subset_average (A j) R s (hrow j) hs hsR _ _ fun U hU hcard =>
      uniform_subset_bound A s hs c v t hc hcv a ha H j U hU hcard
  have hA (j : J) :
      (∑ i∈A j,∑ l,a i j l)=∑ i,∑ l,a i j l := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    apply Finset.sum_eq_zero
    intro l _
    exact ha.2.1 i j l (Or.inl hi)
  have hsum : (∑ j,∑ i∈A j,∑ l,a i j l)=(Fintype.card I:ℝ) := by
    simp_rw [hA]
    rw [Finset.sum_comm]
    simp [ha.2.2,nsmul_eq_mul]
  have hcount : Fintype.card J*R=Fintype.card I*D := by
    calc
      _ = ∑ j : J,(A j).card := by simp [hrow,nsmul_eq_mul]
      _ = ∑ j : J,∑ i : I,if i∈A j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [←Finset.sum_filter]
        simp
      _ = ∑ i : I,∑ j : J,if i∈A j then 1 else 0 := Finset.sum_comm
      _ = _ := by simp_rw [←Finset.sum_filter]; simp [hcol,nsmul_eq_mul]
  have hcount' : (Fintype.card J:ℝ)*(R:ℝ)=(Fintype.card I:ℝ)*(D:ℝ) := by exact_mod_cast hcount
  have hJ : 0<(Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hR : 0<(R:ℝ) := by exact_mod_cast (lt_of_lt_of_le hs hsR)
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hI : 0<(Fintype.card I:ℝ) := by
    by_contra! hn
    have hz : (Fintype.card I:ℝ)=0 := le_antisymm hn (by positivity)
    rw [hz,zero_mul] at hcount'
    exact (mul_pos hJ hR).ne' hcount'
  have h := Finset.sum_le_sum fun j (_ : j∈Finset.univ) => htotal j
  simp_rw [←Finset.mul_sum] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hsum] at h
  have h' : (Fintype.card I:ℝ)*((D:ℝ)*((1-t)*c*(s:ℝ)^2))≤
      (Fintype.card I:ℝ)*(s:ℝ) := by
    calc
      _ = (Fintype.card J:ℝ)*((R:ℝ)*((1-t)*c*(s:ℝ)^2)) := by
        rw [←mul_assoc,←hcount']; ring
      _ ≤ (s:ℝ)*(Fintype.card I:ℝ) := by nlinarith only [h]
      _ = _ := by ring
  have h'' := (mul_le_mul_iff_right₀ hI).1 h'
  have h''' : (D:ℝ)*c*(s:ℝ)*(1-t)≤1 := by
    apply (mul_le_mul_iff_right₀ hs').1
    nlinarith only [h'']
  have hp : 0<(D:ℝ)*c*(s:ℝ) := by positivity
  have hh : 1-t≤1/((D:ℝ)*c*(s:ℝ)) :=
    (le_div_iff₀ hp).2 (by nlinarith only [h'''])
  linarith

/-- The pure own route attains every truncated lower threshold.
The proof uses actual incidence rowProbability, not merely diagonal
probability vectors: the two input supports may differ. -/
theorem supported_routes_attain (A : J → Finset I) (D s : ℕ)
    (hD : 0<D) (hs : 0<s)
    (hcol : ∀ i,(Finset.univ.filter fun j => i∈A j).card=D)
    (c v : ℝ) (hc : 1≤c) :
    ∃ a : I → J → I → ℝ, routeBudget A a ∧
      tests A s c v (1-1/((D:ℝ)*c*(s:ℝ))) a := by
  classical
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hc' : 0<c := by linarith
  let a : I → J → I → ℝ := fun i j l =>
    if i=l ∧ i∈A j then 1/(D:ℝ) else 0
  refine ⟨a,⟨?_,?_,?_⟩,?_⟩
  · intro i j l; dsimp [a]; split <;> positivity
  · intro i j l h
    unfold a
    split
    · rename_i ht
      rcases h with hi|hl
      · exact (hi ht.2).elim
      · exact (hl (ht.1 ▸ ht.2)).elim
    · rfl
  · intro i
    have h (j : J) : (∑ l,a i j l)=if i∈A j then 1/(D:ℝ) else 0 := by
      by_cases hi : i∈A j <;> simp [a,hi]
    simp_rw [h]
    rw [←Finset.sum_filter]
    simp [hcol,hD'.ne']
  · intro j p q hp hq
    obtain ⟨hp0,hp1⟩ := hp.1
    obtain ⟨hq0,hq1⟩ := hq.1
    obtain ⟨U,hU,hUs,hpU⟩ := hp.2
    let F : ℝ := (∑ i,Real.sqrt (p i*q i))^2
    let Z : ℝ := ∑ i,p i*q i
    have hF1 : F≤1 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))
      simp_rw [Real.sq_sqrt (hp0 _),Real.sq_sqrt (hq0 _),←Real.sqrt_mul (hp0 _),
        hp1,hq1,mul_one] at h
      exact h
    have hFZ : F≤(s:ℝ)*Z := by
      have hf : (∑ i∈U,Real.sqrt (p i*q i))=∑ i,Real.sqrt (p i*q i) := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi; simp [hpU i hi]
      have hz : (∑ i∈U,p i*q i)=Z := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi; simp [hpU i hi]
      have hh := Finset.sum_mul_sq_le_sq_mul_sq U
        (fun i => Real.sqrt (p i*q i)) (fun _ => (1:ℝ))
      simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,
        Real.sq_sqrt (mul_nonneg (hp0 _) (hq0 _))] at hh
      rw [hf,hz] at hh
      have hZ0 : 0≤Z := Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (hq0 i)
      exact hh.trans (by
        have hcard : (U.card:ℝ)≤s := by exact_mod_cast hUs
        nlinarith [mul_le_mul_of_nonneg_left hcard hZ0])
    have hB : (∑ l,∑ i,routeKernel c v a j l i*p i*q l)=Z/((D:ℝ)*c) := by
      have hterm (l i : I) : routeKernel c v a j l i*p i*q l=
          if i=l then p i*q i/((D:ℝ)*c) else 0 := by
        by_cases hi : i=l
        · subst l
          by_cases hA : i∈A j
          · simp [routeKernel,a,hA] <;> ring
          · have hz : p i=0 := hpU i (fun h => hA (hU h))
            simp [routeKernel,a,hA,hz]
        · simp [routeKernel,a,hi]
      simp_rw [hterm]
      simp [Z,←Finset.sum_div]
    unfold rowProbability
    rw [hB]
    change F≤1-1/((D:ℝ)*c*(s:ℝ))+Z/((D:ℝ)*c)
    have hden : 0<(D:ℝ)*c*(s:ℝ) := by positivity
    have hden1 : 1≤(D:ℝ)*c*(s:ℝ) := by
      have hD1 : 1≤(D:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hD)
      have hs1 : 1≤(s:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hs)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hc) hs1
    have hfactor : 0≤1-1/((D:ℝ)*c*(s:ℝ)) := by
      exact sub_nonneg.mpr ((div_le_one hden).2 hden1)
    have h1 := mul_le_mul_of_nonneg_right hF1 hfactor
    have h2 := (div_le_div_of_nonneg_right hFZ (show 0≤(D:ℝ)*c*(s:ℝ) by positivity))
    have h3 : (s:ℝ)*Z/((D:ℝ)*c*(s:ℝ))=Z/((D:ℝ)*c) := by
      field_simp [hD'.ne',hc'.ne',hs'.ne']
    rw [h3] at h2
    calc
      F = F*(1-1/((D:ℝ)*c*(s:ℝ)))+F/((D:ℝ)*c*(s:ℝ)) := by ring
      _ ≤ 1*(1-1/((D:ℝ)*c*(s:ℝ)))+Z/((D:ℝ)*c) := add_le_add h1 h2
      _ = _ := by ring


/-- Exact optimum of the physical constant-multiplicity truncated
row cone, with both the own and cross Schmidt dimensions explicit. -/
theorem biregular_support_threshold (A : J → Finset I) (R D s n k : ℕ)
    (hs : 0<s) (hsR : s≤R) (hD : 0<D) (hn : 0<n) (hk : 0<k)
    (hrow : ∀ j,(A j).card=R)
    (hcol : ∀ i,(Finset.univ.filter fun j => i∈A j).card=D)
    [Nonempty J] (t : ℝ) :
    (∃ a : I → J → I → ℝ, routeBudget A a ∧
      tests A s (n*min n k : ℕ) (n*k : ℕ) t a) ↔
    1-1/((D:ℝ)*(n*min n k:ℕ)*(s:ℝ))≤t := by
  let c : ℝ := (n*min n k:ℕ)
  let v : ℝ := (n*k:ℕ)
  have hc0 : 0<c := by
    change 0 < ((n*min n k:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hn (lt_min hn hk)
  have hc1 : 1≤c := by
    change 1 ≤ ((n*min n k:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hn (lt_min hn hk))
  have hcv : c≤v := by
    change ((n*min n k:ℕ):ℝ) ≤ ((n*k:ℕ):ℝ)
    exact_mod_cast Nat.mul_le_mul_left n (min_le_right n k)
  constructor
  · rintro ⟨a,ha,H⟩
    exact supported_routes_lower A R D s hs hsR hD hrow hcol c v t hc0 hcv a ha H
  · intro ht
    obtain ⟨a,ha,H⟩ := supported_routes_attain A D s hD hs hcol c v hc1
    refine ⟨a,ha,?_⟩
    intro j p q hp hq
    have hh := H j p q hp hq
    unfold rowProbability at *
    linarith

/-- The literal complement-of-identity incidence has no twin columns,
and realizes the whole hierarchy for arbitrarily many distinct labels
per row, including strictly larger full than two-support thresholds. -/
theorem complement_identity_twin_free_hierarchy (R s n k : ℕ)
    (hs : 0<s) (hsR : s≤R) (hn : 0<n) (hk : 0<k) (t : ℝ) :
    let A : Fin (R+1) → Finset (Fin (R+1)) := fun j => Finset.univ.erase j
    Function.Injective (fun i => Finset.univ.filter fun j => i∈A j) ∧
    ((∃ a : Fin (R+1) → Fin (R+1) → Fin (R+1) → ℝ,
        routeBudget A a ∧ tests A s (n*min n k:ℕ) (n*k:ℕ) t a) ↔
      1-1/((R:ℝ)*(n*min n k:ℕ)*(s:ℝ))≤t) := by
  classical
  let A : Fin (R+1) → Finset (Fin (R+1)) := fun j => Finset.univ.erase j
  have hrow (j : Fin (R+1)) : (A j).card=R := by
    simp [A,Finset.card_erase_of_mem]
  have he (i : Fin (R+1)) :
      (Finset.univ.filter fun j => i∈A j)=Finset.univ.erase i := by
    ext j
    simp [A,ne_comm]
  have hcol (i : Fin (R+1)) : (Finset.univ.filter fun j => i∈A j).card=R := by
    rw [he]
    simp [Finset.card_erase_of_mem]
  refine ⟨?_,biregular_support_threshold A R R s n k hs hsR
    (lt_of_lt_of_le hs hsR) hn hk hrow hcol t⟩
  intro i j hij
  by_contra hne
  change (Finset.univ.filter fun r => i∈A r)=(Finset.univ.filter fun r => j∈A r) at hij
  rw [he i,he j] at hij
  have hm : i∈Finset.univ.erase j := by simp [hne]
  rw [←hij] at hm
  exact (Finset.mem_erase.mp hm).1 rfl

#print axioms biregular_support_threshold
#print axioms complement_identity_twin_free_hierarchy
#print axioms supported_routes_lower
#print axioms supported_routes_attain
end
end IncidenceSupportHierarchy
