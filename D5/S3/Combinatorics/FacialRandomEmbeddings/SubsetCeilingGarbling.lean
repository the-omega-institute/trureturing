/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCeilingGarbling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/SubsetCeilingGarbling
   mirror-E: none(waiver:unequal-minimum-subset-ceiling)
   anchors: []
   utility: none
   digest: Exact labelled stochastic subset garbling rigidity at a common submaximal observation ceiling, arbitrary feasible latent minimum. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetCeilingGarbling
noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Real stochastic labelled subset postprocessing on the common
feasible latent sizes T..N only. After multiplying by the positive
source normalizer, the target column equation uses the actual ratio r.
No comparison is imposed below the common minimum T. -/
def FeasibleStochasticGarbling (X : Finset α) (a b r : ℕ→ℝ) (T : ℕ)
    (K : Finset α→Finset α→ℝ) : Prop :=
  (∀ U⊆X,∀ V⊆X,0≤K U V) ∧
  (∀ U⊆X,∑ V∈X.powerset,K U V=1) ∧
  (∀ S⊆X,T≤S.card→∀ V⊆X,
    (∑ U∈S.powerset,a U.card*K U V)=if V⊆S then b V.card*r S.card else 0)

private theorem subset_support (X : Finset α) (a b r : ℕ→ℝ) (T : ℕ)
    (hT : T<X.card) (ha : ∀ u,0≤a u)
    (K : Finset α→Finset α→ℝ) (hK : FeasibleStochasticGarbling X a b r T K)
    (U V : Finset α) (hU : U⊆X) (hV : V⊆X) (hp : 0<a U.card)
    (hn : ¬V⊆U) : K U V=0 := by
  classical
  obtain ⟨x,hxV,hxU⟩ := Finset.not_subset.mp hn
  have hxX := hV hxV
  have hUE : U⊆X.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun he=>hxU (he ▸ hy),hU hy⟩
  have hcardE : (X.erase x).card=X.card-1 := Finset.card_erase_of_mem hxX
  have hUC := Finset.card_le_card hUE
  have hmax : max T U.card≤(X.erase x).card := max_le (by omega) hUC
  obtain ⟨S,hUS,hSE,hScard⟩ :=
    Finset.exists_subsuperset_card_eq hUE (le_max_right _ _) hmax
  have hSX : S⊆X := hSE.trans (Finset.erase_subset _ _)
  have hTS : T≤S.card := by rw [hScard]; exact le_max_left _ _
  have hxS : x∉S := fun hx=>(Finset.mem_erase.mp (hSE hx)).1 rfl
  have hVS : ¬V⊆S := fun h=>hxS (h hxV)
  have hzero := hK.2.2 S hSX hTS V hV
  rw [if_neg hVS] at hzero
  have hh : a U.card*K U V≤∑ W∈S.powerset,a W.card*K W V :=
    Finset.single_le_sum (fun W hW=>mul_nonneg (ha _)
      (hK.1 W ((Finset.mem_powerset.mp hW).trans hSX) V hV))
      (Finset.mem_powerset.mpr hUS)
  rw [hzero] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right hh hp) (hK.1 U hU V hV)

private theorem observable_card_le (a : ℕ→ℝ) (D : ℕ)
    (hceil : ∀ u>D,a u=0) (U : Finset α) (hp : 0<a U.card) :
    U.card≤D := by
  by_contra! hn
  rw [hceil _ hn] at hp
  exact (lt_irrefl 0) hp

private theorem top_target_mass (X : Finset α) (a b r : ℕ→ℝ) (T D : ℕ)
    (hT : T<X.card) (ha : ∀ u,0≤a u) (hceil : ∀ u>D,a u=0)
    (K : Finset α→Finset α→ℝ) (hK : FeasibleStochasticGarbling X a b r T K)
    (V S : Finset α) (hVS : V⊆S) (hSX : S⊆X) (hTS : T≤S.card)
    (hVD : V.card=D) :
    a D*K V V=b D*r S.card := by
  classical
  have hV := hVS.trans hSX
  have hsum := hK.2.2 S hSX hTS V hV
  rw [if_pos hVS,hVD] at hsum
  have he : (∑ U∈S.powerset,a U.card*K U V)=a D*K V V := by
    rw [Finset.sum_eq_single V,hVD]
    · intro U hU hUV
      have hUX := (Finset.mem_powerset.mp hU).trans hSX
      by_cases hz : a U.card=0
      · rw [hz,zero_mul]
      · have hp : 0<a U.card := lt_of_le_of_ne (ha _) (Ne.symm hz)
        have hUD:=observable_card_le a D hceil U hp
        have hn : ¬V⊆U := by
          intro hsub
          exact hUV (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rw [subset_support X a b r T hT ha K hK U V hUX hV hp hn,mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_powerset.mpr hVS))
  rw [he] at hsum
  exact hsum

private theorem top_ratio_equal (X : Finset α) (a b r : ℕ→ℝ) (T D : ℕ)
    (hTD : T≤D) (hDX : D<X.card) (ha : ∀ u,0≤a u) (hceil : ∀ u>D,a u=0)
    (hbD : 0<b D)
    (K : Finset α→Finset α→ℝ) (hK : FeasibleStochasticGarbling X a b r T K) :
    r D=r (D+1) := by
  obtain ⟨V,hVX,hVD⟩:=Finset.exists_subset_card_eq (s:=X) (n:=D) (by omega)
  obtain ⟨S,hVS,hSX,hSD⟩:=Finset.exists_subsuperset_card_eq hVX
    (n:=D+1) (by omega) (by omega)
  have hT : T<X.card := by omega
  have h0:=top_target_mass X a b r T D hT ha hceil K hK V V
    Finset.Subset.rfl hVX (by omega) hVD
  have h1:=top_target_mass X a b r T D hT ha hceil K hK V S
    hVS hSX (by omega) hVD
  rw [hVD] at h0
  rw [hSD] at h1
  exact mul_left_cancel₀ hbD.ne' (h0.symm.trans h1)

private theorem off_diagonal (X : Finset α) (a b r : ℕ→ℝ) (T D : ℕ)
    (hTD : T≤D) (hDX : D<X.card) (ha : ∀ u,0≤a u)
    (hceil : ∀ u>D,a u=0) (hr : r D=r (D+1))
    (K : Finset α→Finset α→ℝ) (hK : FeasibleStochasticGarbling X a b r T K)
    (U V : Finset α) (hU : U⊆X) (hV : V⊆X)
    (hp : 0<a U.card) (hne : V≠U) : K U V=0 := by
  classical
  by_cases hVU : V⊆U
  · have hUV : ¬U⊆V := fun h=>hne (Finset.Subset.antisymm hVU h)
    obtain ⟨x,hxU,hxV⟩:=Finset.not_subset.mp hUV
    have hxX:=hU hxU
    have hUE : U.erase x⊆X.erase x := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hne,hyU⟩
      exact Finset.mem_erase.mpr ⟨hne,hU hyU⟩
    have hUD:=observable_card_le a D hceil U hp
    have hcardE : (X.erase x).card=X.card-1 := Finset.card_erase_of_mem hxX
    obtain ⟨S,hUS,hSE,hSD⟩:=Finset.exists_subsuperset_card_eq hUE
      ((Finset.card_le_card (Finset.erase_subset x U)).trans hUD) (by omega : D≤(X.erase x).card)
    have hSX : S⊆X := hSE.trans (Finset.erase_subset _ _)
    have hxS : x∉S := fun hx=>(Finset.mem_erase.mp (hSE hx)).1 rfl
    let S' := insert x S
    have hS'X : S'⊆X := by exact Finset.insert_subset_iff.mpr ⟨hxX,hSX⟩
    have hS'D : S'.card=D+1 := by rw [Finset.card_insert_of_notMem hxS,hSD]
    have hSS' : S⊆S' := Finset.subset_insert _ _
    have hVS : V⊆S := by
      intro y hy
      apply hUS
      exact Finset.mem_erase.mpr ⟨fun he=>hxV (he ▸ hy),hVU hy⟩
    have hUS' : U⊆S' := by
      intro y hy
      by_cases he : y=x
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (hUS (Finset.mem_erase.mpr ⟨he,hy⟩)))
    have hnot : U∉S.powerset := by
      intro hh
      exact hxS (Finset.mem_powerset.mp hh hxU)
    have htop : insert U S.powerset⊆S'.powerset := by
      exact Finset.insert_subset_iff.mpr ⟨Finset.mem_powerset.mpr hUS',
        Finset.powerset_mono.mpr hSS'⟩
    have h0:=hK.2.2 S hSX (by omega) V hV
    have h1:=hK.2.2 S' hS'X (by omega) V hV
    rw [if_pos hVS,hSD,hr] at h0
    rw [if_pos (hVS.trans hSS'),hS'D] at h1
    have hle := Finset.sum_le_sum_of_subset_of_nonneg htop
      (f:=fun W=>a W.card*K W V)
      (fun W hW _=>mul_nonneg (ha _) (hK.1 W
        ((Finset.mem_powerset.mp hW).trans hS'X) V hV))
    rw [Finset.sum_insert hnot,h0,h1] at hle
    have hz : a U.card*K U V≤0 := by linarith only [hle]
    exact le_antisymm (nonpos_of_mul_nonpos_right hz hp) (hK.1 U hU V hV)
  · exact subset_support X a b r T (by omega) ha K hK U V hU hV hp hVU

/-- Direct labelled same-ceiling rigidity, with arbitrary observation
minima and only the common feasible latent size bound. Every observable
row of every real garbling must be identity; the cardinal weights are
proportional on the entire labelled carrier. In particular unequal
minima cannot give a same-ceiling Blackwell comparison. No symmetry
averaging, Newton completion or optimization is used. -/
theorem same_ceiling_labelled_garbling_identity
    (X : Finset α) (a b r : ℕ→ℝ) (T D : ℕ)
    (hTD : T≤D) (hDX : D<X.card) (ha : ∀ u,0≤a u)
    (hceil : ∀ u>D,a u=0) (hbD : 0<b D)
    (K : Finset α→Finset α→ℝ) (hK : FeasibleStochasticGarbling X a b r T K) :
    (∀ U⊆X,0<a U.card→
      K U U=1 ∧ ∀ V⊆X,V≠U→K U V=0) ∧
    (∀ u≤X.card,a u=b u*r X.card) := by
  classical
  have hr := top_ratio_equal X a b r T D hTD hDX ha hceil hbD K hK
  have hzero (U V : Finset α) (hU : U⊆X) (hV : V⊆X)
      (hp : 0<a U.card) (hne : V≠U) : K U V=0 :=
    off_diagonal X a b r T D hTD hDX ha hceil hr K hK U V hU hV hp hne
  have hid (U : Finset α) (hU : U⊆X) (hp : 0<a U.card) : K U U=1 := by
    have hs:=hK.2.1 U hU
    rw [Finset.sum_eq_single U] at hs
    · exact hs
    · intro V hV hne
      exact hzero U V hU (Finset.mem_powerset.mp hV) hp hne
    · intro hn
      exact False.elim (hn (Finset.mem_powerset.mpr hU))
  refine ⟨fun U hU hp=>⟨hid U hU hp,fun V hV hne=>hzero U V hU hV hp hne⟩,?_⟩
  intro u hu
  obtain ⟨V,hVX,hVu⟩:=Finset.exists_subset_card_eq (s:=X) (n:=u) hu
  have hs:=hK.2.2 X Finset.Subset.rfl (by omega) V hVX
  rw [if_pos hVX,Finset.sum_eq_single V] at hs
  · have hd : a V.card*K V V=a V.card := by
      by_cases hz : a V.card=0
      · rw [hz,zero_mul]
      · rw [hid V hVX (lt_of_le_of_ne (ha _) (Ne.symm hz)),mul_one]
    rw [hd,hVu] at hs
    exact hs
  · intro U hU hUV
    by_cases hz : a U.card=0
    · rw [hz,zero_mul]
    · rw [hzero U V (Finset.mem_powerset.mp hU) hVX
        (lt_of_le_of_ne (ha _) (Ne.symm hz)) hUV.symm,mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hVX))

/-- Under the actual normalization relation on the common feasible
latent masks, common submaximal ceiling admits a stochastic comparison
if and only if the observation weights are positively proportional.
This includes unequal feasibility minima: the weights on smaller
masks are not ignored merely because their corresponding latent
states are unavailable. -/
theorem same_ceiling_garbling_iff_proportional
    (X : Finset α) (a b r : ℕ→ℝ) (T D : ℕ)
    (hTD : T≤D) (hDX : D<X.card)
    (ha : ∀ u,0≤a u) (hb : ∀ u,0≤b u)
    (hceil : ∀ u>D,a u=0) (hbD : 0<b D)
    (hrN : 0<r X.card)
    (hmin : ∃ v≤T,0<b v)
    (hrel : ∀ S⊆X,T≤S.card→
      (∑ U∈S.powerset,a U.card)=r S.card*(∑ U∈S.powerset,b U.card)) :
    (∃ K,FeasibleStochasticGarbling X a b r T K) ↔
      ∃ c : ℝ,0<c ∧ ∀ u≤X.card,a u=c*b u := by
  classical
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨r X.card,hrN,?_⟩
    have h:= (same_ceiling_labelled_garbling_identity X a b r T D
      hTD hDX ha hceil hbD K hK).2
    intro u hu
    rw [h u hu,mul_comm]
  · rintro ⟨c,hc,hprop⟩
    let K : Finset α→Finset α→ℝ := fun U V=>if U=V then 1 else 0
    refine ⟨K,?_,?_,?_⟩
    · intro U hU V hV
      unfold K
      split <;> norm_num
    · intro U hU
      unfold K
      rw [Finset.sum_eq_single U]
      · simp
      · intro V _ hne
        simp [Ne.symm hne]
      · intro hn
        exact False.elim (hn (Finset.mem_powerset.mpr hU))
    · intro S hSX hTS V hVX
      obtain ⟨v,hv,hbpos⟩:=hmin
      obtain ⟨W,hWS,hWv⟩:=Finset.exists_subset_card_eq (s:=S) (n:=v) (hv.trans hTS)
      have hsumpos : 0<∑ U∈S.powerset,b U.card := by
        have hle : b W.card≤∑ U∈S.powerset,b U.card :=
          Finset.single_le_sum (fun U _=>hb _) (Finset.mem_powerset.mpr hWS)
        rw [hWv] at hle
        exact hbpos.trans_le hle
      have hsum : (∑ U∈S.powerset,a U.card)=c*(∑ U∈S.powerset,b U.card) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U hU
        exact hprop _ (Finset.card_le_card ((Finset.mem_powerset.mp hU).trans hSX))
      have hrS : r S.card=c :=
        mul_right_cancel₀ hsumpos.ne' ((hrel S hSX hTS).symm.trans hsum)
      rw [hrS]
      by_cases hVS : V⊆S
      · rw [if_pos hVS,Finset.sum_eq_single V]
        · simp [K,hprop _ (Finset.card_le_card hVX),mul_comm]
        · intro U _ hne
          simp [K,hne]
        · intro hn
          exact False.elim (hn (Finset.mem_powerset.mpr hVS))
      · rw [if_neg hVS]
        apply Finset.sum_eq_zero
        intro U hU
        have hne : U≠V := fun he=>hVS (he ▸ Finset.mem_powerset.mp hU)
        simp [K,hne]

#print axioms same_ceiling_garbling_iff_proportional
#print axioms same_ceiling_labelled_garbling_identity
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetCeilingGarbling
