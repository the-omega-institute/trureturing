/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondMarkTomography
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DiamondMarkTomography
   mirror-E: none(waiver:literal-position-mark-tomography)
   anchors: []
   utility: none
   digest: Actual position-marked cap-mask moments, marker-six recovery and finite cap-law injectivity. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondCapOwnedMarkGluing
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondConnectorTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondMarkTomography
open DiamondExterior DiamondDirectedJoin DiamondLiteralPartition
open DiamondCapOwnedMarkGluing.CyclicFlags
  (typePositions cyclicOwnedMarkCount sectorExteriorKind cyclic_ownedMarkCount_eq_sector sum_flags_eq_sum_return_type_words
    typeSectorExteriorKind encoded_without_center_eq_iff_even encoded_zero_ne_cap)
open DiamondCapOwnedMarkGluing.TypeSum (typeCount typeCount_eq_zero_iff zero_cap_parity_sum)
open DiamondLiteralMarkTable (inventory table)
noncomputable section

def typeMask {m : ℕ} (τ : Fin m → Kind) : Finset (Fin m) :=
  Finset.univ.filter fun i => τ i = 2
def rawScale (t : Kind) : ℂ := if t=2 then 18 else 46
def baseWeight (t : Kind) : ℂ := if t=2 then 1 else 1/2

/-- Weight by arbitrary cap-mask mass, with normalized uniform raw flags
conditional on the actual mask. The probe is a genuine position-wise
function of the literal cyclic owned marks. -/
def moment {n : ℕ} (μ : Finset (Fin (n+2)) → ℂ)
    (g : Fin (n+2) → ℕ → ℂ) : ℂ :=
  ∑ word : Fin (n+2) → Fin 64,
    μ (typePositions word 2) *
      ∏ i, g i (cyclicOwnedMarkCount word i) / rawScale (returnType (word i))

def localMoment {n : ℕ} (g : Fin (n+2) → ℕ → ℂ)
    (τ : Fin (n+2) → Kind) (i : Fin (n+2)) : ℂ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w=τ i),
    g i (ownedMarkCount w (state (typeSectorExteriorKind τ i))) / rawScale (τ i)

/-- Exact weighted literal position factorization using the already
frozen physical exterior and return-type product theorem. -/
theorem physical_position_factorization {n : ℕ} (μ : Finset (Fin (n+2)) → ℂ)
    (g : Fin (n+2) → ℕ → ℂ) :
    moment μ g = ∑ τ : Fin (n+2) → Kind, μ (typeMask τ) * ∏ i,localMoment g τ i := by
  classical
  let A (τ : Fin (n+2) → Kind) (i : Fin (n+2)) (w : Fin 64) : ℂ :=
    g i (ownedMarkCount w (state (typeSectorExteriorKind τ i))) / rawScale (τ i)
  let W (τ : Fin (n+2) → Kind) (i : Fin (n+2)) : ℂ :=
    if i=0 then μ (typeMask τ) else 1
  have hW (τ : Fin (n+2) → Kind) : (∏ i,W τ i)=μ (typeMask τ) := by
    simp [W]
  let F (τ : Fin (n+2) → Kind) (i : Fin (n+2)) (w : Fin 64) := W τ i * A τ i w
  calc
    moment μ g = ∑ word : Fin (n+2) → Fin 64,∏ i,F (returnType ∘ word) i (word i) := by
      unfold moment
      apply Finset.sum_congr rfl
      intro word _
      simp only [F,Finset.prod_mul_distrib,hW]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [cyclic_ownedMarkCount_eq_sector]
      rfl
    _ = ∑ τ : Fin (n+2) → Kind, ∏ i,∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w=τ i),F τ i w :=
      sum_flags_eq_sum_return_type_words (n+2) F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro τ _
      simp only [F,←Finset.mul_sum,Finset.prod_mul_distrib,hW]
      rfl

private theorem localConstant (t : Kind) :
    (∑ _w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w=t),(1:ℂ)/rawScale t)=baseWeight t := by
  classical
  have h := return_type_counts
  have h0 : (Finset.univ.filter (fun w : Fin 64=>returnType w=0)).card=23 :=
    congrArg Prod.fst h
  have h1 : (Finset.univ.filter (fun w : Fin 64=>returnType w=1)).card=23 :=
    congrArg (fun z => z.2.1) h
  have h2 : (Finset.univ.filter (fun w : Fin 64=>returnType w=2)).card=18 :=
    congrArg (fun z => z.2.2) h
  rw [Finset.sum_const,nsmul_eq_mul]
  fin_cases t <;> norm_num [rawScale,baseWeight,h0,h1,h2]

private theorem localIndicator (t k : Kind) (b : Fin 7) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w=t),
      (if ownedMarkCount w (state k)=b.val then (1:ℂ) else 0)/rawScale t) =
    (table t k b : ℂ)/rawScale t := by
  classical
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul]
  have hh : (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w=t),
       if ownedMarkCount w (state k)=b.val then (1:ℂ) else 0) =
       ((Finset.univ.filter (fun w : Fin 64 => returnType w=t ∧ ownedMarkCount w (state k)=b.val)).card:ℂ) := by
    rw [←Finset.sum_filter]
    simp [Finset.filter_filter]
  rw [hh,inventory]

private theorem indicatorSix (t k : Kind) :
    (table t k 6 : ℂ)/rawScale t =
      if t=2 ∨ k≠2 then 0 else 4/46 := by
  fin_cases t <;> fin_cases k <;> norm_num [table,rawScale]

def markerSixProbe {n : ℕ} (S : Finset (Fin (n+2))) (i : Fin (n+2)) (b : ℕ) : ℂ :=
  if i∈S then if b=6 then 1 else 0 else 1
def markerZeroProbe {n : ℕ} (c : Fin (n+2)) (i : Fin (n+2)) (b : ℕ) : ℂ :=
  if i=c then if b=0 then 1 else 0 else 1

/-- In a type word, the six-marker probability is zero on every cap
and on every cap-free exterior; a through center in a nonempty cap
sector has normalized local count 4/46. -/
private theorem localSix {n : ℕ} (S : Finset (Fin (n+2)))
    (τ : Fin (n+2) → Kind) (i : Fin (n+2)) :
    localMoment (markerSixProbe S) τ i =
      if i∉S then baseWeight (τ i)
      else if τ i=2 ∨ typeCount τ 2=0 then 0 else 4/46 := by
  classical
  by_cases hi : i∈S
  · simp only [hi,not_true_eq_false,ite_false,ite_true,localMoment,markerSixProbe]
    rw [show (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w=τ i),
      (if ownedMarkCount w (state (typeSectorExteriorKind τ i))=6 then (1:ℂ) else 0)/rawScale (τ i)) =
      (table (τ i) (typeSectorExteriorKind τ i) 6:ℂ)/rawScale (τ i) from
      localIndicator (τ i) (typeSectorExteriorKind τ i) 6, indicatorSix]
    by_cases ht : τ i=2
    · simp [ht]
    · by_cases hz : typeCount τ 2=0
      · have hk : typeSectorExteriorKind τ i≠2 := by
          simp only [typeSectorExteriorKind,hz,ite_true]
          exact encoded_zero_ne_cap _
        simp [ht,hz,hk]
      · have hk : typeSectorExteriorKind τ i=2 := by simp [typeSectorExteriorKind,hz,ht]
        simp [ht,hz,hk]
  · simpa [localMoment,markerSixProbe,hi] using localConstant (τ i)

private theorem maskWeight_unit {m : ℕ} (A : Finset (Fin m)) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Kind => typeMask τ=A),
      ∏ i,baseWeight (τ i))=1 := by
  classical
  let s (i : Fin m) : Finset Kind := if i∈A then {2} else {0,1}
  have hf : (Finset.univ.filter (fun τ : Fin m → Kind => typeMask τ=A))=Fintype.piFinset s := by
    ext τ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      have hmem : (τ i=2) ↔ i∈A := by rw [←h]; simp [typeMask]
      by_cases hi : i∈A
      · simp [s,hi,hmem.mpr hi]
      · have hn : τ i≠2 := fun he => hi (hmem.mp he)
        have hh : τ i=0 ∨ τ i=1 := by
          generalize h : τ i=t at *
          fin_cases t <;> simp_all
        simp [s,hi,hh]
    · intro h
      ext i
      have hi := h i
      by_cases ha : i∈A
      · have ht : τ i=2 := by simpa [s,ha] using hi
        simp [typeMask,ha,ht]
      · have ht : τ i≠2 := by
          intro he
          simp [s,ha,he] at hi
        simp [typeMask,ha,ht]
  rw [hf,←Finset.prod_univ_sum]
  have hs (i : Fin m) : (∑ t ∈ s i,baseWeight t)=1 := by
    by_cases hi : i∈A <;> simp [s,hi,baseWeight] <;> norm_num
  simp [hs]

private theorem sum_typeMask_weight {m : ℕ} (f : Finset (Fin m) → ℂ) :
    (∑ τ : Fin m → Kind,f (typeMask τ)*∏ i,baseWeight (τ i))=∑ A,f A := by
  classical
  rw [←Finset.sum_fiberwise Finset.univ (fun τ : Fin m → Kind => typeMask τ)]
  apply Finset.sum_congr rfl
  intro A _
  calc
    _ = ∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Kind => typeMask τ=A),
          f A * ∏ i,baseWeight (τ i) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [(Finset.mem_filter.mp hτ).2]
    _ = _ := by rw [←Finset.mul_sum,maskWeight_unit,mul_one]

private theorem markerSix_product {n : ℕ} (S : Finset (Fin (n+2))) (hS : S.Nonempty)
    (τ : Fin (n+2) → Kind) :
    (∏ i,localMoment (markerSixProbe S) τ i) =
      (if (typeMask τ).Nonempty ∧ Disjoint (typeMask τ) S then (4/23:ℂ)^S.card else 0) *
      ∏ i,baseWeight (τ i) := by
  classical
  have hc : typeCount τ 2=(typeMask τ).card := rfl
  by_cases hgood : (typeMask τ).Nonempty ∧ Disjoint (typeMask τ) S
  · rw [if_pos hgood]
    have hz : typeCount τ 2≠0 := by rw [hc]; exact Finset.card_ne_zero.mpr hgood.1
    have e (i : Fin (n+2)) : localMoment (markerSixProbe S) τ i =
        (if i∈S then 4/23 else 1)*baseWeight (τ i) := by
      rw [localSix]
      by_cases hi : i∈S
      · have ht : τ i≠2 := by
          intro he
          exact Finset.disjoint_left.mp hgood.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩) hi
        simp [hi,ht,hz,baseWeight] <;> ring
      · simp [hi]
    simp_rw [e,Finset.prod_mul_distrib,Finset.prod_ite,Finset.prod_const]
    simp
  · rw [if_neg hgood,zero_mul]
    have witness : ∃ i∈S,τ i=2 ∨ typeCount τ 2=0 := by
      by_cases ha : (typeMask τ).Nonempty
      · have hnd : ¬Disjoint (typeMask τ) S := fun hd => hgood ⟨ha,hd⟩
        rw [Finset.disjoint_left] at hnd
        push_neg at hnd
        obtain ⟨i,hi,his⟩ := hnd
        exact ⟨i,his,Or.inl (Finset.mem_filter.mp hi).2⟩
      · obtain ⟨i,hi⟩ := hS
        exact ⟨i,hi,Or.inr (hc.trans (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ha)))⟩
    obtain ⟨i,hi,hw⟩ := witness
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [localSix]
    simp [hi,hw]

set_option maxHeartbeats 2000000 in
/-- The actual joint six-marker moment is the scaled through-set
containment transform, omitting the cap-free sector. -/
theorem physical_markerSix_moment {n : ℕ} (μ : Finset (Fin (n+2)) → ℂ)
    (S : Finset (Fin (n+2))) (hS : S.Nonempty) :
    moment μ (markerSixProbe S)=
      ∑ A : Finset (Fin (n+2)), μ A *
        (if A.Nonempty ∧ Disjoint A S then (4/23:ℂ)^S.card else 0) := by
  rw [physical_position_factorization]
  simp_rw [markerSix_product S hS,←mul_assoc]
  exact sum_typeMask_weight (m:=n+2)
    (fun A => μ A * (if A.Nonempty ∧ Disjoint A S then (4/23:ℂ)^S.card else 0))

private theorem zeroParity_even (n : ℕ) :
    (∑ τ : Fin (n+2) → Kind,
      if typeCount τ 2=0 ∧ Even (typeCount τ 1) then (1/2:ℂ)^(n+2) else 0)=1/2 := by
  have h := zero_cap_parity_sum (n+1) (1:ℂ) 0
  have he : (∑ τ : Fin (n+2) → Kind,
      if typeCount τ 2=0 then ((if Even (typeCount τ 1) then (1:ℂ) else 0)/2)^(n+2) else 0)=
    ∑ τ : Fin (n+2) → Kind,
      if typeCount τ 2=0 ∧ Even (typeCount τ 1) then (1/2:ℂ)^(n+2) else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    by_cases ht : typeCount τ 2=0 <;> by_cases hp : Even (typeCount τ 1) <;>
      simp [ht,hp,show n+2≠0 by omega]
  rw [←he]
  simpa [show n+2≠0 by omega] using h

private theorem zeroParity_odd (n : ℕ) :
    (∑ τ : Fin (n+2) → Kind,
      if typeCount τ 2=0 ∧ ¬Even (typeCount τ 1) then (1/2:ℂ)^(n+2) else 0)=1/2 := by
  have h := zero_cap_parity_sum (n+1) (0:ℂ) 1
  have he : (∑ τ : Fin (n+2) → Kind,
      if typeCount τ 2=0 then ((if Even (typeCount τ 1) then (0:ℂ) else 1)/2)^(n+2) else 0)=
    ∑ τ : Fin (n+2) → Kind,
      if typeCount τ 2=0 ∧ ¬Even (typeCount τ 1) then (1/2:ℂ)^(n+2) else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    by_cases ht : typeCount τ 2=0 <;> by_cases hp : Even (typeCount τ 1) <;>
      simp [ht,hp,show n+2≠0 by omega]
  rw [←he]
  simpa [show n+2≠0 by omega] using h

/-- The five complete physical local probe averages; they act on every
function of the owned-mark count, not only first moments or monomials. -/
def probeP (f : ℕ → ℂ) : ℂ := (9*f 0+10*f 1+2*f 2+2*f 3)/23
def probeO (f : ℕ → ℂ) : ℂ := (2*f 0+5*f 1+8*f 2+8*f 3)/23
def probeT (f : ℕ → ℂ) : ℂ := (7*f 1+4*f 2+8*f 3+4*f 6)/23
def probeB (f : ℕ → ℂ) : ℂ := f 1
def probeC (f : ℕ → ℂ) : ℂ := (3*f 1+5*f 2+10*f 3)/18

private def tableMoment (f : ℕ → ℂ) (t k : Kind) : ℂ :=
  ∑ b : Fin 7, (table t k b : ℂ)*(f b.val/rawScale t)

/-- Apply the already-checked literal census to an arbitrary probe. -/
private theorem arbitrary_local_table (f : ℕ → ℂ) (t k : Kind) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w=t),
      f (ownedMarkCount w (state k))/rawScale t) = tableMoment f t k := by
  classical
  let F := Finset.univ.filter (fun w : Fin 64=>returnType w=t)
  have hb (w : Fin 64) : ownedMarkCount w (state k)≤6 := by
    unfold ownedMarkCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)
  let d (w : Fin 64) : Fin 7 := ⟨ownedMarkCount w (state k),Nat.lt_succ_of_le (hb w)⟩
  change (∑ w∈F,f (ownedMarkCount w (state k))/rawScale t)=_
  calc
    _ = ∑ b : Fin 7,∑ w ∈ F with d w=b,f b.val/rawScale t := by
      simpa [d] using (Finset.sum_fiberwise' F d (fun b=>f b.val/rawScale t)).symm
    _ = _ := by
      unfold tableMoment
      apply Finset.sum_congr rfl
      intro b _
      have hf : F.filter (fun w=>d w=b) =
          Finset.univ.filter (fun w : Fin 64 => returnType w=t ∧ ownedMarkCount w (state k)=b.val) := by
        ext w
        simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · intro hw
          exact ⟨hw.1,congrArg Fin.val hw.2⟩
        · intro hw
          exact ⟨hw.1,Fin.ext hw.2⟩
      rw [Finset.sum_const,nsmul_eq_mul,hf,inventory]

private theorem tableMoment_cases (f : ℕ → ℂ) (t k : Kind) :
    tableMoment f t k =
      (if t=2 then if k=2 then probeB f else probeC f
       else if k=2 then probeT f else if t=k then probeP f else probeO f)*baseWeight t := by
  fin_cases t <;> fin_cases k <;>
    norm_num [tableMoment,table,rawScale,baseWeight,probeP,probeO,probeT,probeB,probeC,Fin.sum_univ_succ] <;> ring

private theorem localMoment_regime {n : ℕ} (g : Fin (n+2) → ℕ → ℂ)
    (τ : Fin (n+2) → Kind) (i : Fin (n+2)) :
    localMoment g τ i =
      (if typeCount τ 2=0 then
        if Even (typeCount τ 1) then probeP (g i) else probeO (g i)
       else if τ i=2 then
         if typeCount τ 2=1 then probeC (g i) else probeB (g i)
       else probeT (g i))*baseWeight (τ i) := by
  unfold localMoment
  rw [arbitrary_local_table,tableMoment_cases]
  by_cases hz : typeCount τ 2=0
  · have ht : τ i≠2 := (typeCount_eq_zero_iff τ 2).mp hz i
    have hk : typeSectorExteriorKind τ i≠2 := by
      simp only [typeSectorExteriorKind,hz,ite_true]
      exact encoded_zero_ne_cap _
    have hpos (h : τ i=1) : 0<typeCount τ 1 :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have he : τ i=typeSectorExteriorKind τ i ↔ Even (typeCount τ 1) := by
      simpa [typeSectorExteriorKind,hz] using
        encoded_without_center_eq_iff_even (typeCount τ 1) (τ i) ht hpos
    simp [hz,ht,hk,he]
  · by_cases ht : τ i=2
    · by_cases ho : typeCount τ 2=1
      · have hk : typeSectorExteriorKind τ i≠2 := by
          simp only [typeSectorExteriorKind,hz,ite_false,ht,ho,and_self,ite_true]
          exact encoded_zero_ne_cap _
        simp [hz,ht,ho,hk]
      · simp [typeSectorExteriorKind,hz,ht,ho]
    · simp [typeSectorExteriorKind,hz,ht]

/-- Nonempty cap-mask sector: a singleton cap has probe C, every cap
in a multi-cap sector has probe B, and all through sites have probe T. -/
def nonemptySectorProduct {n : ℕ} (g : Fin (n+2) → ℕ → ℂ)
    (A : Finset (Fin (n+2))) : ℂ :=
  ∏ i,if i∈A then if A.card=1 then probeC (g i) else probeB (g i)
      else probeT (g i)

/-- Full three-regime physical law for arbitrary position probes.
The cap-free contribution is the exactly fair shared parity product,
not a product of averaged local probes. Singleton and multiple-cap
sectors retain the literal per-position factors. -/
theorem physical_all_regime_moment {n : ℕ} (μ : Finset (Fin (n+2)) → ℂ)
    (g : Fin (n+2) → ℕ → ℂ) :
    moment μ g =
      μ ∅*((∏ i,probeP (g i))+(∏ i,probeO (g i)))/2 +
        ∑ A : Finset (Fin (n+2)),if A.Nonempty then μ A*nonemptySectorProduct g A else 0 := by
  classical
  rw [physical_position_factorization]
  let P : ℂ := ∏ i,probeP (g i)
  let O : ℂ := ∏ i,probeO (g i)
  let F (A : Finset (Fin (n+2))) : ℂ := if A.Nonempty then μ A*nonemptySectorProduct g A else 0
  change _ = μ ∅*(P+O)/2+∑ A,F A
  have hsplit (τ : Fin (n+2) → Kind) :
      μ (typeMask τ)*(∏ i,localMoment g τ i) =
        μ ∅*P*(if typeCount τ 2=0 ∧ Even (typeCount τ 1) then (1/2:ℂ)^(n+2) else 0) +
        μ ∅*O*(if typeCount τ 2=0 ∧ ¬Even (typeCount τ 1) then (1/2:ℂ)^(n+2) else 0) +
        F (typeMask τ)*(∏ i,baseWeight (τ i)) := by
    have hc : typeCount τ 2=(typeMask τ).card := rfl
    by_cases hz : typeCount τ 2=0
    · have hm : typeMask τ=∅ := Finset.card_eq_zero.mp (hc.symm.trans hz)
      have ht := (typeCount_eq_zero_iff τ 2).mp hz
      have hw : (∏ i,baseWeight (τ i))=(1/2:ℂ)^(n+2) := by
        simp [baseWeight,ht]
      by_cases hp : Even (typeCount τ 1)
      · simp only [localMoment_regime,hz,if_pos hp,if_true,Finset.prod_mul_distrib,hw]
        simp [F,hm,hz,hp,P] <;> ring
      · simp only [localMoment_regime,hz,if_neg hp,if_true,Finset.prod_mul_distrib,hw]
        simp [F,hm,hz,hp,O] <;> ring
    · have hm : (typeMask τ).Nonempty := Finset.card_ne_zero.mp (hc ▸ hz)
      have he (i : Fin (n+2)) :
          localMoment g τ i =
            (if i∈typeMask τ then
              if (typeMask τ).card=1 then probeC (g i) else probeB (g i)
             else probeT (g i))*baseWeight (τ i) := by
        rw [localMoment_regime,if_neg hz,hc]
        simp [typeMask]
      simp_rw [he,Finset.prod_mul_distrib]
      simp [F,hm,hz,nonemptySectorProduct,mul_assoc]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    zeroParity_even,zeroParity_odd,sum_typeMask_weight]
  ring

/-- The actual zero-marker is exclusive to the empty-cap sector,
with the exact cap-free fair-parity mixture probability 11/46.
This concrete observation consumes the full arbitrary-probe law. -/
theorem physical_markerZero_moment {n : ℕ} (μ : Finset (Fin (n+2)) → ℂ)
    (c : Fin (n+2)) : moment μ (markerZeroProbe c)=μ ∅*(11/46:ℂ) := by
  classical
  rw [physical_all_regime_moment]
  have hp (i : Fin (n+2)) : probeP (markerZeroProbe c i)=if i=c then 9/23 else 1 := by
    by_cases hi : i=c <;> norm_num [probeP,markerZeroProbe,hi]
  have ho (i : Fin (n+2)) : probeO (markerZeroProbe c i)=if i=c then 2/23 else 1 := by
    by_cases hi : i=c <;> norm_num [probeO,markerZeroProbe,hi]
  have hP : (∏ i,probeP (markerZeroProbe c i))=9/23 := by
    simp_rw [hp]
    simp
  have hO : (∏ i,probeO (markerZeroProbe c i))=2/23 := by
    simp_rw [ho]
    simp
  have hS (A : Finset (Fin (n+2))) : nonemptySectorProduct (markerZeroProbe c) A=0 := by
    unfold nonemptySectorProduct
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    by_cases hc : c∈A <;> by_cases ho : A.card=1 <;>
      norm_num [hc,ho,probeT,probeB,probeC,markerZeroProbe]
  simp_rw [hP,hO,hS,mul_zero,ite_self,Finset.sum_const_zero,add_zero] <;> ring

/-- Physical tomography: the observed zero-marker and all nonempty
six-marker moments determine the complete cap-mask mixture law. -/
theorem actual_mark_tomography {n : ℕ} (μ ν : Finset (Fin (n+2)) → ℂ)
    (hμ : ∑ A,μ A=1) (hν : ∑ A,ν A=1)
    (hzero : moment μ (markerZeroProbe (0:Fin (n+2)))=moment ν (markerZeroProbe (0:Fin (n+2))))
    (hsix : ∀ S : Finset (Fin (n+2)), S.Nonempty →
      moment μ (markerSixProbe S)=moment ν (markerSixProbe S)) : μ=ν := by
  classical
  rw [physical_markerZero_moment,physical_markerZero_moment] at hzero
  have hnil : μ ∅=ν ∅ := mul_right_cancel₀ (by norm_num : (11/46:ℂ)≠0) hzero
  have hcontain (S : Finset (Fin (n+2))) :
      (∑ A : Finset (Fin (n+2)),if Disjoint A S then μ A else 0)=
      ∑ A : Finset (Fin (n+2)),if Disjoint A S then ν A else 0 := by
    by_cases hS : S.Nonempty
    · have hh := hsix S hS
      rw [physical_markerSix_moment μ S hS,physical_markerSix_moment ν S hS] at hh
      have hre (f : Finset (Fin (n+2)) → ℂ) :
        (∑ A : Finset (Fin (n+2)), f A*(if A.Nonempty ∧ Disjoint A S then (4/23:ℂ)^S.card else 0)) =
        (4/23:ℂ)^S.card*((∑ A : Finset (Fin (n+2)),if Disjoint A S then f A else 0)-f ∅) := by
        have hs : (∑ A : Finset (Fin (n+2)),if A.Nonempty ∧ Disjoint A S then f A else 0)=
            (∑ A : Finset (Fin (n+2)),if Disjoint A S then f A else 0)-f ∅ := by
          rw [←Finset.add_sum_erase (s:=Finset.univ) _ (Finset.mem_univ ∅),
              ←Finset.add_sum_erase (s:=Finset.univ) _ (Finset.mem_univ ∅)]
          have hdis : Disjoint (∅ : Finset (Fin (n+2))) S := by simp
          simp only [Finset.not_nonempty_empty,false_and,ite_false,zero_add,hdis,ite_true]
          have he : (∑ A∈Finset.univ.erase ∅,if A.Nonempty ∧ Disjoint A S then f A else 0)=
            ∑ A∈Finset.univ.erase ∅,if Disjoint A S then f A else 0 := by
              apply Finset.sum_congr rfl
              intro A ha
              have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ha)
              simp [hne]
          rw [he]
          ring
        calc
          _ = (4/23:ℂ)^S.card * (∑ A : Finset (Fin (n+2)),if A.Nonempty ∧ Disjoint A S then f A else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro A _
            split <;> ring
          _ = _ := by rw [hs]
      rw [hre μ,hre ν] at hh
      have hsub := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (4/23:ℂ)≠0)) hh
      rw [hnil] at hsub
      exact sub_left_inj.mp hsub
    · have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [he,hμ,hν]
  have hdown (B : Finset (Fin (n+2))) :
      (∑ A∈B.powerset,μ A)=∑ A∈B.powerset,ν A := by
    have h := hcontain (Finset.univ \ B)
    have he (A : Finset (Fin (n+2))) : Disjoint A (Finset.univ \ B) ↔ A⊆B := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
      constructor
      · intro hf i hi
        by_contra hn
        exact hf hi hn
      · intro hf i hi hn
        exact hn (hf hi)
    simp_rw [he,←Finset.sum_filter] at h
    have hp : (Finset.univ.filter (fun A : Finset (Fin (n+2)) => A⊆B))=B.powerset := by ext A; simp
    simpa [hp] using h
  funext B
  have aux : ∀ k (A : Finset (Fin (n+2))), A.card=k → μ A=ν A := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hcard
      have hh := hdown A
      have ha : A∈A.powerset := Finset.mem_powerset.mpr (Finset.Subset.rfl)
      rw [←Finset.add_sum_erase _ _ ha,←Finset.add_sum_erase _ _ ha] at hh
      have hrest : (∑ C∈A.powerset.erase A, μ C)=∑ C∈A.powerset.erase A,ν C := by
        apply Finset.sum_congr rfl
        intro C hC
        have hsub : C⊆A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hC)
        have hne : C≠A := Finset.ne_of_mem_erase hC
        have hlt : C.card<k := by rw [←hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
        exact ih C.card hlt C rfl
      rw [hrest] at hh
      exact add_right_cancel hh
  exact aux B.card B rfl

#print axioms physical_position_factorization
#print axioms physical_all_regime_moment
#print axioms physical_markerSix_moment
#print axioms physical_markerZero_moment
#print axioms actual_mark_tomography
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondMarkTomography
