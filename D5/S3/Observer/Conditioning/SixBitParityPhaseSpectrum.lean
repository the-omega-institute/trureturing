/- GID: D5/S3/Observer/Conditioning/SixBitParityPhaseSpectrum
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SixBitParityPhaseSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six-bit parity has optimal affine circle agreement 64 for doubled-zero contrast, 36 for order four, and 35 otherwise. -/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum

abbrev Word := Finset (Fin 6)
abbrev Phase := AddCircle (1 : ℝ)

structure Trial where
  contrast : Phase
  origin : Phase
  slope : Fin 6 → Phase

private def digit (x : Word) : ℤ := (x.card%2:ℕ)
private def hitSet (t : Trial) : Finset Word := by
  classical
  exact Finset.univ.filter fun x => t.origin+(∑ i∈x,t.slope i)=digit x • t.contrast

/-- Number of addresses at which a circle trial exactly reproduces the six-bit parity role. -/
def score (t : Trial) : ℕ := (hitSet t).card

/-- The proposed optimal score at this contrast on the real circle. -/
def optimum (z : Phase) : ℕ := by
  classical
  exact if (2:ℤ) • z=0 then 64 else if (4:ℤ) • z=0 then 36 else 35

private def flip (i : Fin 6) (x : Word) : Word := if i∈x then x.erase i else insert i x

private theorem twice (i : Fin 6) : Function.Involutive (flip i) := by
  intro x
  by_cases h : i∈x
  · simp [flip,h,Finset.insert_erase h]
  · simp [flip,h]

private theorem edge (t : Trial) (i : Fin 6) (many : 32 < score t) :
    ∃ x, i∉x ∧ x∈hitSet t ∧ insert i x∈hitSet t := by
  classical
  by_contra! none
  have dis : Disjoint (hitSet t) ((hitSet t).image (flip i)) := by
    apply Finset.disjoint_left.mpr
    intro y hy him
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp him
    by_cases hin : i∈x
    · exact none _ (Finset.notMem_erase i x) (by simpa [flip,hin] using hy)
        (by simpa [Finset.insert_erase hin] using hx)
    · exact none _ hin hx (by simpa [flip,hin] using hy)
  have bound := Finset.card_le_univ ((hitSet t)∪(hitSet t).image (flip i))
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (twice i).injective] at bound
  have size : Fintype.card Word=64 := by decide
  change 32 < (hitSet t).card at many
  omega

private theorem signs (t : Trial) (many : 32 < score t) :
    ∀ i, t.slope i=t.contrast ∨ t.slope i= -t.contrast := by
  intro i
  obtain ⟨x,hin,hx,hy⟩ := edge t i many
  have a := (Finset.mem_filter.mp hx).2
  have b := (Finset.mem_filter.mp hy).2
  rw [Finset.sum_insert hin] at b
  have diff : t.slope i = (digit (insert i x)-digit x) • t.contrast := by
    rw [sub_smul,←a,←b]
    abel
  have step : digit (insert i x)-digit x=1 ∨ digit (insert i x)-digit x= -1 := by
    simp only [digit,Finset.card_insert_of_notMem hin]
    omega
  rcases step with inc|dec
  · exact Or.inl (by simpa [inc] using diff)
  · exact Or.inr (by simpa [dec] using diff)

private def signedSum (negatives x : Word) : ℤ := ∑ i∈x, if i∈negatives then -1 else 1

private def residual (negatives x : Word) : ℤ := digit x - signedSum negatives x

private def predictedClass (negatives : Word) (center : Fin 14) (q : ℤ) : ℕ :=
  (Finset.univ.filter fun x : Word => (residual negatives x - (center.val-6:ℤ)) % q = 0).card

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem modular_caps : ∀ negatives : Word, ∀ center : Fin 14,
    predictedClass negatives center 4 ≤ 36 ∧ predictedClass negatives center 6 ≤ 35 := by
  decide +kernel

set_option maxRecDepth 40000 in
private theorem residual_range : ∀ s x : Word, -6 ≤ residual s x ∧ residual s x ≤ 7 ∧ residual s x % 2 = 0 := by
  decide +kernel

private theorem residual_span (s x y : Word) : |residual s x - residual s y| ≤ 7 := by
  let term (A : Word) (i : Fin 6) : ℤ := if i∈A then (if i∈s then -1 else 1) else 0
  have expand (A : Word) : (∑ i,term A i) = signedSum s A := by simp [term,signedSum]
  have step : |signedSum s x - signedSum s y| ≤ 6 := by
    rw [←expand x,←expand y,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |term x i-term y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 6,(1:ℤ) := Finset.sum_le_sum fun i _ => by
        by_cases hx : i∈x <;> by_cases hy : i∈y <;> by_cases hs : i∈s <;> norm_num [term,hx,hy,hs]
      _ = _ := by simp
  unfold residual digit
  rw [abs_le] at step ⊢
  omega

private theorem aliases {z : Phase} (two : (2:ℤ) • z≠0) {k : ℤ}
    (span : |k|≤7) (even : k%2=0) (kill : k • z=0) :
    (if (4:ℤ) • z=0 then k%4=0 else k%6=0) := by
  classical
  rw [abs_le] at span
  have noTwo : k ≠ 2 ∧ k ≠ -2 := by
    constructor <;> rintro rfl
    · exact two kill
    · exact two (by simpa only [neg_smul,neg_eq_zero] using kill)
  split_ifs with four
  · have six : (6:ℤ) • z ≠ 0 := by
      change (4+2:ℤ) • z ≠ 0
      simpa only [add_smul,four,zero_add] using two
    have noSix : k ≠ 6 ∧ k ≠ -6 := by
      constructor <;> rintro rfl
      · exact six kill
      · exact six (by simpa only [neg_smul,neg_eq_zero] using kill)
    omega
  · have noFour : k ≠ 4 ∧ k ≠ -4 := by
      constructor <;> rintro rfl
      · exact four kill
      · exact four (by simpa only [neg_smul,neg_eq_zero] using kill)
    omega

private theorem upper (t : Trial) : score t ≤ optimum t.contrast := by
  classical
  have all : score t ≤ 64 := by
    have h := Finset.card_le_univ (hitSet t)
    simpa only [score,show Fintype.card Word=64 by decide] using h
  by_cases two : (2:ℤ) • t.contrast=0
  · simpa [optimum,two] using all
  by_cases many : 32 < score t
  · let negatives : Word := Finset.univ.filter fun i => t.slope i ≠ t.contrast
    have slopes (i : Fin 6) : t.slope i=(if i∈negatives then (-1:ℤ) else 1) • t.contrast := by
      by_cases eq : t.slope i=t.contrast
      · simp [negatives,eq]
      · have neg := (signs t many i).resolve_left eq
        simp [negatives,neg]
    have offset (x : Word) (hx : x∈hitSet t) : t.origin = residual negatives x • t.contrast := by
      have hit := (Finset.mem_filter.mp hx).2
      have sum : (∑ i∈x,t.slope i) = signedSum negatives x • t.contrast := by
        rw [signedSum,Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ => slopes i
      rw [sum] at hit
      rw [residual,sub_smul,←hit]
      abel
    have existsHit : (hitSet t).Nonempty := Finset.card_pos.mp (by change 32 < (hitSet t).card at many; omega)
    obtain ⟨y,hy⟩ := existsHit
    have centerRange := residual_range negatives y
    let center : Fin 14 := ⟨(residual negatives y + 6).toNat,by omega⟩
    have represented : (center.val-6:ℤ) = residual negatives y := by dsimp [center];omega
    have compare (q : ℤ) (test : ∀ k : ℤ, |k|≤7 → k%2=0 → k • t.contrast=0 → k%q=0) :
        score t ≤ predictedClass negatives center q := by
      apply Finset.card_le_card
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [represented]
      apply test _ (residual_span negatives x y) (by have p := residual_range negatives x; omega)
      rw [sub_smul,←offset x hx,←offset y hy,sub_self]
    by_cases four : (4:ℤ) • t.contrast=0
    · have cap := compare 4 fun _ a b c => by simpa [four] using aliases two a b c
      simpa [optimum,two,four] using cap.trans (modular_caps negatives center).1
    · have cap := compare 6 fun _ a b c => by simpa [four] using aliases two a b c
      simpa [optimum,two,four] using cap.trans (modular_caps negatives center).2
  · unfold optimum
    split_ifs <;> omega

private def common (z : Phase) (c : ℤ) : Trial := ⟨z,c • z,fun _ => z⟩

private theorem commonHit (z : Phase) (c : ℤ) (x : Word)
    (h : (c+(x.card:ℤ)-digit x) • z=0) : x ∈ hitSet (common z c) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change c • z + (∑ _i∈x,z) = digit x • z
  rw [sub_smul,add_smul,natCast_zsmul,sub_eq_zero] at h
  simpa only [Finset.sum_const] using h

private theorem lower (z : Phase) : ∃ f : Trial, f.contrast=z ∧ optimum z ≤ score f := by
  classical
  by_cases two : (2:ℤ) • z=0
  · refine ⟨common z 0,rfl,?_⟩
    have covering : (Finset.univ : Finset Word) ⊆ hitSet (common z 0) := by
      intro x _
      apply commonHit
      have eq : (0+(x.card:ℤ)-digit x) = ((x.card/2:ℕ):ℤ)*2 := by unfold digit;omega
      rw [eq,mul_smul,two,smul_zero]
    have n : (Finset.univ : Finset Word).card=64 := by decide
    simpa only [optimum,ite_eq_left two,score,←n] using Finset.card_le_card covering
  · refine ⟨common z (-2),rfl,?_⟩
    by_cases four : (4:ℤ) • z=0
    · let menu := Finset.univ.filter fun x : Word => x.card=2 ∨ x.card=3 ∨ x.card=6
      have size : menu.card=36 := by decide +kernel
      have covering : menu ⊆ hitSet (common z (-2)) := by
        intro x hx
        apply commonHit
        rcases (Finset.mem_filter.mp hx).2 with h|h|h <;> norm_num [digit,h,four]
      simpa only [optimum,ite_eq_right two,ite_eq_left four,score,←size] using Finset.card_le_card covering
    · let menu := Finset.univ.filter fun x : Word => x.card=2 ∨ x.card=3
      have size : menu.card=35 := by decide +kernel
      have covering : menu ⊆ hitSet (common z (-2)) := by
        intro x hx
        apply commonHit
        rcases (Finset.mem_filter.mp hx).2 with h|h <;> norm_num [digit,h]
      simpa only [optimum,ite_eq_right two,ite_eq_right four,score,←size] using Finset.card_le_card covering

/-- Every six-bit affine circle trial satisfies the stated parity bound, and a
trial at the same target contrast attains it. -/
theorem parity_fit_optimum (t : Trial) :
    score t ≤ optimum t.contrast ∧ ∃ f : Trial, f.contrast=t.contrast ∧ score f=optimum t.contrast := by
  obtain ⟨f,contrast,bound⟩ := lower t.contrast
  exact ⟨upper t,f,contrast,le_antisymm (contrast ▸ upper f) bound⟩

end D5.S3.Observer.Conditioning.SixBitParityPhaseSpectrum
