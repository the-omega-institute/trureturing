/- GID: D5/S3/Geometry/UnitQuaternions/FoldedCubeSharpCuts
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/FoldedCubeSharpCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sharp nonempty antipodal cut is a signed pair parity or a frustrated four-coordinate cycle. -/
import D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts
open D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity (Route toggle)
open D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity

namespace Coefficients
open D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh (character fourier)
open Walsh hiding Route

def normalized {m : ℕ} (f : Route m → ℝ) (A : Route m) := fourier f A / (2:ℝ)^m

private theorem isolate {m : ℕ} (a : Route m → ℝ) (quadratic : ∀ B, B.card ≠ 2 → a B=0)
    (i j : Fin m) (hne : i ≠ j) (x : Route m) :
    (∑ B, (a B*character B x - a B*character B (toggle i x) - a B*character B (toggle j x)
      + a B*character B (toggle i (toggle j x)))) = 4*a {i,j}*character {i,j} x := by
  classical
  rw [Finset.sum_eq_single ({i,j} : Route m)]
  · simp only [character_tau,Finset.mem_insert,Finset.mem_singleton,eq_self, true_or,or_true,
      ite_true]
    ring
  · intro B _ different
    by_cases size : B.card=2
    · have both : ¬(i∈B ∧ j∈B) := by
        rintro ⟨hi,hj⟩
        have incl : ({i,j}: Route m) ⊆ B := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          obtain rfl|rfl := hk
          · exact hi
          · exact hj
        apply different
        exact (Finset.eq_of_subset_of_card_le incl (by simp [size,hne])).symm
      by_cases hi : i∈B <;> by_cases hj : j∈B <;> simp_all [character_tau]
    · simp [quadratic B size]
  · simp

private theorem granularity {m : ℕ} (f : Route m → ℝ) (boolean : ∀ x, f x=1 ∨ f x= -1)
    (expansion : ∀ x, (∑ B, normalized f B * character B x) = f x)
    (quadratic : ∀ B, B.card ≠ 2 → normalized f B=0) (B : Route m) :
    normalized f B = -1 ∨ normalized f B= -1/2 ∨ normalized f B=0 ∨
      normalized f B=1/2 ∨ normalized f B=1 := by
  classical
  by_cases hc : B.card=2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    have eq := isolate (normalized f) quadratic i j hij ∅
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at eq
    rw [expansion,expansion,expansion,expansion] at eq
    simp only [character,Finset.inter_empty,Finset.card_empty,pow_zero,mul_one] at eq
    rcases boolean ∅ with h|h <;> rcases boolean (toggle i ∅) with h1|h1 <;>
      rcases boolean (toggle j ∅) with h2|h2 <;> rcases boolean (toggle i (toggle j ∅)) with h3|h3 <;>
      rw [h,h1,h2,h3] at eq <;> norm_num at eq <;> grind
  · exact Or.inr (Or.inr (Or.inl (quadratic B hc)))

def unitEdges {I : Type} [Fintype I] (a : I → ℝ) : Finset I := by
  classical exact Finset.univ.filter (fun i => |a i|=1)

def halfEdges {I : Type} [Fintype I] (a : I → ℝ) : Finset I := by
  classical exact Finset.univ.filter (fun i => |a i|=1/2)

private theorem edge_counts {I : Type} [Fintype I] (a : I → ℝ)
    (total : ∑ i, a i ^ 2 = 1)
    (grid : ∀ i, a i= -1 ∨ a i= -1/2 ∨ a i=0 ∨ a i=1/2 ∨ a i=1) :
    ((unitEdges a).card=1 ∧ (halfEdges a).card=0) ∨
    ((unitEdges a).card=0 ∧ (halfEdges a).card=4) := by
  classical
  have weight (i : I) :
      4*(a i)^2 = 4*(if |a i|=1 then (1:ℝ) else 0)+(if |a i|=1/2 then 1 else 0) := by
    rcases grid i with h|h|h|h|h <;> rw [h] <;> norm_num
  have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => weight i)
  rw [←Finset.mul_sum,total,mul_one,Finset.sum_add_distrib,←Finset.mul_sum] at eq
  simp only [Finset.sum_boole] at eq
  change (4:ℝ)=4*((unitEdges a).card:ℝ) + ((halfEdges a).card:ℝ) at eq
  have n : 4=4*(unitEdges a).card + (halfEdges a).card := by exact_mod_cast eq
  omega

private theorem product_rule (a b c d : ℝ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) :
    ((a+b+c+d)/2=1 ∨ (a+b+c+d)/2= -1) ↔ a*b*c*d= -1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> norm_num


private theorem character_sign {m : ℕ} (A x : Route m) : character A x=1 ∨ character A x= -1 := by
  have h := character_sq A x
  have z : (character A x-1)*(character A x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp z with u|u
  · left;linarith
  · right;linarith

private theorem four_product {I : Type} [DecidableEq I] (S : Finset I) (hc : S.card=4)
    (a : I → ℝ) (sign : ∀ i∈S, a i = 1 ∨ a i = -1) :
    ((∑ i∈S,a i)/2=1 ∨ (∑ i∈S,a i)/2= -1) ↔ (∏ i∈S,a i)= -1 := by
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,rfl⟩ := Finset.card_eq_four.mp hc
  have r := product_rule (a i) (a j) (a k) (a l)
    (sign _ (by simp)) (sign _ (by simp)) (sign _ (by simp)) (sign _ (by simp))
  simpa [ij,ik,il,jk,jl,kl,add_assoc,mul_assoc] using r

def shapes {m : ℕ} (f : Route m → ℝ) (a : Route m → ℝ) : Prop :=
    (∃ B, B.card=2 ∧ |a B|=1 ∧ ∀ x, f x=a B*character B x) ∨
    ((halfEdges a).card=4 ∧ (∀ B∈halfEdges a, B.card=2) ∧
      ∀ x, f x=(∑ B∈halfEdges a, (2*a B)*character B x)/2 ∧
        (∏ B∈halfEdges a, (2*a B)*character B x)= -1)

private theorem classify {m : ℕ} (f : Route m → ℝ) (boolean : ∀ x, f x=1 ∨ f x= -1)
    (expansion : ∀ x, (∑ B, normalized f B * character B x) = f x)
    (normalization : (∑ B, (normalized f B)^2) = 1)
    (quad : ∀ B, B.card≠2 → normalized f B=0) : shapes f (normalized f) := by
  classical
  let a := normalized f
  have grid := granularity f boolean expansion quad
  rcases edge_counts a normalization grid with ⟨unit,half⟩|⟨unit,half⟩
  · obtain ⟨B, onlyB⟩ := Finset.card_eq_one.mp unit
    have absB : |a B|=1 := by
      have h : B∈unitEdges a := by rw [onlyB];simp
      simpa [unitEdges] using h
    have two : B.card=2 := by
      by_contra h
      have z : a B=0 := quad B h
      simp [z] at absB
    refine Or.inl ⟨B,two,absB,?_⟩
    intro x
    rw [←expansion x]
    change (∑ A, a A*character A x) = a B*character B x
    apply Finset.sum_eq_single B
    · intro A _ ne
      have offUnit : |a A|≠1 := by
        intro h
        have mem : A∈unitEdges a := by simp [unitEdges,h]
        simp [onlyB,ne] at mem
      have offHalf : |a A|≠1/2 := by
        intro h
        have mem : A∈halfEdges a := by simp [halfEdges,h]
        rw [Finset.card_eq_zero.mp half] at mem
        simp at mem
      have possibilities := grid A
      change a A= -1 ∨ a A= -1/2 ∨ a A=0 ∨ a A=1/2 ∨ a A=1 at possibilities
      rcases possibilities with e|e|e|e|e <;> simp_all
      norm_num at offHalf
    · simp
  · have zeroOutside (A : Route m) (h : A∉halfEdges a) : a A=0 := by
      have offHalf : |a A|≠1/2 := by simpa [halfEdges] using h
      have offUnit : |a A|≠1 := by
        intro e
        have mem : A∈unitEdges a := by simp [unitEdges,e]
        rw [Finset.card_eq_zero.mp unit] at mem
        simp at mem
      have possibilities := grid A
      change a A= -1 ∨ a A= -1/2 ∨ a A=0 ∨ a A=1/2 ∨ a A=1 at possibilities
      rcases possibilities with e|e|e|e|e <;> simp_all
      norm_num at offHalf
    have degree (A : Route m) (h : A∈halfEdges a) : A.card=2 := by
      by_contra n
      have hz : a A=0 := quad A n
      norm_num [halfEdges,hz] at h
    refine Or.inr ⟨half,degree,?_⟩
    intro x
    have exp : f x=(∑ A∈halfEdges a, 2*a A*character A x)/2 := by
      rw [←expansion x]
      change (∑ A,a A*character A x)=_
      rw [←Finset.sum_subset (Finset.subset_univ (halfEdges a))
        (fun i _ h => by rw [zeroOutside i h,zero_mul])]
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum]
      ring
    refine ⟨exp,(four_product (halfEdges a) half _ ?_).mp (exp ▸ boolean x)⟩
    intro A h
    have ab : |a A|=1/2 := by simpa [halfEdges] using h
    rcases abs_cases (a A) with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at ab <;>
      rcases character_sign A x with z|z <;> rw [z] <;> grind


private theorem incidence_even {m : ℕ} (S : Finset (Route m)) (a : Route m → ℝ)
    (prod : ∀ x, (∏ B∈S,(2*a B)*character B x)= -1) :
    (∏ B∈S,2*a B)= -1 ∧ ∀ i : Fin m, Even ((S.filter (fun B => i∈B)).card) := by
  classical
  have sign := prod ∅
  simp only [character,Finset.inter_empty,Finset.card_empty,pow_zero,mul_one] at sign
  refine ⟨sign,?_⟩
  intro i
  have at_i := prod (toggle i ∅)
  rw [Finset.prod_mul_distrib,sign] at at_i
  simp_rw [character_tau] at at_i
  simp only [character,Finset.inter_empty,Finset.card_empty,pow_zero] at at_i
  have power : (∏ B∈S, if i∈B then (-1:ℝ) else 1) =
      (-1:ℝ)^(S.filter (fun B => i∈B)).card := by
    rw [←Finset.prod_filter]
    simp
  rw [power] at at_i
  rcases Nat.even_or_odd' (S.filter (fun B => i∈B)).card with ⟨k,h|h⟩
  · exact ⟨k,by omega⟩
  · rw [h,pow_succ,pow_mul] at at_i
    norm_num at at_i


/-- The four nonzero two-coordinate modes form a simple cycle on four active inputs. -/
private theorem support_cycle {m : ℕ} (S : Finset (Route m)) (four : S.card=4)
    (pairs : ∀ B∈S, B.card=2) (even : ∀ i : Fin m, Even ((S.filter (fun B => i∈B)).card)) :
    (S.biUnion id).card=4 ∧ ∀ i∈S.biUnion id, (S.filter (fun B => i∈B)).card=2 := by
  classical
  let V := S.biUnion id
  let deg (i : Fin m) := (S.filter (fun B => i∈B)).card
  have sub (B : Route m) (h : B∈S) : B ⊆ V := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨B,h,hi⟩
  have count (B : Route m) (h : B∈S) : V.filter (fun i => i∈B) = B := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hb => ⟨sub B h hb,hb⟩⟩
  have sumDeg : (∑ i∈V,deg i)=8 := by
    calc
      (∑ i∈V,deg i) = ∑ i∈V,∑ B∈S, if i∈B then 1 else 0 := by simp [deg]
      _ = ∑ B∈S,∑ i∈V, if i∈B then 1 else 0 := Finset.sum_comm
      _ = ∑ B∈S, (2:ℕ) := by
        apply Finset.sum_congr rfl
        intro B h
        rw [Finset.sum_boole,count B h,pairs B h]
        norm_num
      _ = 8 := by simp [four]
  have lower (i : Fin m) (h : i∈V) : 2≤deg i := by
    obtain ⟨B,hB,hi⟩ := Finset.mem_biUnion.mp h
    have positive : 0<deg i := Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,hi⟩⟩
    obtain ⟨k,e⟩ := even i
    change deg i=k+k at e
    omega
  have minTotal := Finset.sum_le_sum lower
  rw [sumDeg,Finset.sum_const,smul_eq_mul] at minTotal
  have edges : S ⊆ V.powersetCard 2 := fun B h => Finset.mem_powersetCard.mpr ⟨sub B h,pairs B h⟩
  have maxEdges := Finset.card_le_card edges
  rw [four,Finset.card_powersetCard] at maxEdges
  have minV : 4≤V.card := by
    by_contra! small
    interval_cases h : V.card <;> norm_num [Nat.choose] at maxEdges
  have size : V.card=4 := by omega
  refine ⟨size,?_⟩
  intro i hi
  have sumEq : (∑ j∈V, (2:ℕ)) = ∑ j∈V,deg j := by simp [size,sumDeg]
  exact ((Finset.sum_eq_sum_iff_of_le lower).mp sumEq i hi).symm
end Coefficients

namespace SharpSpectrum
open D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh (character fourier)
open Walsh hiding Route

variable {m : ℕ}

abbrev sign (A : Finset (Route m)) := cutSign A

def Antipodal (A : Finset (Route m)) : Prop :=
  ∀ x : Route m, x ∈ A ↔ xᶜ ∈ A

private theorem balance_of_cut_eq (A : Finset (Route m)) (hne : A.Nonempty)
    (hsym : Antipodal A) (hsmall : 2*A.card ≤ Fintype.card (Route m))
    (hcut : cut A=4*(A.card:ℝ)) : 2*A.card=Fintype.card (Route m) := by
  let N := (2:ℝ)^m
  let a : ℝ := A.card
  have hN : 0<N := by dsimp [N]; positivity
  have ha : 0<a := by dsimp [a]; exact_mod_cast hne.card_pos
  have bound := (cut_walsh_spectrum A).2.2.2.2.2 hsym
  rw [hcut] at bound
  have product : (1/2-a/N)*a ≤ 0 := by dsimp [a,N]; linarith only [bound]
  have half : 1/2 ≤ a/N := sub_nonpos.mp (nonpos_of_mul_nonpos_left product ha)
  have size := (le_div_iff₀ hN).mp half
  have le : N ≤ 2*a := by linarith only [size]
  have count : (Fintype.card (Route m):ℝ) = N := by simp [N,BilateralPuncturedParity.Route]
  apply le_antisymm hsmall
  exact_mod_cast (show (Fintype.card (Route m):ℝ) ≤ 2*(A.card:ℝ) from count.trans_le le)

/-- Sharpness forces balance, and then precisely the second-degree modes can remain. -/
private theorem antipodal_cut_equality (A : Finset (Route m)) (hne : A.Nonempty)
    (hsym : Antipodal A) (hsmall : 2*A.card ≤ Fintype.card (Route m))
    (hcut : cut A=4*(A.card:ℝ)) : 2*A.card=Fintype.card (Route m) ∧
      ∀ B : Route m, B.card≠2 → fourier (sign A) B=0 := by
  have balance := balance_of_cut_eq A hne hsym hsmall hcut
  have count : 2*(A.card:ℝ)=(2:ℝ)^m := by
    exact_mod_cast (show 2*A.card=2^m by simpa [BilateralPuncturedParity.Route] using balance)
  obtain ⟨_,_,dc,defect,reflection,_⟩ := cut_walsh_spectrum A
  have low (B : Route m) (hb : B.card < 2) : cutCoefficient A B = 0 := by
    by_cases z : B.card = 0
    · rw [Finset.card_eq_zero.mp z,dc,count,sub_self]
    · have one : B.card = 1 := by omega
      exact reflection.mp hsym B (one ▸ (by decide : Odd 1))
  have nonneg (B : Route m) : 0 ≤ (4*(B.card:ℝ)-8)*(cutCoefficient A B)^2 := by
    by_cases b : B.card<2
    · simp [low B b]
    · have large : (2:ℝ) ≤ B.card := by exact_mod_cast (show 2≤B.card by omega)
      exact mul_nonneg (by linarith) (sq_nonneg _)
  have zero : (∑ B, (4*(B.card:ℝ)-8)*(cutCoefficient A B)^2)=0 := by
    rw [←defect,hcut,←count]
    ring
  refine ⟨balance,?_⟩
  intro B hb
  by_cases hlow : B.card<2
  · exact low B hlow
  · have large : (2:ℝ)<B.card := by exact_mod_cast (show 2<B.card by omega)
    have factor : 4*(B.card:ℝ)-8≠0 := by linarith
    have point := (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => nonneg B)).mp zero B (Finset.mem_univ B)
    change cutCoefficient A B=0
    simpa [factor] using point

/-- Conversely, when all surviving modes have degree two, the cut hits the lower bound. -/
private theorem antipodal_cut_equality_converse (A : Finset (Route m))
    (degree : ∀ B : Route m, B.card≠2 → fourier (sign A) B=0) :
    A.Nonempty ∧ Antipodal A ∧ 2*A.card=Fintype.card (Route m) ∧ cut A=4*(A.card:ℝ) := by
  obtain ⟨_,_,dc,defect,reflection,_⟩ := cut_walsh_spectrum A
  have vanish (B : Route m) (hb : B.card≠2) : cutCoefficient A B=0 := degree B hb
  have zero := vanish ∅ (by simp)
  rw [dc] at zero
  have half := sub_eq_zero.mp zero
  have balance : 2*A.card=Fintype.card (Route m) := by
    simpa [BilateralPuncturedParity.Route] using
      (show 2*A.card=2^m by exact_mod_cast half)
  have pos : 0<Fintype.card (Route m) := Fintype.card_pos
  have sym := reflection.mpr (fun B odd => vanish B (by
    rintro eq
    rw [eq] at odd
    exact (by decide : ¬Odd 2) odd))
  have point (B : Route m) : (4*(B.card:ℝ)-8)*(cutCoefficient A B)^2=0 := by
    by_cases hb : B.card=2
    · norm_num [hb]
    · simp [vanish B hb]
  simp only [point,Finset.sum_const_zero] at defect
  have energy := (mul_eq_zero.mp defect).resolve_left (by positivity)
  exact ⟨Finset.card_pos.mp (by omega),sym,balance,by linarith only [half,energy]⟩

end SharpSpectrum

open D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.Walsh (character fourier)
open Coefficients (normalized halfEdges)
open SharpSpectrum (sign Antipodal)

/-- A cut records which routes fall on the positive side of an exposure threshold. -/
structure Experiment where
  length : ℕ
  positive : Finset (Route length)

def measured (e : Experiment) (x : Route e.length) := sign e.positive x

def sharp (e : Experiment) : Prop :=
  e.positive.Nonempty ∧ Antipodal e.positive ∧ 2*e.positive.card ≤ Fintype.card (Route e.length) ∧
    cut e.positive=4*(e.positive.card:ℝ)

/-- The four two-element modes are the edges of a simple cycle on four active coordinates.
The doubled edge coefficients are signs, and their product is negative. -/
def cycleShape {m : ℕ} (f : Route m → ℝ) (a : Route m → ℝ) : Prop :=
  let S := halfEdges a
  S.card=4 ∧ (∀ B∈S, B.card=2) ∧ (S.biUnion id).card=4 ∧
  (∀ i∈S.biUnion id, (S.filter (fun B => i∈B)).card=2) ∧
  (∏ B∈S,2*a B)= -1 ∧ ∀ x, f x=(∑ B∈S, (2*a B)*character B x)/2

def cutLaw (e : Experiment) (f : Route e.length → ℝ) : Prop :=
  (sharp e ↔ ∀ B, B.card≠2 → fourier f B=0) ∧
  (sharp e → 2*e.positive.card=Fintype.card (Route e.length) ∧
    ((∃ B, B.card=2 ∧ |normalized f B|=1 ∧ ∀ x, f x=normalized f B*character B x) ∨
      cycleShape f (normalized f)))

/-- The sharp antipodal cuts are exactly the pure quadratic signs. Such a sign is
one pair parity or a signed four-cycle with the four coefficient signs multiplying to minus one. -/
theorem folded_cube_sharp_cuts (e : Experiment) : cutLaw e (measured e) := by
  have forward (h : sharp e) := SharpSpectrum.antipodal_cut_equality e.positive h.1
    h.2.1 h.2.2.1 h.2.2.2
  constructor
  · constructor
    · exact fun h => (forward h).2
    · intro h
      obtain ⟨hne,hs,half,hcut⟩ := SharpSpectrum.antipodal_cut_equality_converse e.positive h
      exact ⟨hne,hs,half.le,hcut⟩
  · intro h
    obtain ⟨half,hdeg⟩ := forward h
    refine ⟨half,?_⟩
    have bits (x : Route e.length) : measured e x=1 ∨ measured e x= -1 := by
      by_cases hx : x∈e.positive <;> norm_num [measured,sign,cutSign,indicator,hx]
    have hn (B : Route e.length) (hb : B.card≠2) : normalized (measured e) B=0 := by
      unfold normalized
      rw [show fourier (measured e) B=0 from hdeg B hb,zero_div]
    have spectral := cut_walsh_spectrum e.positive
    rcases Coefficients.classify (measured e) bits spectral.1 spectral.2.1 hn with single|⟨count,pairs,exp⟩
    · exact Or.inl single
    · have inc := Coefficients.incidence_even _ _ (fun x => (exp x).2)
      obtain ⟨vertices,degrees⟩ := Coefficients.support_cycle _ count pairs inc.2
      exact Or.inr ⟨count,pairs,vertices,degrees,inc.1,fun x => (exp x).1⟩

end D5.S3.Geometry.UnitQuaternions.FoldedCubeSharpCuts
