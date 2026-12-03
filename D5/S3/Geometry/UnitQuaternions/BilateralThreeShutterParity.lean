/- GID: D5/S3/Geometry/UnitQuaternions/BilateralThreeShutterParity
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/BilateralThreeShutterParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An actual pair of bilateral gates realizes the four-route minimum separating a three-exposure signed law while all two-exposure laws agree. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import Mathlib.Tactic

noncomputable section
open scoped Quaternion
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
namespace D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity


def gate2 : Gate := ⟨(true, false, true), (true, true, true)⟩

def gate49 : Gate := ⟨(false, true, true), (true, false, false)⟩

noncomputable def rightAct (g : Gate) (v : ℍ[ℝ]) : ℍ[ℝ] :=
  unit g.2 * v * star (unit g.2)

noncomputable def rightInv (g : Gate) (v : ℍ[ℝ]) : ℍ[ℝ] :=
  star (unit g.2) * v * unit g.2

def gate (b : Bool) : Gate := if b then gate49 else gate2

private theorem run_gate49_eq_neg_run_gate2 : run [gate49] (1 : ℍ[ℝ]) = -run [gate2] 1 := by
  ext <;>
    norm_num [run, gate49, gate2, unit, sign, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]

private theorem run_gate2_ne_zero : run [gate2] (1 : ℍ[ℝ]) ≠ 0 := by
  intro h
  have hRe := congrArg (fun q : ℍ[ℝ] => q.re) h
  change (run [gate2] (1 : ℍ[ℝ])).re = 0 at hRe
  norm_num [run, gate2, unit, sign, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at hRe

private theorem rightInv_gate49_rightAct_gate2 (v : ℍ[ℝ]) :
    rightInv gate49 (rightAct gate2 v) = ⟨v.re, -v.imI, v.imJ, -v.imK⟩ := by
  ext <;>
    norm_num [rightInv, rightAct, gate49, gate2, unit, sign, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    ring

private theorem rightAct_rightInv_eq_conj (g h : Gate) (v : ℍ[ℝ]) :
    rightAct h (rightInv g v) =
      (unit h.2 * star (unit g.2)) * v * star (unit h.2 * star (unit g.2)) := by
  simp only [rightAct, rightInv, star_mul, star_star, mul_assoc]

private theorem rightAct_rightInv_flip (a b : Bool) (v : ℍ[ℝ]) :
    rightAct (gate !b) (rightInv (gate !a) v) = rightAct (gate b) (rightInv (gate a) v) := by
  have relative_product (a b : Bool) :
      unit (gate !b).2 * star (unit (gate !a).2) =
        (if a = b then (1 : ℝ) else -1) • (unit (gate b).2 * star (unit (gate a).2)) := by
    cases a <;> cases b <;> ext <;>
      norm_num [gate, gate49, gate2, unit, sign, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star]
  simp only [rightAct_rightInv_eq_conj, relative_product]
  split <;> simp

abbrev Word := Bool × Bool × Bool

def opp (x : Word) : Word :=
  (!x.1, !x.2.1, !x.2.2)

def missing (i : Fin 3) (a b c : Bool) : Word :=
  match i.val with
  | 0 => (c, a, b)
  | 1 => (a, c, b)
  | _ => (a, b, c)

def pairMass (w : Word → ℝ) (i : Fin 3) (a b : Bool) : ℝ :=
  w (missing i a b false) + w (missing i a b true)

def evenWeight (x : Word) : ℝ :=
  if xor (xor x.1 x.2.1) x.2.2 then 0 else 1 / 4

private theorem even_properties :
    (∀ x, 0 ≤ evenWeight x) ∧
    (∑ x : Word, evenWeight x) = 1 ∧
    (Finset.univ.filter (fun x => 0 < evenWeight x)).card = 4 ∧
    (∀ i a b, pairMass evenWeight i a b = 1 / 4) ∧
    (∀ x, evenWeight x * evenWeight (opp x) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x <;> norm_num [evenWeight]
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, evenWeight]
  · classical
    have exactSet : (Finset.univ.filter (fun x => 0<evenWeight x)) =
        {(false,false,false),(false,true,true),(true,false,true),(true,true,false)} := by
      ext x
      obtain ⟨a,b,c⟩ := x
      cases a <;> cases b <;> cases c <;> norm_num [evenWeight]
    rw [exactSet]
    decide
  · intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [pairMass, missing, evenWeight]
  · intro x
    fin_cases x <;> norm_num [evenWeight, opp]

private theorem total_variation :
    (∑ x : Word, |evenWeight x - evenWeight (opp x)|) / 2 = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, evenWeight, opp]

private theorem pair_total_variation (i : Fin 3) :
    (∑ a : Bool, ∑ b : Bool,
      |pairMass evenWeight i a b - pairMass (fun x => evenWeight (opp x)) i a b|) / 2 = 0 := by
  have reflected (a b : Bool) : pairMass (fun x => evenWeight (opp x)) i a b = 1 / 4 := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [pairMass, missing, evenWeight, opp]
  have uniform := even_properties.2.2.2.1 i
  norm_num [Fintype.sum_bool, uniform, reflected]

private theorem minimal_support {w : Word → ℝ} (nn : ∀ x, 0 ≤ w x)
    (pairs : ∀ i a b, pairMass w i a b = pairMass w i (!a) (!b))
    (dist : ∃ x, w x ≠ w (opp x)) :
    4 ≤ (Finset.univ.filter (fun x => 0 < w x)).card := by
  classical
  let discrepancy (x : Word) : ℝ := w x - w (opp x)
  let base := discrepancy (false, false, false)
  -- The three pair equations at (false, false) equate the four even discrepancies.
  have h₀ : w (false, false, false) + w (true, false, false) =
      w (false, true, true) + w (true, true, true) := pairs 0 false false
  have h₁ : w (false, false, false) + w (false, true, false) =
      w (true, false, true) + w (true, true, true) := pairs 1 false false
  have h₂ : w (false, false, false) + w (false, false, true) =
      w (true, true, false) + w (true, true, true) := pairs 2 false false
  have byParity (a b c : Bool) :
      discrepancy (a, b, c) = if (a ^^ b) ^^ c then -base else base := by
    cases a <;> cases b <;> cases c <;>
      simp [discrepancy, base, opp] <;> linarith only [h₀, h₁, h₂]
  have baseNe : base ≠ 0 := by
    obtain ⟨⟨a, b, c⟩, h⟩ := dist
    intro hzero
    apply h
    apply sub_eq_zero.mp
    change discrepancy (a, b, c) = 0
    rw [byParity, hzero]
    simp
  obtain ⟨odd, hodd⟩ : ∃ odd : Bool, 0 < (if odd then -base else base) := by
    rcases lt_or_gt_of_ne baseNe with h | h
    · exact ⟨true, neg_pos.mpr h⟩
    · exact ⟨false, h⟩
  -- Each choice of the first two bits gives one word of the positive parity.
  let routes : (Bool × Bool) ↪ Word :=
    ⟨fun ab => (ab.1, ab.2, (ab.1 ^^ ab.2) ^^ odd), by
      intro x y h
      exact Prod.ext (congrArg (fun z : Word => z.1) h) (congrArg (fun z : Word => z.2.1) h)⟩
  calc
    4 = (Finset.univ.map routes).card := by simp [Fintype.card_prod]
    _ ≤ _ := by
      refine Finset.card_le_card ?_
      intro x hx
      obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_map.mp hx
      have hparity : ((a ^^ b) ^^ ((a ^^ b) ^^ odd)) = odd := by
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      have hpos : 0 < discrepancy (routes (a, b)) := by
        change 0 < discrepancy (a, b, (a ^^ b) ^^ odd)
        rw [byParity, hparity]
        exact hodd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (nn _) (sub_pos.mp hpos)⟩

/-- The probability mass of an actual instrument letter, formed by summing its route fibers. -/
def massAt {X Y : Type} [Fintype X] (code : X → Y) (w : X → ℝ) (z : Y) : ℝ := by
  classical
  exact ∑ x, if code x=z then w x else 0

private theorem single_mass {X Y : Type} [Fintype X] (code : X → Y) (h : Function.Injective code)
    (w : X → ℝ) (x : X) : massAt code w (code x)=w x := by
  classical
  simp [massAt,h.eq_iff]

private theorem no_mass {X Y : Type} [Fintype X] (code : X → Y) (w : X → ℝ) {z : Y}
    (outside : ∀ x, code x≠z) : massAt code w z=0 := by
  classical
  simp [massAt,outside]

private theorem both_masses {X Y : Type} [Fintype X] (enc : Bool→X→Y) (flip : X→X)
    (inv : Function.Involutive flip) (inj : Function.Injective (enc false))
    (across : ∀ x, enc true x=enc false (flip x)) (w : X→ℝ) (z : Y) :
    (∃ x, massAt (enc false) w z=w x ∧ massAt (enc true) w z=w (flip x)) ∨
    (massAt (enc false) w z=0 ∧ massAt (enc true) w z=0) := by
  have negInj : Function.Injective (enc true) := by
    intro x y eq
    rw [across,across] at eq
    exact inv.injective (inj eq)
  by_cases hit : ∃ x, enc false x=z
  · obtain ⟨x,rfl⟩ := hit
    left
    have equiv : enc true (flip x)=enc false x := by rw [across,inv]
    exact ⟨x,single_mass _ inj _ _,equiv ▸ single_mass _ negInj _ _⟩
  · right
    refine ⟨no_mass _ _ (fun x eq => hit ⟨x,eq⟩),no_mass _ _ ?_⟩
    intro x eq
    exact hit ⟨flip x,(across x).symm.trans eq⟩

private theorem equal_laws {X Y : Type} [Fintype X] (enc : Bool→X→Y) (flip : X→X)
    (inv : Function.Involutive flip) (inj : Function.Injective (enc false))
    (across : ∀ x, enc true x=enc false (flip x)) (w : X→ℝ) :
    (∀ z, massAt (enc false) w z=massAt (enc true) w z) ↔ ∀ x, w x=w (flip x) := by
  constructor
  · intro same x
    have negInj : Function.Injective (enc true) := by
      intro a b e; rw [across,across] at e; exact inv.injective (inj e)
    have equiv : enc true (flip x)=enc false x := by rw [across,inv]
    calc
      _ = massAt (enc false) w (enc false x) := (single_mass _ inj _ _).symm
      _ = massAt (enc true) w (enc false x) := same _
      _ = w (flip x) := equiv ▸ single_mass _ negInj _ _
  · intro sym z
    obtain ⟨x,a,b⟩|⟨a,b⟩ := both_masses enc flip inv inj across w z
    · exact a.trans ((sym x).trans b.symm)
    · exact a.trans b.symm

abbrev AxisMap := ℍ[ℝ] → ℍ[ℝ]
abbrev PairLetter := (ℍ[ℝ] × ℍ[ℝ]) × AxisMap
abbrev FullLetter := (ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) × AxisMap × AxisMap × AxisMap

def standard (b : Bool) : ℍ[ℝ] := run [gate b] 1
def signedStandard (page b : Bool) : ℍ[ℝ] := if page then -standard b else standard b
def relative (a b : Bool) : AxisMap := fun v => rightAct (gate b) (rightInv (gate a) v)

def pairCode (page : Bool) (u : Bool × Bool) : PairLetter :=
  ((signedStandard page u.1,signedStandard page u.2),relative u.1 u.2)

def fullCode (page : Bool) (u : Word) : FullLetter :=
  ((signedStandard page u.1,signedStandard page u.2.1,signedStandard page u.2.2),
    relative u.1 u.2.1,relative u.1 u.2.2,relative u.2.1 u.2.2)

private def flipPair (u : Bool × Bool) : Bool × Bool := (!u.1,!u.2)
private theorem pairInv : Function.Involutive flipPair := by rintro ⟨a,b⟩; simp [flipPair]
private theorem fullInv : Function.Involutive opp := by rintro ⟨a,b,c⟩; simp [opp]

private theorem std_neg (u : Bool) : standard (!u) = -standard u := by
  cases u <;> simp [standard,gate,run_gate49_eq_neg_run_gate2]

private theorem std_inj : Function.Injective standard := by
  intro a b eq
  by_contra hn
  have oppo : b = !a := by cases a <;> cases b <;> simp_all
  rw [oppo,std_neg] at eq
  have re := congrArg (fun q : ℍ[ℝ] => q.re) eq
  cases a <;> norm_num [standard,gate,gate2,gate49,run,unit,sign,Quaternion.re_mul,
    Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] at re

private theorem pairInj : Function.Injective (pairCode false) := by
  intro a b h
  exact Prod.ext (std_inj (congrArg (fun x : PairLetter => x.1.1) h))
    (std_inj (congrArg (fun x : PairLetter => x.1.2) h))

private theorem fullInj : Function.Injective (fullCode false) := by
  intro a b h
  exact Prod.ext (std_inj (congrArg (fun x : FullLetter => x.1.1) h))
    (Prod.ext (std_inj (congrArg (fun x : FullLetter => x.1.2.1) h))
      (std_inj (congrArg (fun x : FullLetter => x.1.2.2) h)))

private theorem rel_flip (a b : Bool) : relative (!a) (!b)=relative a b :=
  funext (rightAct_rightInv_flip a b)

private theorem pair_across (u : Bool × Bool) : pairCode true u=pairCode false (flipPair u) := by
  simp [pairCode,flipPair,signedStandard,std_neg,rel_flip]
private theorem full_across (u : Word) : fullCode true u=fullCode false (opp u) := by
  simp [fullCode,opp,signedStandard,std_neg,rel_flip]

/-- A single record of the three pair laws and the complete three-exposure law. -/
abbrev Record := (Fin 3 → PairLetter → ℝ) × (FullLetter → ℝ)
def read (page : Bool) (w : Word → ℝ) : Record :=
  (fun i => massAt (pairCode page) (fun b => pairMass w i b.1 b.2),
   massAt (fullCode page) w)

private theorem pair_iff (w : Word → ℝ) (i : Fin 3) :
    (∀ z, (read false w).1 i z = (read true w).1 i z) ↔
      ∀ a b, pairMass w i a b=pairMass w i (!a) (!b) := by
  have law := equal_laws pairCode flipPair pairInv pairInj pair_across (fun b => pairMass w i b.1 b.2)
  exact ⟨fun h a b => law.mp h (a,b),fun h => law.mpr (fun z => h z.1 z.2)⟩

def parityLaw (observe : Bool → (Word → ℝ) → Record) : Prop :=
  (run [gate49] (1:ℍ[ℝ]) = -run [gate2] 1 ∧ run [gate2] (1:ℍ[ℝ]) ≠ 0 ∧
    ∀ v : ℍ[ℝ], rightInv gate49 (rightAct gate2 v)=⟨v.re,-v.imI,v.imJ,-v.imK⟩) ∧
  ((∀ x,0≤evenWeight x) ∧ (∑ x,evenWeight x)=1 ∧
    (Finset.univ.filter (fun x => 0<evenWeight x)).card=4 ∧
    (∀ i z, (observe false evenWeight).1 i z=(observe true evenWeight).1 i z) ∧
    (∀ z, (observe false evenWeight).2 z*(observe true evenWeight).2 z=0) ∧
    (∑ x : Word, |evenWeight x - evenWeight (opp x)|)/2=1) ∧
  ∀ w : Word→ℝ, (∀ x, 0≤w x) →
    (∀ i z, (observe false w).1 i z=(observe true w).1 i z) →
    (∃ z, (observe false w).2 z≠(observe true w).2 z) →
    4 ≤ (Finset.univ.filter (fun x => 0<w x)).card

private theorem full_parity : parityLaw read := by
  refine ⟨⟨run_gate49_eq_neg_run_gate2,run_gate2_ne_zero,rightInv_gate49_rightAct_gate2⟩,?_,?_⟩
  · obtain ⟨nn,prob,card,uniform,disjoint⟩ := even_properties
    refine ⟨nn,prob,card,?_,?_,total_variation⟩
    · intro i
      exact (pair_iff evenWeight i).mpr (fun a b => (uniform i a b).trans (uniform i (!a) (!b)).symm)
    · intro z
      obtain ⟨x,a,b⟩|⟨a,b⟩ := both_masses fullCode opp fullInv fullInj full_across evenWeight z
      · exact (congrArg₂ (·*·) a b).trans (disjoint x)
      · simp [read,a,b]
  · intro w nn pair different
    apply minimal_support nn (fun i => (pair_iff w i).mp (pair i))
    by_contra! same
    obtain ⟨z,ne⟩ := different
    exact ne ((equal_laws fullCode opp fullInv fullInj full_across w).mpr same z)

def pageRead (w : Word→ℝ) (page : Bool) := read page w

def shutterLaw (w : Word→ℝ) (observe : Bool→Record) : Prop :=
  (run [gate49] (1:ℍ[ℝ]) = -run [gate2] 1 ∧ run [gate2] (1:ℍ[ℝ]) ≠ 0 ∧
    ∀ v : ℍ[ℝ], rightInv gate49 (rightAct gate2 v)=⟨v.re,-v.imI,v.imJ,-v.imK⟩) ∧
  (w=evenWeight →
    (∀ x,0≤w x) ∧ (∑ x,w x)=1 ∧ (Finset.univ.filter (fun x => 0<w x)).card=4 ∧
    (∀ i z, (observe false).1 i z=(observe true).1 i z) ∧
    (∀ z, (observe false).2 z*(observe true).2 z=0) ∧
    (∑ x : Word, |w x - w (opp x)|)/2=1) ∧
  ((∀ x, 0≤w x) → (∀ i z, (observe false).1 i z=(observe true).1 i z) →
    (∃ z, (observe false).2 z≠(observe true).2 z) →
    4 ≤ (Finset.univ.filter (fun x => 0<w x)).card)

/-- The actual bilateral gates admit a four-route design with each two-exposure law
unchanged by reversing the spin page while the full physical laws have disjoint support.
Any distinguishing design on these two addresses with identical pair laws needs four routes. -/
theorem bilateral_three_shutter_parity (w : Word→ℝ) : shutterLaw w (pageRead w) := by
  exact ⟨full_parity.1,fun h => h ▸ full_parity.2.1,full_parity.2.2 w⟩

end D5.S3.Geometry.UnitQuaternions.BilateralThreeShutterParity
