/- GID: D5/S3/Geometry/AngularReadouts/SignedRankCertificate
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedRankCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded ranks and vertex signs certify absence of a negative closed walk by an edgewise check. Signed predecessor sets construct such labels whenever no vertex reaches its opposite parity copy. -/
import D5.S3.Geometry.AngularReadouts.FiniteReachabilityScan
import D5.S3.Geometry.AngularReadouts.NegativeClosedWalk

namespace D5.S3.Geometry.AngularReadouts.SignedRankCertificate
open NegativeClosedWalk
set_option autoImplicit false

abbrev Labels (n : ℕ) := Fin n → Fin (2*n+1) × Bool

def Local {n : ℕ} (g : Fin n → Fin n → ℤ) (C : Labels n) :=
  ∀ i j, g i j ≠ 0 → (C i).1 ≤ (C j).1 ∧
    ((C i).1=(C j).1 → (C j).2=((C i).2 ^^ decide (g i j<0)))

instance {n : ℕ} (g : Fin n → Fin n → ℤ) (C : Labels n) : Decidable (Local g C) := by
  unfold Local; infer_instance

def check {n : ℕ} (g : Fin n → Fin n → ℤ) (C : Labels n) :=
  decide (Local g C)

theorem check_iff {n : ℕ} (g : Fin n → Fin n → ℤ) (C : Labels n) : check g C=true ↔ Local g C :=
  decide_eq_true_iff

theorem sound {n : ℕ} {g : Fin n → Fin n → ℤ} {C : Labels n} (ok : Local g C) :
    ¬ ∃ j, Relation.ReflTransGen (Lift g) (j,false) (j,true) := by
  let rank (u : Fin n × Bool) := (C u.1).1
  let bit (u : Fin n × Bool) := u.2 ^^ (C u.1).2
  have path {a b : Fin n × Bool} (h : Relation.ReflTransGen (Lift g) a b) :
      rank a ≤ rank b ∧ (rank a=rank b → bit a=bit b) := by
    induction h with
    | refl => exact ⟨le_rfl,fun _ => rfl⟩
    | @tail v w _ step ih =>
      obtain ⟨edge,flip⟩ := step
      obtain ⟨le,sgn⟩ := ok v.1 w.1 edge
      refine ⟨ih.1.trans le,fun eq => ?_⟩
      have same : rank v=rank w := le_antisymm le (eq ▸ ih.1)
      rw [ih.2 (eq.trans same.symm)]
      unfold bit
      rw [flip,sgn same]
      exact (by decide : ∀ a b c : Bool, (a ^^ b)=((a ^^ c) ^^ (b ^^ c))) _ _ _
  rintro ⟨j,h⟩
  have clash := (path h).2 rfl
  cases hbit : (C j).2 <;> simp [bit,hbit] at clash

local instance {n : ℕ} (g : Fin n → Fin n → ℤ) (u v : Fin n × Bool) : Decidable (Lift g u v) := by
  unfold Lift; infer_instance

private def pred {n : ℕ} (g : Fin n → Fin n → ℤ) (x : Fin n) (b : Bool) :=
  Finset.univ.filter fun a : Fin n =>
    FiniteReachabilityScan.check (fun u v => decide (Lift g u v)) (a,false) (x,b)

private theorem mem_pred {n : ℕ} (g : Fin n → Fin n → ℤ) (a x : Fin n) (b : Bool) :
    a∈pred g x b ↔ Relation.ReflTransGen (Lift g) (a,false) (x,b) := by
  simp [pred,FiniteReachabilityScan.check_iff]

private def key {n : ℕ} (s : Finset (Fin n)) := List.ofFn fun i => decide (i∈s)

private theorem key_inj {n : ℕ} : Function.Injective (key (n:=n)) := by
  intro s t eq
  have f := List.ofFn_injective eq
  ext i
  exact decide_eq_decide.mp (congrFun f i)

private def label {n : ℕ} (a b : Finset (Fin n)) : Fin (2*n+1) × Bool :=
  (⟨a.card+b.card,by have ha := a.card_le_univ; have hb := b.card_le_univ
                     simp only [Fintype.card_fin] at ha hb; omega⟩,decide (key a < key b))

/-- Count predecessors in both parity copies. Equal sums along an edge force equal predecessor sets after transporting parity. -/
def certificate {n : ℕ} (g : Fin n → Fin n → ℤ) : Labels n :=
  let states := Vector.ofFn (n:=n) fun a => FiniteReachabilityScan.rounds (fun u v => decide (Lift g u v))
    (a,false) (Fintype.card (Fin n × Bool))
  let entries := Vector.ofFn (n:=n) fun x =>
    let incoming (b : Bool) := Finset.univ.filter fun a : Fin n => (x,b) ∈ states[a.val]
    label (incoming false) (incoming true)
  fun x => entries[x.val]

private theorem certificate_at {n : ℕ} (g : Fin n → Fin n → ℤ) (x : Fin n) :
    certificate g x=label (pred g x false) (pred g x true) := by
  simp [certificate,pred,FiniteReachabilityScan.check]

theorem complete {n : ℕ} (g : Fin n → Fin n → ℤ)
    (safe : ¬ ∃ j, Relation.ReflTransGen (Lift g) (j,false) (j,true)) : Local g (certificate g) := by
  intro i j edge
  simp only [certificate_at]
  let s := decide (g i j<0)
  have inclusion (b : Bool) : pred g i b ⊆ pred g j (b ^^ s) := by
    intro a h
    exact (mem_pred ..).mpr (((mem_pred ..).mp h).tail (show Lift g (i,b) (j,b ^^ s) from ⟨edge,rfl⟩))
  have distinct : key (pred g i false) ≠ key (pred g i true) := by
    intro eq
    have mem := (mem_pred g i i false).mpr Relation.ReflTransGen.refl
    rw [key_inj eq] at mem
    exact safe ⟨i,(mem_pred ..).mp mem⟩
  have pair {A B C D : Finset (Fin n)} (ac : A ⊆ C) (bd : B ⊆ D) :
      A.card+B.card ≤ C.card+D.card ∧
      (A.card+B.card=C.card+D.card → A=C ∧ B=D) := by
    have ha := Finset.card_le_card ac
    have hb := Finset.card_le_card bd
    exact ⟨by omega,fun e => ⟨Finset.eq_of_subset_of_card_le ac (by omega),
      Finset.eq_of_subset_of_card_le bd (by omega)⟩⟩
  change _ ∧ (_ → _ = (_ ^^ s))
  cases h : s with
  | false =>
    have a : pred g i false ⊆ pred g j false := by simpa [h] using inclusion false
    have b : pred g i true ⊆ pred g j true := by simpa [h] using inclusion true
    obtain ⟨le,eq⟩ := pair a b
    refine ⟨le,fun same => ?_⟩
    obtain ⟨ha,hb⟩ := eq (congrArg Fin.val same)
    simp [label,ha,hb]
  | true =>
    have a : pred g i false ⊆ pred g j true := by simpa [h] using inclusion false
    have b : pred g i true ⊆ pred g j false := by simpa [h] using inclusion true
    obtain ⟨le,eq⟩ := pair a b
    have commute := Nat.add_comm (pred g j false).card (pred g j true).card
    refine ⟨le.trans_eq commute.symm,fun same => ?_⟩
    obtain ⟨ha,hb⟩ := eq ((congrArg Fin.val same).trans commute)
    have flip : decide (key (pred g i true)<key (pred g i false)) =
        !(decide (key (pred g i false)<key (pred g i true))) := by
      rcases lt_or_gt_of_ne distinct with hlt|hlt <;> simp [hlt,hlt.not_gt]
    simpa [label,←ha,←hb] using flip

end D5.S3.Geometry.AngularReadouts.SignedRankCertificate
