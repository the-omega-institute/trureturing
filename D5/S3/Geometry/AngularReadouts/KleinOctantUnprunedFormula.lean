/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantUnprunedFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantUnprunedFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Replace each literal occurrence by its own variable and join it to its root with five exact-one clauses. Assignments extend uniquely, and every clause winner has a global parity witness independently of satisfiability. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityLink
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceCopy

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUnprunedFormula
open ExactOneRookBlocks KleinOctantParityClosure
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)
abbrev Occ := KleinOctantOccurrenceCopy.Occ
abbrev index {l m k : ℕ} := @KleinOctantOccurrenceCopy.index l m k
def copyLink : KleinOctantOccurrenceCopy.Link 6 5 :=
  ⟨KleinOctantParityLink.link,3,KleinOctantParityLink.encode,KleinOctantParityLink.endpoints,KleinOctantParityLink.exact⟩
abbrev port (o : Occ m) := KleinOctantOccurrenceCopy.port (k:=6) F o
abbrev formula := KleinOctantOccurrenceCopy.formula F copyLink
abbrev pack (a : Fin v → Bool) (w : Occ m → Fin 7 → Bool) := KleinOctantOccurrenceCopy.pack a w
theorem at_port (a : Fin v → Bool) (w : Occ m → Fin 7 → Bool) (agree : ∀ o, w o 0=a (F o.1 o.2))
    (o : Occ m) (s : Fin 7) : pack a w (port F o s)=w o s :=
  KleinOctantOccurrenceCopy.at_port F a w agree o s
abbrev fill := KleinOctantOccurrenceCopy.fill F copyLink
abbrev root (z : Fin (v+(m*3)*6) → Bool) := KleinOctantOccurrenceCopy.root z
theorem fill_ok (a : Fin v → Bool) (ok : Satisfies F a) : Satisfies (formula F) (fill F a) :=
  KleinOctantOccurrenceCopy.fill_ok F copyLink a ok
theorem read_ok {z : Fin (v+(m*3)*6) → Bool} (ok : Satisfies (formula F) z) :
    Satisfies F (root z) ∧ fill F (root z)=z := KleinOctantOccurrenceCopy.read_ok F copyLink ok
abbrev solutions := KleinOctantOccurrenceCopy.solutions F copyLink

private theorem extend (a : Fin v → Bool) (w : Occ m → Fin 7 → Bool)
    (ag : ∀ o, w o 0=a (F o.1 o.2)) (localParity : ∀ o, KleinOctantParityLink.Parity (w o))
    (main : ∀ c, odd (fun t => w (c,t) 3)) :
    ∀ c, odd (pack a w ∘ formula F c) := by
  intro c
  obtain ⟨i|⟨o,j⟩,rfl⟩ := index.surjective c
  · simpa only [formula,KleinOctantOccurrenceCopy.formula,copyLink,Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def,at_port F a w ag] using main i
  · simpa only [formula,KleinOctantOccurrenceCopy.formula,copyLink,Equiv.symm_apply_apply,Sum.elim_inr,Function.comp_def,at_port F a w ag] using localParity o j

private theorem single_odd (j : Fin 3) : odd (fun i => decide (i=j)) := by revert j; unfold odd; decide +kernel
private theorem value_at (s : Fin 3) (b : Bool) : ∃ j : Fin 3, decide (s=j)=b := by revert s b; decide +kernel

theorem every_winner (c : Fin (m+(m*3)*5)) (j : Fin 3) :
    Supports (formula F) (fun _ _ => True) ∅ c j := by
  classical
  obtain ⟨k|⟨o,h⟩,rfl⟩ := index.surjective c
  · choose w hw using fun (_ : Occ m) (b : Bool) => KleinOctantParityLink.extend_pair false b
    let table (p : Occ m) := w p (decide (p.2=j))
    have ag (p : Occ m) : table p 0=false := (hw p _).2.1
    have bit (p : Occ m) : table p 3=decide (p.2=j) := (hw p _).2.2
    refine ⟨pack (fun _ => false) table,⟨extend F _ table ag (fun p => (hw p _).1)
      (fun i => by simpa only [bit] using single_odd j),by simp,by simp⟩,?_⟩
    intro t
    simp only [formula,KleinOctantOccurrenceCopy.formula,copyLink,Equiv.symm_apply_apply,Sum.elim_inl,at_port F (fun _ => false) table ag,bit]
  · obtain ⟨chosen,valid,wins⟩ := KleinOctantParityLink.extend_winner h j
    obtain ⟨s,hs⟩ := value_at o.2 (chosen 3)
    choose w hw using fun (b : Bool) => KleinOctantParityLink.extend_pair (chosen 0) b
    let table (p : Occ m) := if p=o then chosen else w (decide (p.2=s))
    have ag (p : Occ m) : table p 0=chosen 0 := by
      by_cases eq : p=o <;> simp [table,eq,(hw _).2.1]
    have bit (p : Occ m) : table p 3=decide (p.2=s) := by
      by_cases eq : p=o
      · simpa [table,eq] using hs.symm
      · simpa [table,eq] using (hw (decide (p.2=s))).2.2
    have parity (p : Occ m) : KleinOctantParityLink.Parity (table p) := by
      by_cases eq : p=o <;> simp [table,eq,valid,(hw _).1]
    refine ⟨pack (fun _ => chosen 0) table,⟨extend F _ table ag parity
      (fun i => by simpa only [bit] using single_odd s),by simp,by simp⟩,?_⟩
    intro t
    simp only [formula,KleinOctantOccurrenceCopy.formula,copyLink,Equiv.symm_apply_apply,Sum.elim_inr,at_port F (fun _ => chosen 0) table ag]
    simpa [table] using wins t

theorem unpruned : closed (formula F) (fun _ _ => True)=∅ := by
  have fix : step (formula F) (fun _ _ => True) ∅=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases (mem_step ..).mp hx with old|⟨c,j,_,no⟩
    · exact Finset.notMem_empty _ old
    · exact no (every_winner F c j)
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => Finset.notMem_empty x (least _ _ fix _ hx))

end D5.S3.Geometry.AngularReadouts.KleinOctantUnprunedFormula
