/- GID: D5/S3/Observer/Conditioning/MajorityCubeShortPaths
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/MajorityCubeShortPaths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local agreement within three bit changes forces one label on any strict majority of six-bit addresses, and two changes can fail on 43 addresses. -/
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace D5.S3.Observer.Conditioning.MajorityCubeShortPaths

abbrev Word := BitVec 6

private instance : Fintype Word :=
  Fintype.ofEquiv (Fin 64) ⟨fun i => (BitVec.ofFin i : Word), fun x => x.toFin, fun _ => rfl, fun x => by cases x; rfl⟩

/-- The complete six-gate address menu. -/
def allPorts : Finset Word := Finset.univ

private def weight (x : Word) := ((List.range 6).filter x.getLsbD).length

/-- Number of unequal bit positions in two six-bit addresses. -/
def hamming (x y : Word) := weight (x ^^^ y)

/-- Retained addresses and the integer label assigned at each port. -/
structure Observation where
  retained : Finset Word
  label : Word → ℤ

/-- Number of distinct labels on retained ports. -/
def observed (p : Observation) := (p.retained.image p.label).card

/-- Agreement of labels on retained pairs separated by at most r bit changes. -/
def compatible (r : ℕ) (p : Observation) : Prop :=
  ∀ x ∈ p.retained, ∀ y ∈ p.retained, hamming x y ≤ r → p.label x = p.label y

private def opposite (x : Word) := 63 ^^^ x

private theorem fullSize : Fintype.card Word = 64 := by decide

private theorem antipodes (s : Finset Word) (many : 32 < s.card) :
    ∃ a ∈ s, opposite a ∈ s := by
  by_contra! none
  have dis : Disjoint s (s.image opposite) := by
    apply Finset.disjoint_left.mpr
    intro y hy hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    exact none a ha hy
  have inj : Function.Injective opposite := by
    intro a b eq
    exact (BitVec.xor_right_inj _).mp eq
  have bound := Finset.card_le_univ (s ∪ s.image opposite)
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj,fullSize] at bound
  omega

private def routes : Finset Word := Finset.univ.filter fun u =>
  weight u=3 ∨ (weight u=2 ∧ u &&& u.rotateLeft 3 = 0)

private def lastPort (u : Word) := if weight u=3 then u else ~~~(u.rotateLeft 3)

private theorem routeSize : routes.card=32 := by decide +kernel

private theorem routeSteps : ∀ u ∈ routes,
    hamming 0 u ≤ 3 ∧ hamming u (lastPort u) ≤ 3 ∧ hamming (lastPort u) 63 ≤ 3 := by
  decide +kernel

private theorem routeDisjoint : ∀ u ∈ routes, ∀ v ∈ routes,
    (u=v ∨ u=lastPort v ∨ lastPort u=v ∨ lastPort u=lastPort v) → u=v := by
  decide +kernel

private theorem moved (x y a : Word) : hamming (x ^^^ a) (y ^^^ a) = hamming x y := by
  have eq : (x ^^^ a) ^^^ (y ^^^ a)=(x ^^^ y) ^^^ (a ^^^ a) := by ac_rfl
  simp [hamming,eq]

private theorem bridge (p : Observation) (many : 32 < p.retained.card) (a : Word) :
    ∃ u ∈ routes, u ^^^ a ∈ p.retained ∧ lastPort u ^^^ a ∈ p.retained := by
  classical
  by_contra! none
  let missed := fun u => if u ^^^ a ∈ p.retained then lastPort u ^^^ a else u ^^^ a
  have misses : routes.image missed ⊆ p.retainedᶜ := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    by_cases h : u ^^^ a ∈ p.retained <;> simp [missed,h,none u hu]
  have inj : Set.InjOn missed (routes : Set Word) := by
    intro u hu v hv eq
    apply routeDisjoint u hu v hv
    dsimp [missed] at eq
    split_ifs at eq with h k k
    · exact Or.inr (Or.inr (Or.inr ((BitVec.xor_left_inj _).mp eq)))
    · exact Or.inr (Or.inr (Or.inl ((BitVec.xor_left_inj _).mp eq)))
    · exact Or.inr (Or.inl ((BitVec.xor_left_inj _).mp eq))
    · exact Or.inl ((BitVec.xor_left_inj _).mp eq)
  have count := Finset.card_le_card misses
  rw [Finset.card_image_of_injOn inj,routeSize,Finset.card_compl,fullSize] at count
  omega

private theorem nearest (x : Word) : hamming x 0 ≤ 3 ∨ hamming x 63 ≤ 3 := by
  revert x
  decide +kernel

private theorem global (p : Observation) (many : 32 < p.retained.card) (close : compatible 3 p) :
    observed p = 1 := by
  obtain ⟨a,ha,hb⟩ := antipodes p.retained many
  obtain ⟨u,hu,hfirst,hlast⟩ := bridge p many a
  obtain ⟨first,middle,final⟩ := routeSteps u hu
  have endpoints : p.label a=p.label (opposite a) := by
    calc
      p.label a = p.label (u ^^^ a) := close _ ha _ hfirst (by simpa using (moved 0 u a).le.trans first)
      _ = p.label (lastPort u ^^^ a) := close _ hfirst _ hlast ((moved _ _ _).le.trans middle)
      _ = p.label (opposite a) := close _ hlast _ hb ((moved _ _ _).le.trans final)
  have only (x : Word) (hx : x∈p.retained) : p.label x=p.label a := by
    rcases nearest (x ^^^ a) with left|right
    · apply close _ hx _ ha
      simpa [BitVec.xor_assoc] using (moved (x ^^^ a) 0 a).le.trans left
    · apply Eq.trans _ endpoints.symm
      apply close _ hx _ hb
      simpa [opposite,BitVec.xor_assoc] using (moved (x ^^^ a) 63 a).le.trans right
  have menu : p.retained.image p.label={p.label a} := by
    ext v
    simp only [Finset.mem_image,Finset.mem_singleton]
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ only y hy,fun e => ⟨a,ha,e.symm⟩⟩
  simp [observed,menu]

private def isolated : Observation where
  retained := Finset.univ.filter fun x => x=0 ∨ 3≤weight x
  label x := if x=0 then 1 else 0

/-- A strict majority carrying locally constant integer readings on three-bit steps has
one distinct retained reading. At distance two, 43 retained ports can carry two readings. -/
theorem majority_label_count (p : Observation) (many : 32 < p.retained.card) (close : compatible 3 p) :
    observed p = 1 ∧ ∃ q : Observation, q.retained.card=43 ∧ compatible 2 q ∧ observed q=2 := by
  refine ⟨global p many close,isolated,?_,?_,?_⟩
  · decide +kernel
  · unfold compatible
    decide +kernel
  · decide +kernel

end D5.S3.Observer.Conditioning.MajorityCubeShortPaths
