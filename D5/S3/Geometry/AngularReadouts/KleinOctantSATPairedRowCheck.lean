/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedRowCheck
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedRowCheck
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The indexed pairing predicate is equivalent to three row-count scans per face, including duplicate rows and repeated corners; combine it with the existing raw axis certificate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedRowCheck
open Complexity KleinOctantSATSharedAxisFaces
open KleinOctantSATAxisClosedEdges (Paired Contains)
open KleinOctantSATAxisTableWords (Table file parse parse_iff verify)
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

def hit (r : Face V) (x : V) := decide (r 0=x) || decide (r 1=x) || decide (r 2=x)
def both (r : Face V) (x y : V) := hit r x && hit r y

theorem hit_iff (r : Face V) (x : V) : hit r x=true ↔ ∃ j,r j=x := by
  simp only [hit,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨j,h⟩
    fin_cases j <;> tauto

theorem both_iff (r : Face V) (x y : V) : both r x y=true ↔ Contains r x y := by
  simp only [both,Bool.and_eq_true,hit_iff,Contains]

def count (rows : List (Face V)) (x y : V) := rows.countP (fun r => both r x y)

private theorem count_card {n : ℕ} (rs : Fin n → Face V) (x y : V) :
    count (List.ofFn rs) x y=(Finset.univ.filter (fun s => Contains (rs s) x y)).card := by
  rw [count,List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter]
  rw [Fin.univ_def]
  change _=((List.finRange n).filter (fun s => decide (Contains (rs s) x y))).length
  congr 2

private theorem twice_iff {n : ℕ} (rs : Fin n → Face V) (s : Fin n) (i j : Fin 3) :
    count (List.ofFn rs) (rs s i) (rs s j)=2 ↔ ∃! t, t≠s ∧ Contains (rs t) (rs s i) (rs s j) := by
  let P (t : Fin n) := Contains (rs t) (rs s i) (rs s j)
  let all := Finset.univ.filter P
  have hs : s∈all := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨i,rfl⟩,⟨j,rfl⟩⟩
  have erase : Finset.univ.filter (fun t => t≠s ∧ P t)=all.erase s := by ext t; simp [all]
  rw [count_card,Fintype.existsUnique_iff_card_one]
  change all.card=2 ↔ (Finset.univ.filter (fun t => t≠s ∧ P t)).card=1
  rw [erase,Finset.card_erase_of_mem hs]
  have := Finset.card_pos.mpr ⟨s,hs⟩
  omega

def rowOK (rows : List (Face V)) (r : Face V) :=
  decide (count rows (r 0) (r 1)=2) && decide (count rows (r 1) (r 2)=2) && decide (count rows (r 2) (r 0)=2)

def check (T : Table 3) := let rows := List.ofFn T.atIndex; rows.all (rowOK rows)

private theorem count_flip (rows : List (Face V)) (x y : V) : count rows x y=count rows y x := by
  simp only [count,both,Bool.and_comm (hit _ x)]

theorem check_iff (T : Table 3) : check T=true ↔ Paired T.atIndex := by
  simp only [check,List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
    rowOK,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h s i j ne
    apply (twice_iff _ s i j).mp
    obtain ⟨⟨a,b⟩,c⟩ := h s
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | assumption
      | rw [count_flip]; assumption
  · intro h s
    exact ⟨⟨(twice_iff ..).mpr (h s 0 1 (by decide)),(twice_iff ..).mpr (h s 1 2 (by decide))⟩,
      (twice_iff ..).mpr (h s 2 0 (by decide))⟩

def verifier (w cs : Word) := verify w cs && (parse 3 w).any check

theorem certificate_iff (w : Word) : KleinOctantSATBipyramidHardness.PairedLanguage w ↔ ∃ cs, verifier w cs=true := by
  constructor
  · rintro ⟨face,T,parsed,paired⟩
    obtain ⟨cs,ok⟩ := (KleinOctantSATAxisFaceNP.witness_iff w).mp face
    exact ⟨cs,by simp [verifier,ok,parsed,(check_iff T).mpr paired]⟩
  · rintro ⟨cs,h⟩
    obtain ⟨ok,extra⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨(KleinOctantSATAxisFaceNP.witness_iff w).mpr ⟨cs,ok⟩,?_⟩
    cases hp : parse 3 w with
    | none => simp [hp] at extra
    | some T => exact ⟨T,rfl,(check_iff T).mp (by simpa [hp] using extra)⟩

theorem cert_length {w cs : Word} (h : verifier w cs=true) : cs.length≤2*w.length :=
  KleinOctantSATAxisTableWords.accepted_length (Bool.and_eq_true_iff.mp h).1

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedRowCheck
