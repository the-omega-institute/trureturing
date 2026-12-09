/- GID: D5/S3/Geometry/AngularReadouts/SlabRookPathReadback
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookPathReadback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The window equations, role bits and endpoint masks on a decoded tape characterize exactly one legal rook grid and its permutation. -/
import D5.S3.Geometry.AngularReadouts.SlabRookWindowWiring

namespace D5.S3.Geometry.AngularReadouts.SlabRookPathReadback
open SlabRookWindowWiring SlabRookTransitions SlabIncidenceTile SlabRookIncidences
set_option autoImplicit false

theorem scan_edges {n : ℕ} (b : Bool) (f : Fin (n+1) → Fin 3) :
    scan b f ↔ bitAt 0 (f 0)=b ∧
    (∀ j : Fin n, bitAt 2 (f j.castSucc)=bitAt 0 (f j.succ)) ∧
    bitAt 2 (f (Fin.last n))=true := by
  induction n generalizing b with
  | zero => simp [scan,Fin.last]
  | succ n ih =>
    rw [scan,ih,Fin.forall_fin_succ]
    change (_ ∧ bitAt 0 (f 1)=bitAt 2 (f 0) ∧ _ ∧ _) ↔ _
    simp only [and_assoc]
    rw [eq_comm (a:=bitAt 0 (f 1)) (b:=bitAt 2 (f 0))]
    rfl
/-- Each line is indexed by its own line number and then by distance along it. -/
def row {k : ℕ} (vs : List Symbol) (i j : Fin k) (a : Fin 3) := atSite vs k i j 0 a
def col {k : ℕ} (vs : List Symbol) (i j : Fin k) (a : Fin 3) := atSite vs k j i 1 a

def roles (vs : List Symbol) (k : ℕ) := ∀ (i j : Fin k) (a : Fin 3),
  (row vs i j a).1=bitAt a (row vs i j a).2 ∧ (col vs i j a).1=bitAt a (col vs i j a).2

def ends (vs : List Symbol) : ℕ → Prop
  | 0 => True
  | n+1 => ∀ i : Fin (n+1),
    (row vs i 0 0).1=false ∧ (row vs i (Fin.last n) 2).1=true ∧
    (col vs i 0 0).1=false ∧ (col vs i (Fin.last n) 2).1=true

def aligned {k : ℕ} (vs : List Symbol) (g : Grid k) := ∀ (i j : Fin k) (a : Fin 3),
  row vs i j a=(bitAt a (g.1 i j),g.1 i j) ∧ col vs i j a=(bitAt a (g.2 i j),g.2 i j)

def grid (vs : List Symbol) (k : ℕ) : Grid k :=
  (fun i j => (row vs i j 0).2,fun i j => (col vs i j 0).2)

private theorem decode {vs : List Symbol} {k : ℕ} (bits : roles vs k)
    (cells : ∀ i < k, ∀ j < k, cellOK vs k i j) : aligned vs (grid vs k) := by
  intro i j a
  have same (f : Fin 3 → Symbol) (h : (f 0).2=(f 1).2) (p : (f 1).2=(f 2).2) :
      (f a).2=(f 0).2 := by fin_cases a <;> first | rfl | exact h.symm | exact (h.trans p).symm
  have rc := cells i i.isLt j j.isLt
  have cc := cells j j.isLt i i.isLt
  have r := same (row vs i j) rc.1 rc.2.1
  have c := same (col vs i j) cc.2.2.1 cc.2.2.2.1
  exact ⟨Prod.ext ((bits i j a).1.trans (congrArg (bitAt a) r)) r,
    Prod.ext ((bits i j a).2.trans (congrArg (bitAt a) c)) c⟩

private theorem grid_eq {vs : List Symbol} {k : ℕ} {g : Grid k} (h : aligned vs g) : grid vs k=g :=
  Prod.ext (funext fun i => funext fun j => congrArg Prod.snd (h i j 0).1)
    (funext fun i => funext fun j => congrArg Prod.snd (h i j 0).2)

private theorem hit_iff (x y : Fin 3) : bitAt 1 x=bitAt 1 y ↔ (x=1 ↔ y=1) := by
  exact (by decide : ∀ x y : Fin 3, bitAt 1 x=bitAt 1 y ↔ (x=1 ↔ y=1)) x y

theorem path_iff {vs : List Symbol} {k : ℕ} {g : Grid k} (align : aligned vs g) :
    wired vs k ∧ ends vs k ↔ Legal g := by
  have cell (i j : Fin k) : cellOK vs k i j ↔ (g.1 i j=1 ↔ g.2 j i=1) := by
    change ((row vs i j 0).2=(row vs i j 1).2 ∧ (row vs i j 1).2=(row vs i j 2).2 ∧
      (col vs j i 0).2=(col vs j i 1).2 ∧ (col vs j i 1).2=(col vs j i 2).2 ∧
      (row vs i j 1).1=(col vs j i 1).1) ↔ _
    simp only [(align i j 0).1,(align i j 1).1,(align i j 2).1,
      (align j i 0).2,(align j i 1).2,(align j i 2).2,true_and,hit_iff]
  cases k with
  | zero => simp [wired,ends,Legal]
  | succ n =>
    have cut (i : Fin (n+1)) (j : Fin n) :
        ((row vs i j.castSucc 2).1=(row vs i j.succ 0).1 ∧
         (col vs i j.castSucc 2).1=(col vs i j.succ 0).1) ↔
        (bitAt 2 (g.1 i j.castSucc)=bitAt 0 (g.1 i j.succ) ∧
         bitAt 2 (g.2 i j.castSucc)=bitAt 0 (g.2 i j.succ)) := by
      rw [(align i j.castSucc 2).1,(align i j.succ 0).1,(align i j.castSucc 2).2,(align i j.succ 0).2]
    constructor
    · rintro ⟨⟨cells,links⟩,lasts⟩
      have link (i : Fin (n+1)) (j : Fin n) := (cut i j).mp (links i i.isLt j j.isLt)
      have last (i : Fin (n+1)) := lasts i
      simp only [(align _ _ _).1,(align _ _ _).2] at last
      exact ⟨fun i => (scan_edges ..).mpr ⟨(last i).1,fun j => (link i j).1,(last i).2.1⟩,
        fun i => (scan_edges ..).mpr ⟨(last i).2.2.1,fun j => (link i j).2,(last i).2.2.2⟩,
        fun i j => (cell i j).mp (cells i i.isLt j j.isLt)⟩
    · rintro ⟨rows,cols,tie⟩
      have r (i : Fin (n+1)) := (scan_edges ..).mp (rows i)
      have c (i : Fin (n+1)) := (scan_edges ..).mp (cols i)
      refine ⟨⟨fun i hi j hj => (cell ⟨i,hi⟩ ⟨j,hj⟩).mpr (tie ..),fun i hi j hj => ?_⟩,fun i => ?_⟩
      · exact (cut ⟨i,hi⟩ ⟨j,hj⟩).mpr ⟨(r ⟨i,hi⟩).2.1 ⟨j,hj⟩,(c ⟨i,hi⟩).2.1 ⟨j,hj⟩⟩
      · simp only [(align _ _ _).1,(align _ _ _).2]
        exact ⟨(r i).1,(r i).2.2,(c i).1,(c i).2.2⟩

theorem grid_readback (vs : List Symbol) (k : ℕ) (len : vs.length=6*(k*k)) :
    SlotCompletion.tests (tape vs) (windows k) ∧ roles vs k ∧ ends vs k ↔
      ∃! g : Grid k, Legal g ∧ aligned vs g := by
  rw [window_iff vs k len]
  constructor
  · rintro ⟨w,b,e⟩
    have a := decode b w.1
    exact ⟨grid vs k,⟨(path_iff a).mp ⟨w,e⟩,a⟩,fun _ h => (grid_eq h.2).symm⟩
  · rintro ⟨g,⟨l,a⟩,_⟩
    obtain ⟨w,e⟩ := (path_iff a).mpr l
    exact ⟨w,fun i j r => by rw [(a i j r).1,(a i j r).2]; exact ⟨rfl,rfl⟩,e⟩

theorem perm_readback (vs : List Symbol) (k : ℕ) (len : vs.length=6*(k*k)) :
    SlotCompletion.tests (tape vs) (windows k) ∧ roles vs k ∧ ends vs k ↔
      ∃! σ : Equiv.Perm (Fin k), aligned vs (ofPerm σ) := by
  rw [grid_readback vs k len]
  constructor
  · rintro ⟨g,⟨l,a⟩,unique⟩
    let p := (completion k).symm ⟨g,l⟩
    have eq : ofPerm p=g := congrArg Subtype.val ((completion k).apply_symm_apply ⟨g,l⟩)
    refine ⟨p,by change aligned vs (ofPerm p); rwa [eq],fun q hq => (completion k).injective (Subtype.ext ?_)⟩
    exact (unique _ ⟨legal_perm q,hq⟩).trans eq.symm
  · rintro ⟨p,h,_⟩
    exact ⟨ofPerm p,⟨legal_perm p,h⟩,fun g hg => (grid_eq hg.2).symm.trans (grid_eq h)⟩

end D5.S3.Geometry.AngularReadouts.SlabRookPathReadback
