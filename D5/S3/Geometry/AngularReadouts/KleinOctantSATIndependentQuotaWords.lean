/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATIndependentQuotaWords
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATIndependentQuotaWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A total word map takes a unary threshold and an edge table to a quota instance. It rejects malformed source words, has quadratic output length and preserves the existence of a large independent set. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATQuotaWordVerifier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATIndependentQuotaWords
open Complexity KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
open KleinOctantSATPathGraphFiles (target endpoints)
open KleinOctantSATPathIndependentEncoding (Independent)
open KleinOctantSATPathIndependentQuota (size)
open KleinOctantSATQuotaWordVerifier (instanceWord)
set_option autoImplicit false

def source (k : ℕ) (T : Table 2) := SAT.writeNat k ++ file T
def decode (w : Word) : Option (ℕ × Table 2) := do
  let (k,body) ← SAT.readNat w
  let T ← parse 2 body
  return (k,T)
def reduce (w : Word) := ((decode w).map fun p => instanceWord p.2 p.1).getD []
def HasSet (w : Word) := ∃ k T,w=source k T ∧ ∃ a,Independent (endpoints T) a ∧ k ≤ size a
def Accepts (w : Word) := ∃ cs,KleinOctantSATQuotaWordVerifier.verify w cs=true

theorem parse_source (w : Word) (k : ℕ) (T : Table 2) : decode w=some (k,T) ↔ w=source k T := by
  constructor
  · intro h
    cases e : SAT.readNat w with
    | none => simp [decode,e] at h
    | some p =>
      obtain ⟨i,s⟩ := p
      cases g : parse 2 s with
      | none => simp [decode,e,g] at h
      | some U =>
        obtain ⟨rfl,rfl⟩ : i=k ∧ U=T := by simpa [decode,e,g] using h
        rw [SAT.readNat_eq_some e,(parse_iff _ U).mp g]
        rfl
  · rintro rfl
    simp [source,decode,(parse_iff (file T) T).mpr rfl]

theorem reduce_source (k : ℕ) (T : Table 2) : reduce (source k T)=instanceWord T k := by
  simp [reduce,(parse_source _ k T).mpr rfl]

theorem exact_words (w : Word) : HasSet w ↔ Accepts (reduce w) := by
  constructor
  · rintro ⟨k,T,rfl,ok⟩
    rw [reduce_source]
    exact (KleinOctantSATQuotaWordVerifier.reduction T k).mpr ok
  · cases h : decode w with
    | none => simp [reduce,h,Accepts,KleinOctantSATQuotaWordVerifier.verify,KleinOctantSATAxisFileVerifier.header,SAT.readNat]
    | some p =>
      obtain ⟨k,T⟩ := p
      obtain rfl := (parse_source w k T).mp h
      rw [reduce_source]
      exact fun ok => ⟨k,T,rfl,(KleinOctantSATQuotaWordVerifier.reduction T k).mp ok⟩

theorem length_bound (w : Word) : (reduce w).length ≤ 24010*(w.length+1)^2 := by
  cases h : decode w with
  | none => simp [reduce,h]
  | some p =>
    obtain ⟨k,T⟩ := p
    obtain rfl := (parse_source w k T).mp h
    rw [reduce_source]
    let L := (source k T).length
    have len : L=k+1+(file T).length := by simp [L,source,SATBounds.writeNat_length]
    have small := (file_bounds T).1
    have sq := Nat.pow_le_pow_left (show (file T).length+1≤L+1 by omega) 2
    have cap := KleinOctantSATQuotaWordVerifier.instance_length T k
    unfold KleinOctantSATQuotaFileBoundary.offset KleinOctantSATPathGraphFiles.pathCount at cap
    change (instanceWord T k).length ≤ 24010*(L+1)^2
    nlinarith only [small,sq,cap,len,Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le k,Nat.zero_le T.vertices,Nat.zero_le T.rows]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATIndependentQuotaWords
