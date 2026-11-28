/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/P48qRootlessness
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Nebe catalogue P48q lattice has no norm-two vectors. -/

import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qGramPositivity
import D5.S3.VertexAlgebra.Lattice.Orbifold.P48qSyndromeFrame
import D5.S3.VertexAlgebra.LatticeHalfFockChargedMonodromy
import D5.S3.VertexAlgebra.LatticeFiniteNegativeGeneration
import D5.S3.VertexAlgebra.Lattice.Orbifold.ShortTernarySyndrome

/-!
A norm-two vector for the catalogue Gram would force a collision between
short ternary syndromes. The first three selected trits partition the
enumeration into 27 buckets, each checked by exact radix partition.
-/

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.P48qRootlessness

open LatticeGeneratingFieldLocality (Charge bilinear)
open P48qGramCertificate (nebeLatticeData)
open P48qSyndromeFrame (p48qPairingFrame rootless_of_short_syndrome)
open ShortTernarySyndrome (wideColumn bucketKeys injective_of_bucket_nodup)

open private radixDistinct_sound from
  D5.S3.VertexAlgebra.Lattice.Orbifold.P48pShortSyndromeCertificate

private def rowIndices : Array (Fin 48) := #[35, 20, 8, 47, 34, 19, 32, 12, 27, 10, 9, 6, 31, 14, 13, 41, 37, 15]

private def row (i : ℕ) : Fin 48 := rowIndices.getD i 0

private def columnData : Array (ℕ × ℕ) := #[
  (2533414666248321, 5066619543883842), (4507999842636418, 2260597016699969),
  (563106891960457, 281553647706194), (4821445729587274, 2885816578220177),
  (4794027748631698, 2819226364547657), (2537821164282002, 5075432948895817),
  (5102972130562641, 2604264464065674), (598273127646282, 351914757784209),
  (4785761815893001, 2815918032298514), (2533344751685706, 5066689453039761),
  (5067668589908112, 2533834499825736), (2885258265493642, 4820329054601297),
  (2608189912715849, 5110617323119762), (2533343661400210, 5066687322001481),
  (2542760513052818, 5072117104152649), (563647919203329, 282661478273538),
  (286502370680898, 573001519337601), (4785701955117136, 2816004065628296),
  (2322306150433425, 4538853025383498), (2850072819736722, 4855514500468809),
  (5111159426387986, 2609297070497801), (5017884992594, 10035361026697),
  (2819285420876434, 4793939702060105), (2603645969371721, 5101735198598290),
  (2569087570420816, 5138174737388168), (2533429711508554, 5066627041796753),
  (2534514022715530, 5067169398333521), (2815920297222281, 4785763174846546),
  (2603714703532690, 5101872616576073), (2542760513052809, 5072117104152658),
  (5066688261300306, 2533345942638729), (634489244557450, 317347902820433),
  (2533354398819410, 5066705575613065), (5146815137845385, 2573409381261394),
  (2604814080939152, 5102422506611272), (698221600914, 1186654589001),
  (2858808787346065, 4859998448391242), (147409081418, 88200454801),
  (5106219257733713, 2612587971810442), (4789492246384705, 2823555658031234),
  (5066620615533202, 2533413588309065), (4861011941134994, 2859418785948745),
  (2613550166384776, 5106700179247184), (4539473511587904, 2323338152120448),
  (361276844872841, 603780211057234), (5066637914939530, 2533422064996433),
  (4856682597651089, 2850553990784074), (2543240356041874, 5071637254775369)
]

private def column (j : Fin 48) : ℕ × ℕ := columnData.getD j.val (0, 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem column_eq (j : Fin 48) : column j =
    (wideColumn p48qPairingFrame row 18 (j, 1), wideColumn p48qPairingFrame row 18 (j, 2)) := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem bucket_nodup (bucket : Fin 27) : (bucketKeys column 15 bucket).Nodup := by
  fin_cases bucket <;> apply radixDistinct_sound 29 <;> decide +kernel

/-- Nebe's actual P48q catalogue lattice contains no vector of norm two. -/
theorem p48q_catalogue_rootless (x : Charge nebeLatticeData) :
    bilinear nebeLatticeData x x ≠ 2 :=
  rootless_of_short_syndrome (injective_of_bucket_nodup p48qPairingFrame row column 15
    column_eq bucket_nodup) x

/-- Every nonzero vector has norm at least four. -/
theorem p48q_catalogue_norm_ge_four (x : Charge nebeLatticeData) (hx : x ≠ 0) :
    4 ≤ bilinear nebeLatticeData x x := by
  have hpos := LatticeFiniteNegativeGeneration.norm_positive nebeLatticeData
    P48qGramPositivity.nebeGram_posDef x hx
  have hne := p48q_catalogue_rootless x
  have heven : Even (bilinear nebeLatticeData x x) :=
    LatticeHalfFockChargedMonodromy.norm_even nebeLatticeData x
  obtain ⟨k, hk⟩ := heven
  omega

#print axioms p48q_catalogue_rootless
#print axioms p48q_catalogue_norm_ge_four

end D5.S3.VertexAlgebra.Lattice.Orbifold.P48qRootlessness
