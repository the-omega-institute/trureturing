/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic.deng_yu_cube; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.certificate
   digest: The certificate covers every normalized weighting of the cube modulo 13. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk000
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk001
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk002
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk003
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk004
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk005
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk006
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk007
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk008
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk009
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk010
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk011
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk012
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk013
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk014
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk015
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk016
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk017
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk018
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk019
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk020
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk021
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk022
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk023
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk024
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk025
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk026
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk027
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk028
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk029
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk030
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk031
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk032
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk033
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk034
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk035
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk036
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk037
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk038
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk039
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk040
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk041
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk042
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk043
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk044
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk045
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk046
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk047
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk048
import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Chunk049

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal

set_option maxRecDepth 8192

def certificate : CheckedChunk 0 (CubeBitset.full 28561) :=
    Chunk000.checked |>.append
    Chunk001.checked |>.append
    Chunk002.checked |>.append
    Chunk003.checked |>.append
    Chunk004.checked |>.append
    Chunk005.checked |>.append
    Chunk006.checked |>.append
    Chunk007.checked |>.append
    Chunk008.checked |>.append
    Chunk009.checked |>.append
    Chunk010.checked |>.append
    Chunk011.checked |>.append
    Chunk012.checked |>.append
    Chunk013.checked |>.append
    Chunk014.checked |>.append
    Chunk015.checked |>.append
    Chunk016.checked |>.append
    Chunk017.checked |>.append
    Chunk018.checked |>.append
    Chunk019.checked |>.append
    Chunk020.checked |>.append
    Chunk021.checked |>.append
    Chunk022.checked |>.append
    Chunk023.checked |>.append
    Chunk024.checked |>.append
    Chunk025.checked |>.append
    Chunk026.checked |>.append
    Chunk027.checked |>.append
    Chunk028.checked |>.append
    Chunk029.checked |>.append
    Chunk030.checked |>.append
    Chunk031.checked |>.append
    Chunk032.checked |>.append
    Chunk033.checked |>.append
    Chunk034.checked |>.append
    Chunk035.checked |>.append
    Chunk036.checked |>.append
    Chunk037.checked |>.append
    Chunk038.checked |>.append
    Chunk039.checked |>.append
    Chunk040.checked |>.append
    Chunk041.checked |>.append
    Chunk042.checked |>.append
    Chunk043.checked |>.append
    Chunk044.checked |>.append
    Chunk045.checked |>.append
    Chunk046.checked |>.append
    Chunk047.checked |>.append
    Chunk048.checked |>.append
    Chunk049.checked

private def representatives : List OrbitPrefix :=
  certificate.entries.map Prod.fst

private theorem representatives_checked :
    partitionScan representatives 0 = some (CubeBitset.full 28561) :=
  certificate.step

private theorem all_groups_checked : GroupsChecked representatives :=
  certificate.coverage

/-- Every normalized cube weighting admits a bijective labeling whose scores separate modulo 13. -/
theorem modular_cover : ∀ r : Fin 8 → Fin 13, r 0 = 0 →
    ∃ l : Fin 12 → ℕ, (Function.Injective l ∧ ∀ e, 1 ≤ l e ∧ l e ≤ 12) ∧
      (∀ k : ℕ, 1 ≤ k ∧ k ≤ 12 → ∃ e, l e = k) ∧
      Function.Injective (fun v => r v + Fin.ofNat 13 (incidentSum l v)) := by
  intro r hr
  obtain ⟨p, hp, horbit⟩ := partition_cover representatives_checked (readPrefix r)
  exact solves_of_prefixOrbit hr horbit (all_groups_checked p hp)

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal
