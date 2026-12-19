using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class RankThreeMetricFiberDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determinant roots on the prescribed intensity line",
        H("Determinant roots on the prescribed intensity line"), Blocks(
            Describe.Lean(DescribeId.Create("rank-three-metric-fiber"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.exact_rank_three_metric_fiber"),
                H("The actual intensity line has zero, one, or two positive determinant roots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The theorem takes a normalized chart with the first diagonal fixed to one and a supplied intensity-preserving affine line with nonzero direction. A supplied source ray with nonzero second coordinate forces the off-diagonal direction to be nonzero. The determinant is then a strictly concave quadratic with an explicit center and maximum. The known positive determinant cuts this line in zero, one or two explicitly located metrics. At each root the matrix is positive on every nonzero spinor, and all original intensities remain fixed. Each point has normalized first diagonal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exhaustive-metric-fiber"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.fullMetricFiberEquiv"),
                H("An exhaustive intensity parametrization gives the full determinant fiber"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If every solution to the prescribed intensity equations lies on the supplied line, the affine map from its determinant roots is a bijection to the full intensity-and-determinant fiber with normalized first diagonal."))), DescribeRole.Definition),
            new DocumentBlock.Section(H("Normalizing a unit anchor"), Blocks(
                Paragraph(Text(
                    "Let a, b, c, d be real, with a² + b² + c² + d² = 1, and write the supplied anchor as the column (α, β) with α = a + ib and β = c + id. "
                    + "Wenlin Zhang (AlyciaBHZ) uses the matrix U with first row (conj α, conj β) and second row (−β, α). "
                    + "The public Lean declaration `RTRankThreeMetricFiber.physical_unitary_anchor` is on the #41954 source branch. "
                    + "[Authored proof](https://github.com/the-omega-institute/trureturing/blob/cf976fac385d2c7b2a5d05b94d32188acf05f212/D5/S3/Quantum/Recovery/ProjectiveTwist/RankThreeMetricFiber.lean#L159-L174)")),
                Paragraph(Text(
                    "On the anchor, the first output has real part a·a + b·b + c·c + d·d = 1 and imaginary part a·b − b·a + c·d − d·c = 0. "
                    + "The second output has real part −c·a + d·b + a·c − b·d = 0 and imaginary part −c·b − d·a + a·d + b·c = 0. "
                    + "Thus U sends (α, β) to (1, 0). The determinant is conj α · α + conj β · β = |α|² + |β|². "
                    + "Its real part is a·a + b·b − (−c·c − d·d) = 1, and its imaginary part vanishes by the same cancellation as in the first output. "
                    + "[Pinned Mathlib determinant formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L808-L817)")),
                Paragraph(Text(
                    "For every real p, q, r, s, U sends the unnormalized input column (p + iq, r + is) to (x₁ + iy₁, x₂ + iy₂). "
                    + "The four coordinates are x₁ = a·p + b·q + c·r + d·s, y₁ = a·q − b·p + c·s − d·r, "
                    + "x₂ = −c·p + d·q + a·r − b·s, and y₂ = −c·q − d·p + a·s + b·r. "
                    + "Expanding gives x₁² + y₁² + x₂² + y₂² = (p² + q² + r² + s²)(a² + b² + c² + d²) = p² + q² + r² + s². "
                    + "The final equality uses only the unit-anchor assumption. If α = 0, then |β| = 1 and U is antidiagonal. "
                    + "If β = 0, then |α| = 1 and U is diagonal. Both cases obey the same identities.")),
                Paragraph(Text(
                    "The certificate supplies a spinor change of coordinates for a supplied unit anchor. "
                    + "The classification delivered in #45646 applies to a supplied line in the normalized chart. "
                    + "Identifying the full fiber still requires the exhaustive-line hypothesis `hspan`. "
                    + "Extracting a consistent exhaustive rank-three intensity line from raw rank and chordal data, transporting a raw Hermitian family and its rays into the normalized chart, "
                    + "transporting determinant targets and orientation-sensitive readouts, and the metric theorem's typed audit remain open. "
                    + "[Delivered classification](https://github.com/the-omega-institute/trureturing/pull/45646) "
                    + "· [Original registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7535212684) "
                    + "· [Application registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7875491335)")))))));
}
