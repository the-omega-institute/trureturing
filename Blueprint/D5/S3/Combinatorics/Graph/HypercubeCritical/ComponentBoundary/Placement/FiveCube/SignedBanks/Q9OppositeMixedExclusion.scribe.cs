using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks;

internal sealed class Q9OppositeMixedExclusionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedExclusion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed exterior cancellation excludes two mixed banks of opposite transverse parity.",
        H("Two mixed banks have the same transverse parity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-opposite-parity-two-mixed-exclusion"),
                DeclarationHandle.Create(Module + ".no_opposite_mixed"),
                H("A two-bank overlap has one transverse parity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The parity pairing gives a fixed nonzero ratio between the two compressed fields of each colour. When one bank is odd and the other is even, undoing the compression sends one raw field to the other by the signed free involution.")),
                    Paragraph(Text("The involution reverses the Gram pairing. Over the field of three elements every nonzero scalar has square one, so each colour occupies a multiple of three chosen sites across the two banks. The five-axis cross-distance bound makes a mixed bank with two nonsingleton colours have two sites of each colour. Two such banks would give four sites in each colour, forcing the existence of a singleton.")),
                    Paragraph(Text("The signed free involution sends a singleton to its five coordinate neighbours. The five edge contributions at the centre agree in the field of three elements and therefore agree over the reals, because each contribution is a sign. The five neighbours force the centre outside a cubic component, where balance requires a zero signed row. Four transverse edges together can cancel at most four units. This excludes the opposite-parity pair in the five-free-axis branch of Problem 2. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
}
