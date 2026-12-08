using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class FiniteDilationRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite compressed-power histories have an additive rank bound from their orthogonal innovations.",
        H("Finite dilation dimension"), Blocks(
            Describe.Lean(DescribeId.Create("compressed-radiation-record-budget"),
                DeclarationHandle.Create("D5/S3/HilbertOperators/FiniteDilationRank.radiation_record_budget"),
                H("Rank budget for compressed powers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let K be a complex d-by-d matrix, and let V(i), for i from zero through m, have n rows and d columns. The compressed-power hypothesis is V(i)* V(j) = K^(j-i) whenever i is at most j. This includes V(i)* V(i) = I. Under this hypothesis the available dimension n is at least d + m rank(I - K* K). Degenerate dimensions and rank-deficient defects are allowed.")),
                    Paragraph(Text("Start with V(0). At each further step subtract the preceding column map composed with K from the next column map. The compressed-power identities make each resulting innovation orthogonal to every earlier column map. Its Gram matrix is I - K* K. The original column map and all innovation ranges therefore form a direct sum. Injectivity of the sum of their range inclusions and equality of the rank of each map with the rank of its Gram yield the bound.")),
                    Paragraph(Text("For a fixed unitary U preserving the one-excitation sector, take V(i) = U^i V(0) for an isometric source embedding V(0). Measured compression of all powers up through m supplies the hypothesis. With three source states, two steps, and full-rank defect, at least nine dimensions are needed for the one-excitation sector. An additional stable vacuum raises the total to ten. A physical interpretation assumes a fixed calibrated passive evolution and coherent compressed-power readouts. The finite-dimensional dilation setting is studied by Levy and Shalit, arXiv:1012.4514, Theorem 1.3 and Proposition 2.1."))),
                DescribeRole.Theorem))));
}
