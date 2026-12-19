using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class DisjointBalancedSpokesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Disjoint balanced edges and the diagonal Bell cap",
        H("Disjoint balanced edges and the diagonal Bell cap"), Blocks(
            Describe.Lean(DescribeId.Create("common-c3-disjoint-bipartite-bell-cap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/DisjointBalancedSpokes.disjoint_balanced_singular_chart_conflict"),
                H("Zero-summing bipartite singular maps with orthogonal kernel representatives violate a Bell-pair cap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual real-linear singular maps split into linear and antilinear coefficients. Their orthogonal kernel representatives force antipodal pairs, and weighted closure forces both phase channels onto fixed diameters. This constructs common real row and column axes rather than assuming them. The shared positive axis then contradicts the pairwise quadratic Bell cap. The hypotheses supply the real-linear singular form and the Bell cap on realized common axes; extraction from an ambient complement is separate."))),
                DescribeRole.Theorem))));
}
