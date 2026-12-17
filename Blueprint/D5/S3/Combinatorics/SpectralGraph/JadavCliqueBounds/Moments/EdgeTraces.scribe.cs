using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class EdgeTracesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeTraces",
            "Single-edge and incident-edge adjacency and Laplacian traces.",
            "evidence-not-specified-by-formal-manifest"),
        H("The two quartic traces of an incident pair"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("incident-edge-traces"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeTraces.incidentEdge_traces"),
                H("The two quartic traces of an incident pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two distinct incident edges, the block and alternating quartic traces are one and zero for adjacency, and four and one for the combinatorial Laplacian. Disjoint edges contribute zero products."))),
                DescribeRole.Theorem))));
}
