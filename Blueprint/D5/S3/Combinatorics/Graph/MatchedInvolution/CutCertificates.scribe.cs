using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CutCertificatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A separating cut or a failed local-witness test proves that a representative is unusable at deficit eight.",
        H("Cut certificates"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-cutcertificates-unusable-of-cut"),
                DeclarationHandle.Create(Prefix + "unusable_of_cut"),
                H("Unusable of cut"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If two vertices lie on opposite sides of a cut and every edge stays on one side, the graph is disconnected and fails the usability test."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-cutcertificates-unusable-of-nonlocal"),
                DeclarationHandle.Create(Prefix + "unusable_of_nonlocal"),
                H("Unusable of nonlocal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("When two copies exceed deficit eight and the local-witness test fails, the graph fails the usability test."))), DescribeRole.Theorem)),
        []));
}
