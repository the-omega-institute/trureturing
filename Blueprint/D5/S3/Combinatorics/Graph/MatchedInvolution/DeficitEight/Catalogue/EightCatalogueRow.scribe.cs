using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class EightCatalogueRowDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRow.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree tags are isomorphism invariants, and each row records its least positive multiplicity step.",
        H("Eight catalogue row"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguerow-degreetag-eq-of-iso"),
                DeclarationHandle.Create(Prefix + "degreeTag_eq_of_iso"),
                H("Degree tag eq of iso"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The number of vertices and the sum of eight raised to the vertex degree are invariant under simple graph isomorphism."))), DescribeRole.Theorem)),
        []));
}
