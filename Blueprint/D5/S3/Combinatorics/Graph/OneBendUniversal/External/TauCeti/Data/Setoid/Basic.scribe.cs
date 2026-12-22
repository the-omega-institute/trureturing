using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Data.Setoid;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Data/Setoid/Basic.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When one equivalence relation on a type is contained in another, the quotient map induced by the identity on representatives is surjective.",
        H("Coarsening an equivalence quotient"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "map_of_le_surjective"),
                H("Coarsening an equivalence quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("When one equivalence relation on a type is contained in another, the quotient map induced by the identity on representatives is surjective."))), DescribeRole.Theorem))));
}
