using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/Basic.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For an involutive permutation f, points x and y are in the same cycle exactly when x equals y or x equals f applied to y.",
        H("Cycles of an involution"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "sameCycle_iff"),
                H("Cycles of an involution"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For an involutive permutation f, points x and y are in the same cycle exactly when x equals y or x equals f applied to y."))), DescribeRole.Theorem))));
}
