using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk;

internal sealed class RotationMapCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/GraphMinor/PlanarClosedWalk/RotationMapCore.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/paperlib2026planarmaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If two distinct points belong to the same cycle of a finite permutation, multiplying by their transposition splits that cycle and increases the permutation orbit count by exactly one.",
        H("Splitting one permutation orbit"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "permOrbitCount_swap_mul_of_sameCycle"),
                H("Splitting one permutation orbit"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("If two distinct points belong to the same cycle of a finite permutation, multiplying by their transposition splits that cycle and increases the permutation orbit count by exactly one."))), DescribeRole.Theorem))));
}
