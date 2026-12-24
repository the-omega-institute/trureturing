using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class GraphReconstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphReconstruction.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Branch and interior coordinates match the original graph with its classified subdivision. The orientation flips determine the reflected internal positions.",
        H("Reconstruction from the normalized core"),
        Blocks(
            Describe.Lean(DescribeId.Create("realization-iso"),
                DeclarationHandle.Create(Prefix + "realizationIso"), H("Reconstruct the original graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The actual vertex equivalence identifies both directions of adjacency by matching all original edge slots."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exists-normalized-realization"),
                DeclarationHandle.Create(Prefix + "exists_normalized_realization"), H("Every admissible graph realizes its row"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every finite connected simple tricyclic graph of minimum degree at least two is isomorphic to a normalized listed realization."))), DescribeRole.Theorem))));
}
