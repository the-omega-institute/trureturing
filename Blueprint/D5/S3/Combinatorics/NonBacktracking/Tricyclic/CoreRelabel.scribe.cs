using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class CoreRelabelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreRelabel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An occurrence-preserving edge bijection and vertex permutation preserve the row transition when each orientation is flipped if its endpoints were sorted in reverse order.",
        H("Relabeling core darts"),
        Blocks(
            Describe.Lean(DescribeId.Create("core-dart-relabel"),
                DeclarationHandle.Create(Prefix + "coreDartRelabel"), H("Dart transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Extend the edge-index equivalence to both orientations with the required sorting flip."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("core-dart-relabel-tail"),
                DeclarationHandle.Create(Prefix + "coreDartRelabel_tail"), H("Tail transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The relabeled tail is the image of the original tail."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-dart-relabel-reverse"),
                DeclarationHandle.Create(Prefix + "coreDartRelabel_reverse"), H("Reversal transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The dart equivalence commutes with reversal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-dart-relabel-degree"),
                DeclarationHandle.Create(Prefix + "coreDartRelabel_degree"), H("Incidence transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The indexed incidence count at a relabeled vertex equals its original degree."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("core-dart-relabel-transition"),
                DeclarationHandle.Create(Prefix + "coreDartRelabel_transition"), H("Transition transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Exact transition weights agree in the relabeled dart coordinates."))), DescribeRole.Theorem))));
}
