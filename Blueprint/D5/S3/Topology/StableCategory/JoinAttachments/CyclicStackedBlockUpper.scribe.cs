using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedBlockUpperDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockUpper";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stable category of balanced cyclic stacked complexes",
        H("Stable category of balanced cyclic stacked complexes"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-block-profile-two-cover"),
            DeclarationHandle.Create($"{Module}.profile_two_cover"),
            H("An admissible block profile gives a depth-two categorical cover"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The small-face fold and the alternating singleton and triple carriers contract the anchor subcone. The complement rows then give the second categorical region."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("cyclic-stacked-balanced-exact-category"),
            DeclarationHandle.Create($"{Module}.balanced_weak_one_and_stable_two"),
            H("The balanced range has weak category one and stable category two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The order complex is contractible. The two-cover at depth two and retained-vertex rigidity at every depth give the exact stable category."))),
            DescribeRole.Theorem))));
}
