using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeFacePartitionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-covers from the upper base incidence",
        H("Two-covers from the upper base incidence"),
        Blocks(
            Theorem("relative-cone-upper-incidence", "two_cover_of_upper_base_fence",
                "An upper base incidence fence into singleton faces gives a stable two-cover",
                "Project faces with one or two old vertices to their old part. "
                + "Lift the upper base fence to the old parts and the exterior flags, then contract to the apex. "
                + "The height-two factor theorem prepares both regions at a common ordinary subdivision depth."))));

    private static DocumentBlock Theorem(string id, string declaration, string title,
        string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
