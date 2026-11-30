using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeSingletonRedistributionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSingletonRedistribution";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Singleton carriers in the first ordinary subdivision",
        H("Singleton carriers in the first ordinary subdivision"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-depth-one-redistribution"),
            DeclarationHandle.Create($"{Module}.relativeCone_depth_one_redistribution"),
            H("Singleton carriers separate into a graph factor and blocks that contract to the apex"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "A chain containing a singleton carrier and a strictly larger carrier descends to its singleton-carrier subchain. "
                + "The resulting parameter poset has height at most two. In the complementary colour, the chains inside each singleton-carrier block contract to the actual apex. "
                + "The other chains lose all rank-one old supports and exterior labels through a comparison fence."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("relative-cone-cover-of-high-residual"),
            DeclarationHandle.Create($"{Module}.two_cover_of_high_residual"),
            H("A graph factor of the remaining cone gives a stable two-cover"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "A comparison fence from the remaining cone to a finite height-two factor supplies a categorical lower cover of size two at a common ordinary depth."))),
            DescribeRole.Theorem))));
}
