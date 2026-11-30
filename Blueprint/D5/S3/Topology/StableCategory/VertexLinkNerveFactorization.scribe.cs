using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class VertexLinkNerveFactorizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/VertexLinkNerveFactorization";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vertex link factorization through component tags",
        H("Vertex link factorization through component tags"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-vertex-link-tag-domination"),
            DeclarationHandle.Create($"{Module}.homotopy_domination"),
            H("Component carriers bound the dimension of a homotopy dominating complex"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Comparable points of the same colour have the same tag. "
                + "The least chain point in a source simplex supplies a face common to its tag carriers. "
                + "Selecting from these intersections gives a factorization contiguous to a supported subdivision selector. "
                + "The tag image has at most one vertex of each colour per face."))),
            DescribeRole.Theorem))));
}
