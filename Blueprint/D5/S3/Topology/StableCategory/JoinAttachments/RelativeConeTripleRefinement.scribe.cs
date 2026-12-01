using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeTripleRefinementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeTripleRefinement";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform relative cone covers in dimension three",
        H("Uniform relative cone covers in dimension three"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-cover-fourth-base-subdivision"),
            DeclarationHandle.Create($"{Module}.relative_cone_cover_of_connected_realization"),
            H("Four or more base subdivisions give a relative cone two-cover"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "For a finite connected complex of dimension at most three, use face ranks on the first base subdivision. "
                + "The next three subdivisions give two factors through graphs subdivided four times. "
                + "Each factor vertex names a carrier in the graph subdivided three times. "
                + "The two nested-carrier certificates persist together under every later base subdivision. "
                + "The nested images give the two-cover after a single ordinary subdivision of the cone face poset."))),
            DescribeRole.Theorem))));
}
