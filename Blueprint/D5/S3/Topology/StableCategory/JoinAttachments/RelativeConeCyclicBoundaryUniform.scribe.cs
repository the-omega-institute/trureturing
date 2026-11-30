using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeCyclicBoundaryUniformDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCyclicBoundaryUniform";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative cones on Gale boundaries in all dimensions",
        H("Relative cones on Gale boundaries in all dimensions"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-even-gale-two-cover"),
            DeclarationHandle.Create($"{Module}.evenBoundary_two_cover"),
            H("Even Gale boundary relative cones admit stable two-covers"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The facets are unions of disjoint edges in cyclic order. "
                + "When a facet omits the first vertex, exchange its greatest pair for the wrap edge. "
                + "The exchanged facet contains the first vertex and every vertex retained after dropping the greatest pair."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("relative-cone-odd-gale-two-cover"),
            DeclarationHandle.Create($"{Module}.oddBoundary_two_cover"),
            H("Odd Gale boundary relative cones admit stable two-covers"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The facets consist of an extremal vertex and disjoint consecutive pairs in linear order. "
                + "When a facet omits the first vertex, replace the last endpoint by the first while retaining its pairs. "
                + "The resulting root extension gives the upper-incidence fence on the original base."))),
            DescribeRole.Theorem))));
}
