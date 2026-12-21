using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.EightAdjacency;

internal sealed class ProjectiveDesignDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ProjectiveDesign.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective subline designs.",
        H("Projective subline designs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("projective-subline-design"),
                DeclarationHandle.Create(Owner + "exists_projective_design"),
                H("The subline triple design"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let a finite field embed into another finite field. The images of its projective line under the ambient "
                    + "projective linear action form distinct blocks. Every block has one more point than the smaller field has "
                    + "elements, and every three-element subset of the ambient projective line is contained in exactly one block. "
                    + "The number of blocks times the number of triples in a block is the number of ambient triples. "
                    + "An ordered triple of distinct points determines the action that carries infinity, zero, and one to it. "
                    + "If two images contain the same triple, the action over the smaller field carrying the standard triple to "
                    + "its preimages identifies the two sublines."))),
                DescribeRole.Theorem)),
        []));
}
