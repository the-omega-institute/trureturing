using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.DigitalHomotopy;

internal sealed class LeeStaeckerQuestion74Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/DigitalHomotopy/LeeStaeckerQuestion74";
    private static readonly LibraryNoteRef LeeStaecker =
        LibraryNoteRef.Create("D5/L/Topology/leestaecker2025digitalhomotopy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite 1-reducible planar digital image admits a one-point deletion whose "
        + "inclusion is a 1-homotopy equivalence, with one time step on each side.",
        H("Single-point deletion in planar digital homotopy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coordinate-adjacency"),
                DeclarationHandle.Create(Module + ".coordinateAdjacent"),
                H("Coordinate adjacency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LeeStaecker),
                Blocks(Paragraph(Text(
                    "Each integer coordinate changes by at most one, with at most u changed "
                    + "coordinates. This relation includes equality. On the plane, the choices "
                    + "u = 1 and u = 2 give 4-adjacency and 8-adjacency, respectively."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("finite-homotopy"),
                DeclarationHandle.Create(Module + ".HomotopyIn"),
                H("Finite digital homotopy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LeeStaecker),
                Blocks(Paragraph(Text(
                    "An n-step homotopy has n + 1 adjacency-preserving maps with the specified "
                    + "endpoints. For each source point its images in consecutive slices "
                    + "are adjacent in the target."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("one-reducibility"),
                DeclarationHandle.Create(Module + ".OneReducible"),
                H("Reducibility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LeeStaecker),
                Blocks(Paragraph(Text(
                    "A strictly smaller finite digital image with its own coordinate adjacency "
                    + "witnesses reducibility when there are continuous maps in both directions "
                    + "whose composites are 1-homotopic to the identities."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("single-point-deletion"),
                DeclarationHandle.Create(Module + ".question74"),
                H("The literal inclusion is a homotopy equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LeeStaecker),
                Blocks(
                    Paragraph(Text(
                        "For any finite 1-reducible planar digital image X, there is a point p "
                        + "such that the literal inclusion of X with p removed has a continuous "
                        + "homotopy inverse. On X and on the punctured image, the homotopies "
                        + "from the respective identities to the composites each have one step. "
                        + "This answers Lee and Staecker's Question 7.4.")),
                    Paragraph(Text(
                        "Follow the homotopy from the identity to the composite through a "
                        + "smaller image, which is non-surjective. The slice immediately before "
                        + "the first non-surjective slice is a bijection of the finite image. "
                        + "It induces an injection on the finite set of ordered adjacent pairs. "
                        + "Surjectivity on those pairs gives continuity of its inverse.")),
                    Paragraph(Text(
                        "Precompose the first non-surjective slice with that inverse to obtain "
                        + "a non-surjective map pointwise adjacent to the identity. Choose an "
                        + "omitted point p. The same map takes values in the image with p "
                        + "removed and preserves its inherited adjacency. Its composite with "
                        + "the inclusion satisfies the one-step condition on X, and its "
                        + "restriction satisfies the same condition on the punctured image."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lee-staecker-2025-question-7-4"),
                    ResolutionKind.Proved)))));
}
