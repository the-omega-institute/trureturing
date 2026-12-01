using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.TriangleRegularity;

internal sealed class BrandtThomasseD3D4Document : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/luczakpolcynreiher2024strongbrandtthomasse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite maximal triangle-free graph satisfies D₃ and fails D₄.",
        H("Łuczak–Polcyn–Reiher Conjecture 5.3"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("property-d"),
                DeclarationHandle.Create(Module + ".HasD"),
                H("Property Dₖ"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every positive integer m at most k and every sequence of 3m vertices, "
                    + "some vertex is adjacent to at least m + 1 positions of the sequence. "
                    + "Each occurrence of a repeated vertex is counted separately."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("finite-maximal-triangle-free-separation"),
                DeclarationHandle.Create(Module + ".luczak_polcyn_reiher_conjecture_5_3"),
                H("A finite maximal triangle-free graph with D₃ and without D₄"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The graph has sixteen four-bit labels. An edge flips exactly one bit "
                        + "or all four bits. Every vertex has degree five. Adjacent pairs have "
                        + "no common neighbor and distinct nonadjacent pairs have two. Thus "
                        + "the graph is triangle-free and adding any edge creates a triangle.")),
                    Paragraph(Text(
                        "Let c record the multiplicities of a sequence of length 3m, and "
                        + "let b be its vector of neighbor counts. If all entries of b are "
                        + "at most m, their sum is 15m and their squared sum is at most 15m². "
                        + "The weighted ordered edge sum is at most 3m². The common-neighbor "
                        + "identity bounds the sum of squared multiplicities above by m², "
                        + "and integrality bounds it below by 3m.")),
                    Paragraph(Text(
                        "The bounds exclude m = 1 and m = 2. For m = 3 equality forces "
                        + "the weighted ordered edge sum to be 27. The sum is even because "
                        + "each unordered edge contributes twice. For m = 4 list the twelve "
                        + "labels whose low two bits differ from 00. Each vertex has a "
                        + "neighbor among the four omitted labels and hence sees at most "
                        + "four positions in this list."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("luczak-polcyn-reiher-2024-d3-d4"),
                    ResolutionKind.Proved)))));
}
