using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Zigzag;

internal sealed class BarilKnightPathLeadingTermDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Zigzag/BarilKnightPathLeadingTerm";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilhasslerkirgizovramirez2025grandzigzag");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mean number of moves of a uniform grand zigzag knight bridge grows at the same rate in both parities.",
        H("Mean length of grand zigzag knight bridges"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("grand-zigzag-knight-paths"),
                DeclarationHandle.Create(Module + ".Path"),
                H("Grand zigzag knight bridges of size n"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A path starts at the origin and takes moves (1, ±2) or (2, ±1), with opposite "
                    + "vertical signs on consecutive moves. It ends at (n, 0). Either first sign is allowed. "
                    + "Negative heights and intermediate visits to the axis are allowed. The dependent "
                    + "pair records the move count k and the ordered vector of k moves. Each horizontal "
                    + "increment is at least one, so every path has k ≤ n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("uniform-step-expectation"),
                DeclarationHandle.Create(Module + ".stepExpectation"),
                H("Uniform step-count expectation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The expectation of a real-valued function of the move count is its sum over "
                    + "individual paths divided by the cardinality of the path space. The path space is "
                    + "nonempty for all n ≥ 4. The theorem uses the identity function on the move count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("baril-conjecture-3-1"),
                DeclarationHandle.Create(Module + ".leading_term_limit"),
                H("Baril et al., Conjecture 3.1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "If Kₙ counts the moves in a uniformly chosen bridge of horizontal size n, then "
                        + "E[Kₙ]/n tends to (1 + √5)/(2√5) as n tends to infinity through all natural sizes. "
                        + "Theorem 3.4 in the source already gives the leading term for even sizes. "
                        + "Conjecture 3.1 asks for the same leading term with odd sizes included.")),
                    Paragraph(Text(
                        "Split moves into the two parity classes of their positions. For each initial sign, "
                        + "the counts of horizontal-two moves in these classes are fixed by the endpoint. "
                        + "Choosing their positions gives the two binomial factors of Theorem 3.3. "
                        + "Each sign contributes the same number at altitude zero, so their factor of two "
                        + "cancels in the expectation.")),
                    Paragraph(Text(
                        "The binomial weights obey a detailed balance identity when k increases by two. "
                        + "The boundary terms vanish, giving an exact identity for finite weighted sums. "
                        + "Writing x = k/n, the limiting coefficient difference factors as (x − α)D(x), "
                        + "where α = (1 + √5)/(2√5) and D is bounded below on the support 1/2 ≤ x ≤ 1. "
                        + "Testing the identity against 1/D bounds the normalized mean error by 1648/n "
                        + "for every n ≥ 4. This bound supplies convergence along the full sequence."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("baril-et-al-conjecture-3-1"), ResolutionKind.Proved))),
        []));
}
