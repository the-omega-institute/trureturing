using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Lattices;

internal sealed class GenkinDyadicPackingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Lattices/GenkinDyadicPacking.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/genkin2026unique");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit dyadic-difference packing in every dimension at least four gives 43 points in dimension six.",
        H("Larger-box dyadic packing in dimension six"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-dyadic-packing"),
                DeclarationHandle.Create(Owner + "packing_spec"),
                H("Uniform packing in the integer zero-sum lattice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For d at least 3, prepend the negative coordinate sum to each tail. "
                    + "Use zero, every sign tail, and both signs of each exceptional tail "
                    + "with one coordinate 3 and all others −1. Distinct labels give distinct "
                    + "points, so the cardinality is 1 + 2ᵈ + 2d. Every coordinate lies in [−d, d]. "
                    + "For every ordered pair, the difference is a nonnegative power of two "
                    + "times a zero-sum vector with all coordinates at least −1 or all at most 1. "
                    + "Positive and negative exceptional points are handled in separate cases."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("larger-box-six"),
                DeclarationHandle.Create(Owner + "larger_box_six"),
                H("An admissible 43-point set in dimension six"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Taking d = 5 gives a set of exactly 43 zero-sum integer vectors "
                    + "in [−5, 5]⁶ containing zero, with every pairwise difference in the dyadic "
                    + "difference set. This exceeds the paper’s reported 42 points in [−2, 2]⁶ "
                    + "and answers the six-dimensional clause of the question following Theorem 15."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("genkin-2026-larger-box-six"),
                    ResolutionKind.Proved, [])))));
}
