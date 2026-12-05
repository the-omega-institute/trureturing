using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ArithmeticRamsey;

internal sealed class GaiserZavhorodkoThreeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/gaiserzavhorodko2026unitfractions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The off-diagonal Rado number for k additive summands and three reciprocal summands equals 9k for every k at least 4.",
        H("The three-reciprocal-summand branch of Gaiser–Zavhorodko Open Problem 5.2"),
        Blocks(Describe.Lean(
            DescribeId.Create("gaiser-zavhorodko-5-2-three-reciprocals"),
            DeclarationHandle.Create("D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoThree.exactEndpointThree"),
            H("The least forcing endpoint is 9k"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For each natural k at least 4, every red and blue colouring of [1,9k] has either a red list of length k with a red sum in the interval or a blue list of length three whose rational reciprocals sum to the reciprocal of a blue entry in the interval. Repetitions are allowed. For every smaller endpoint, some colouring avoids both solutions. A colouring defined on the naturals is evaluated only on the stated interval, and any colouring of the interval extends to such a function.")),
                Paragraph(Text("For the lower bound, colour [3,3k-1] red in [1,9k-1]. A sum of k red entries is at least 3k. For a blue target v at least 3k, the three input reciprocals total more than 1/(3k), which is at least 1/v. For a blue target of 1 or 2, three small inputs total at least 3/2. If a large input occurs, doubling the reciprocal equality puts the small contributions and the target in the integers, while the large contributions total strictly between 0 and 1.")),
                Paragraph(Text("For the upper bound, repeated entries in an avoiding colouring prohibit a red pair at x and kx and a blue pair at x and 3x. If 1 is red, these rules and explicit sums force red 6 and 9. Replacing red 1s by 6s and 9s adds multiples of 5 and 8, which give the required increment 2k for the red target 3k outside four cases. Short forcing chains cover those cases. If 1 is blue, the rules force red 3 and k and the red target 9k. For k at least 15, red sums force 5 and 6 blue, and hence 15 and 18 red. Explicit multiplicities for both parities of k yield the red contradiction. Short sums and reciprocal triples cover the smaller values of k."))),
            DescribeRole.Theorem)),
        []));
}
