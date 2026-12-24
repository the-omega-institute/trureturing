using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ArithmeticRamsey;

internal sealed class GaiserZavhorodkoFourDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/gaiserzavhorodko2026unitfractions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The off-diagonal Rado number for k additive summands and four reciprocal summands is 16k for every k at least 5.",
        H("The four-reciprocal-summand branch of Gaiser–Zavhorodko Open Problem 5.2"),
        Blocks(Describe.Lean(
            DescribeId.Create("gaiser-zavhorodko-5-2-four-reciprocals"),
            DeclarationHandle.Create("D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFour.exactEndpointFour"),
            H("The least forcing endpoint is 16k"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For each natural k at least 5, every red and blue colouring of [1,16k] gives either a red list of length k whose sum is red or a blue list of length four whose rational reciprocals sum to the reciprocal of a blue output. All inputs and the output lie in the interval, and repetitions are allowed. Colouring functions on the naturals are evaluated only within the interval, and every interval colouring extends to such a function. Every endpoint below 16k admits a colouring avoiding both solutions.")),
                Paragraph(Text("Table 1 of arXiv:2612.02949v1 gives the value 80 at k = 5. Theorem 3.3 gives the formula 16k for sufficiently large k when the reciprocal arity is four. The uniform endpoint proves the choice h = 1 for every k > 4 in this branch of Open Problem 5.2.")),
                Paragraph(Text("For the lower bound, use the interval colouring from Lemma 3.1 and Theorem 3.3 at reciprocal arity four. Colour the entries from 4 through 4k − 1 red and the rest blue, restricting to the endpoint under consideration. A red sum is at least 4k. For a blue output at least 4k, the four input reciprocals total more than 1/(4k). For an output at most 3, four small inputs total at least 4/3 and four large inputs total at most 1/k. In the mixed case, multiplying by 6 makes the output and the small contributions integral, while the large contributions have a positive sum at most 18/(4k), strictly below 1.")),
                Paragraph(Text("For the upper bound, the repeated-entry constraints used in Theorem 3.3 force kx blue from red x and 4x red from blue x whenever the multiples lie in range. Taking a = 1 if 1 is red and a = 4 if 1 is blue gives red a, 16a and 4ka, and blue 4a. Put k = 5q + r with 0 ≤ r < 5. Except at k = 8 and k = 9, r ≤ 2q. If 2a is red, use q copies of 16a, 3r copies of 2a and enough copies of a to reach k inputs. If 2a is blue, then 8a is red by scaling and 12a is red by the reciprocal identity 1/(4a) + 3/(12a) = 1/(2a). Put m = q + r and write 2q − r = 2p + e with e equal to 0 or 1. Use p copies of 16a, e copies of 12a, m − p − e copies of 8a and k − m copies of a. Each list sums to 4ka.")),
                Paragraph(Text("At k = 8, eight red copies of 2a sum to 16a. If 2a is blue, a = 1 forces 8 red despite k being blue, while a = 4 contradicts the red colour of k forced by blue 4k. At k = 9, seven copies of red 2a and two copies of a sum to 16a. If 2a is blue, use one copy of the forced red 8a and eight copies of a to reach 16a."))),
            DescribeRole.Theorem)),
        []));
}
