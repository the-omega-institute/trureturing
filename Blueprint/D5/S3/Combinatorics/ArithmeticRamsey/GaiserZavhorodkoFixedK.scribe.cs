using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ArithmeticRamsey;

internal sealed class GaiserZavhorodkoFixedKDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/gaiserzavhorodko2026unitfractions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every fixed additive arity, the off-diagonal Rado threshold is eventually bounded by every slope k + 1/q and has limiting slope k.",
        H("Gaiser–Zavhorodko Open Problem 5.1"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gaiser-zavhorodko-fixed-k-upper"),
                DeclarationHandle.Create("D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFixedK.eventualFixedK"),
                H("The eventual upper bound for every fixed additive arity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural k at least 2 and every natural q at least 1, there is a cutoff L such that for every l at least L, every red and blue colouring of the positive integers through the floor of (k + 1/q)l has a red additive solution with k inputs or a blue reciprocal solution with l inputs. All entries including the output lie in the interval and have the indicated colour. Repetitions are allowed and reciprocal equalities are over the rationals. A colouring on the naturals is evaluated only on the interval, and any interval colouring extends to such a function. The case q = 1 gives the bound (k + 1)l asked for in Open Problem 5.1.")),
                    Paragraph(Text("Colour the edge between increasing vertices by the colour of its positive difference. Repeatedly take the smallest remaining vertex and keep a largest outgoing colour class. The recorded colours of enough selected vertices give k + 1 vertices whose consecutive differences and total difference all have one colour. The consecutive differences telescope, giving finite multicolour additive forcing. Scaling a monochromatic additive solution in the labels of red dilates then shows that an avoiding colouring has an initial progression of blue multiples.")),
                    Paragraph(Text("Each block of j copies of the reciprocal of jA has mass 1/A. Varying j over the available blue multiples realizes the five prescribed reciprocal sums at every length in a common integer interval. If 1 is blue, two of those lists force x and kx red for a suitable x. If 1 is red, k is blue. With d = 3q, p₁ = dk + 1, p₂ = dk + 2 and M = 2qk + 1, choose one available length s so l − s = dt and t is congruent to 2(k − 1) modulo M. Two lists force p₁t and p₂t red. Adding k − 1 to the first and subtracting it from the second forces blue multiples of M. Repeating those two denominators gives dt inputs of total reciprocal mass 2q/M. The fifth list supplies the remaining mass 1/k − 2q/M and exactly s inputs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gaiser-zavhorodko-fixed-k-limit"),
                DeclarationHandle.Create("D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFixedK.fixedKThresholdLimit"),
                H("The lower bound and the limiting slope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For each natural k at least 2, the least forcing endpoint is at least kl + k − 1 for every natural l at least k. Its ratio to l tends to k as l tends to infinity.")),
                    Paragraph(Text("Theorem 4.1 of the paper colours the integers from k through kl − 1 blue and the other integers red in the interval ending at kl + k − 2. A red sum with an input at least kl exceeds the endpoint. A red sum with all inputs below k lies in the blue interval. The l blue input reciprocals total more than 1/k, while a blue output has reciprocal at most 1/k. Combining this lower bound with the eventual upper bound, and taking q with 1/q smaller than any prescribed positive tolerance, gives the limit."))),
                DescribeRole.Theorem)),
        []));
}
