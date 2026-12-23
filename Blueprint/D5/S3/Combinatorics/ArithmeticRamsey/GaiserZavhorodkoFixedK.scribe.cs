using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ArithmeticRamsey;

internal sealed class GaiserZavhorodkoFixedKDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/gaiserzavhorodko2026unitfractions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For positive additive arity k, the off-diagonal Rado threshold exists at every positive reciprocal arity and has limiting slope k.",
        H("Gaiser–Zavhorodko Open Problem 5.1"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gaiser-zavhorodko-fixed-k-upper"),
                DeclarationHandle.Create("D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFixedK.eventualFixedK"),
                H("The exact domain of the eventual upper bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For natural k and q, a cutoff L exists if and only if k is at least 1 and either k = 1 or q is at least 1. For every l at least L, every red and blue colouring of the positive integers through the floor of (k + 1/q)l has a red additive solution with k inputs or a blue reciprocal solution with l inputs. All entries including the output lie in the interval and have the indicated colour. Repetitions are allowed and reciprocal equalities are over the rationals. A colouring on the naturals is evaluated only on the interval, and any interval colouring extends to such a function.")),
                    Paragraph(Text("For k at least 2, the sufficiency direction at q = 1 gives a cutoff L. For every l at least max(2, L), the floor equals (k + 1)l. Since the threshold is attained and least, it is at most (k + 1)l, the bound in Open Problem 5.1.")),
                    Paragraph(Text("At k = 1, any red point is a singleton additive solution. If all points are blue, l copies of l with output 1 give the reciprocal solution. The cutoff L = 1 works for all q, including q = 0, where Lean uses 1/0 = 0.")),
                    Paragraph(Text("At k = 0, the all-red colouring excludes a positive output from the empty additive sum and excludes every blue output. At k at least 2 and q = 0, any proposed cutoff L includes l = max(k, L). At that arity the endpoint is kl, while forcing requires at least kl + k − 1.")),
                    Paragraph(Text("For k at least 2, colour the edge between increasing vertices by the colour of its positive difference. Repeatedly take the smallest remaining vertex and keep a largest outgoing colour class. The recorded colours of enough selected vertices give k + 1 vertices whose consecutive differences and total difference all have one colour. The consecutive differences telescope, giving finite multicolour additive forcing. Scaling a monochromatic additive solution in the labels of red dilates then shows that an avoiding colouring has an initial progression of blue multiples.")),
                    Paragraph(Text("Each block of j copies of the reciprocal of jA has mass 1/A. Varying j over the available blue multiples realizes the five prescribed reciprocal sums at every length in a common integer interval. If 1 is blue, two of those lists force x and kx red for a suitable x. If 1 is red, k is blue. With d = 3q, p₁ = dk + 1, p₂ = dk + 2 and M = 2qk + 1, choose one available length s so l − s = dt and t is congruent to 2(k − 1) modulo M. Two lists force p₁t and p₂t red. Adding k − 1 to the first and subtracting it from the second forces blue multiples of M. Repeating those two denominators gives dt inputs of total reciprocal mass 2q/M. The fifth list supplies the remaining mass 1/k − 2q/M and exactly s inputs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gaiser-zavhorodko-fixed-k-limit"),
                DeclarationHandle.Create("D5/S3/Combinatorics/ArithmeticRamsey/GaiserZavhorodkoFixedK.fixedKThresholdLimit"),
                H("The least forcing endpoint, lower bounds and limiting slope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For natural k and l at least 1, the infimum of the forcing endpoints is attained and is the least forcing endpoint. It is at least kl for all positive l and at least kl + k − 1 when l is at least k. At k = 1 it equals l for all positive l. At l = 1 it equals k for all positive k. For each fixed positive k, the ratio of the endpoint to l tends to k as l tends to infinity.")),
                    Paragraph(Text("Finite multicolour forcing gives a nonempty set of endpoints, so its natural infimum is a member. At k = 1, an all-blue interval ending below l cannot have l input reciprocals sum to a reciprocal of a positive integer. At k at least 2 and l below k, an endpoint below kl is avoided by colouring points below k red and the rest blue. Any red sum is at least k. The l blue input reciprocals total more than 1/k, while a blue output has reciprocal at most 1/k.")),
                    Paragraph(Text("At reciprocal arity one, a blue point is a singleton solution with itself as output. If all points through k are red, k copies of 1 give a red additive solution with output k. Thus k forces, and the product lower bound at l = 1 gives equality.")),
                    Paragraph(Text("For l at least k at nonunary k, Theorem 4.1 of the paper colours the integers from k through kl − 1 blue and the other integers red in the interval ending at kl + k − 2. A red sum with an input at least kl exceeds the endpoint. A red sum with all inputs below k lies in the blue interval. The l blue input reciprocals total more than 1/k, while a blue output has reciprocal at most 1/k. Combining the bound kl with the eventual upper bound, and taking q with 1/q smaller than any prescribed positive tolerance, gives the limit."))),
                DescribeRole.Theorem)),
        []));
}
