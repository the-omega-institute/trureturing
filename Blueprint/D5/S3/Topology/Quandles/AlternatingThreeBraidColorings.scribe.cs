using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

using F = StrataLint.Scribe.FormulaDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Quandles;

internal sealed class AlternatingThreeBraidColoringsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Quandles/AlternatingThreeBraidColorings.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Polynomial gcds count the closed affine colorings of all powers of the alternating three-strand braid.",
        H("Alternating Three-Strand Braid Colorings"),
        Blocks(
            Describe.Lean(DescribeId.Create("alternating-word"),
                DeclarationHandle.Create(Owner + "alternatingWord"),
                H("Alternating Artin word"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The positive first crossing follows the negative second crossing."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("difference-polynomial"),
                DeclarationHandle.Create(Owner + "differencePolynomial"),
                H("Quadratic on the difference space"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For the scalar unit t, put τ = 1 − t − t⁻¹. The difference polynomial is X² − τX + 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coloring-count-eq"),
                DeclarationHandle.Create(Owner + "coloring_count_eq"),
                H("Exact count at every natural power"),
                StatementSource.FromAuthor(CountFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let K be a finite field of cardinality q, t a unit of K, and n a natural number. "
                        + "The affine quandle action is x + t(y − x). Here C(n) counts the actual closed colorings "
                        + "of the nth power of the alternating Artin word, f is the difference polynomial, "
                        + "and S(n) is the sum of X to powers 0 through n−1. The empty sum is zero.")),
                    Paragraph(Text(
                        "In coordinates (y,d,e) = (y,x−y,t(z−x)), a traversal sends (y,d,e) to "
                        + "(y+d,e,−d+τe). Write R for the map on (d,e). After n traversals, "
                        + "the first coordinate shifts by the first component of S(n)(R)(d,e). "
                        + "If a color triple closes, R fixes S(n)(R)(d,e) by the geometric-sum identity. "
                        + "The first row of R then forces the second component of that vector to vanish as well. "
                        + "Conversely, a vector in the kernel of S(n)(R) produces a closed coloring for every y.")),
                    Paragraph(Text(
                        "The vector (0,1) and its image (1,τ) give cyclic coordinates with modulus f. "
                        + "In K[X]/(f), the kernel of multiplication by S(n) is represented by multiples of "
                        + "f divided by the gcd, with the multiplier taken modulo the gcd itself. "
                        + "Thus the kernel dimension is the degree of the gcd, including degree zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coloring-count-period-iff"),
                DeclarationHandle.Create(Owner + "coloring_count_period_iff"),
                H("Least period of the positive count sequence"),
                StatementSource.FromAuthor(Disp(Seq(Call("Period", F.Id("C"), F.Id("k")), Sp, Iff, Sp,
                    Call("Divides", Call("order", F.Id("M")), F.Id("k"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let M be the Artin action of the alternating word on all three colors. "
                        + "For a natural k, the period condition is C(n+k) = C(n) for every positive n. "
                        + "The positive periods are exactly the positive multiples of the order of M.")),
                    Paragraph(Text(
                        "A power attains q³ colorings precisely when it fixes every triple. "
                        + "Any period preserves that full count at the order of M, so the shifted power is also "
                        + "the identity. Conversely, adding a multiple of the order preserves the acting permutation."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coloring-count-trace-two"),
                DeclarationHandle.Create(Owner + "coloring_count_trace_two"),
                H("Counts at the repeated root 1"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If τ = 2, the quadratic is (X−1)². In odd characteristic p, the count is q³ when p "
                    + "divides n and q otherwise. In characteristic two it is q³ when 4 divides n, q² "
                    + "when 2 divides n and 4 does not divide n, and q for odd n. In characteristic two "
                    + "the identity S(2m) = (X−1)S(m)² identifies when the second factor of X−1 appears."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coloring-count-trace-neg-two"),
                DeclarationHandle.Create(Owner + "coloring_count_trace_neg_two"),
                H("Counts at the repeated root −1"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If τ = −2 in odd characteristic p, the quadratic is (X+1)². Odd powers have q "
                    + "closed colorings. Even powers have q², rising to q³ when p also divides n. "
                    + "The factor X+1 divides S(n) exactly when n is even, and its square divides S(n) "
                    + "exactly when n is even and p divides n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coloring-count-separable"),
                DeclarationHandle.Create(Owner + "coloring_count_separable"),
                H("Counts at distinct reciprocal roots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose the difference quadratic is separable and a is one of its roots in a field "
                    + "extension of K. Its roots are a and the inverse of a. Both have the same order, "
                    + "and neither is 1. Their linear factors divide the geometric sum together precisely "
                    + "when the order divides n. The count is q³ on those powers and q otherwise."))),
                DescribeRole.Theorem))));

    private static Formula CountFormula()
    {
        Formula n = F.Id("n");
        Formula gcd = Call("gcd", F.Id("f"), Call("S", n));
        Formula exponent = Seq(D(1), Sp, Plus, Sp, Call("deg", gcd));
        return Disp(Seq(Call("C", n), Sp, Eq, Sp, new Formula.Power(F.Id("q"), exponent)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
