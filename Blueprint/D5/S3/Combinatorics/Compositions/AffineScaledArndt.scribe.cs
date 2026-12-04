using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class AffineScaledArndtDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/AffineScaledArndt.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/hopkinsmunagi2025scaledarndt");

    private static readonly Formula A = F.Id("A");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula W = F.Id("w");
    private static readonly Formula X = F.Id("x");
    private static readonly Formula L = F.Id("L");
    private static readonly Formula B = F.Id("B");
    private static readonly Formula J = F.Id("j");
    private static readonly Formula R = F.Id("r");
    private static readonly Formula S = F.Id("s");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact enumeration of affine scaled Arndt compositions.",
        H("Affine scaled Arndt compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("affine-scaled-arndt-count"),
                DeclarationHandle.Create(Owner + "count"),
                H("The source count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Fix positive integers s and t and an integer k. Let A(n) count "
                    + "ordered lists of positive parts of total weight n. Starting at the left, every "
                    + "complete pair (a,b) satisfies sa > tb + k. Any final singleton is unrestricted "
                    + "apart from positivity. This is the strict comparison of Hopkins and Munagi's "
                    + "Section 3. The scales need not be coprime."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-scaled-arndt-zero"),
                DeclarationHandle.Create(Owner + "count_zero"),
                H("Weight zero"),
                StatementSource.FromAuthor(Disp(Seq(Apply(A, D(0)), Eq, D(1)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The empty list is the unique composition of weight zero for "
                    + "every natural s and t and every integer k."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-scaled-arndt-recurrence"),
                DeclarationHandle.Create(Owner + "count_recurrence"),
                H("The first-pair recurrence"),
                StatementSource.FromAuthor(Recurrence()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For positive s, t and n, the singleton (n) gives the term 1. "
                    + "For a first pair of weight w, write a = w − b. The admissible second parts run "
                    + "from 1 through p(w) = max(0, min(w − 1, floor((sw − k − 1)/(s + t)))). "
                    + "Each first pair leaves a composition of weight n − w obeying the original condition."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-scaled-arndt-coefficient"),
                DeclarationHandle.Create(Owner + "count_eq_coefficient"),
                H("The exact rational coefficient"),
                StatementSource.FromAuthor(Coefficient()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("This uniform enumeration answers the question in Section 3, page 4, "
                        + "of Scaled Arndt Compositions. It includes every coprime pair of positive scales "
                        + "from that question and extends to all positive scales. The strict comparison is "
                        + "applied to complete pairs from the left, with any positive last singleton. "
                        + "Weight zero counts the empty list once.")),
                    Paragraph(Text("The formula holds for positive s and t, every signed integer k, "
                        + "and every natural n. Here L = s + t and B = max(0, floor((s − k − 1)/t)). "
                        + "For 1 ≤ r ≤ s, put b = B + r and d(r) = b + floor((tb + k)/s) + 1. "
                        + "The denominator has constant coefficient 1, so the quotient is defined "
                        + "in the formal power series ring over the integers.")),
                    Paragraph(Text("For each positive second part b, let m(b) = max(1, floor((tb + k)/s) + 1). "
                        + "Replace the pair (a,b) by a − m(b) copies of 1 followed by b + m(b). "
                        + "A terminal singleton c becomes c copies of 1. The marker b + m(b) is greater "
                        + "than 1 and strictly increasing in b, so the marker and the length of its "
                        + "preceding run recover the pair. The empty list maps to itself.")),
                    Paragraph(Text("The allowed parts are 1 through B + 1 and the disjoint progressions "
                        + "d(r) + qL for q ≥ 0. For 1 ≤ b ≤ B the least permitted first part is 1. "
                        + "Above B the integer floor governs the least first part, and increasing b by s "
                        + "increases its marker by L. Taking sequences of allowed parts and summing the "
                        + "geometric progressions gives the quotient.")),
                    Paragraph(Text("Hopkins and Munagi's Section 2 treats k = 0 by a residue-class "
                        + "bijection. Hopkins and Tangboonduangjit treat signed shifts at s = t = 1. "
                        + "The clipped initial interval and the shifted progression starts give a "
                        + "single formula with arbitrary positive scales and signed shift."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hopkins-munagi-2025-affine-scaled-arndt-compositions"), ResolutionKind.Proved)))));

    private static Formula Recurrence() => Disp(Seq(
        Apply(A, N), Eq, D(1), Plus, SumFrom(W, D(2), N),
        Apply(F.Id("p"), W), Thin, Apply(A, Seq(N, Minus, W))));

    private static Formula Coefficient()
    {
        var numerator = Seq(D(1), Minus, new Formula.Power(X, L));
        var initial = Seq(SumFrom(J, D(1), Seq(B, Plus, D(1))), new Formula.Power(X, J));
        var tail = Seq(SumFrom(R, D(1), S), new Formula.Power(X, Apply(F.Id("d"), R)));
        var denominator = Seq(Open, numerator, Close, Open, D(1), Minus, initial, Close,
            Minus, tail);
        return Disp(Seq(Apply(A, N), Eq, OpenBracket, new Formula.Power(X, N), CloseBracket, Thin,
            new Formula.Fraction(numerator, denominator)));
    }

    private static Formula Apply(Formula function, Formula argument) =>
        new Formula.Apply(function, [argument]);

    private static Formula SumFrom(Formula index, Formula lower, Formula upper) =>
        Seq(Sum, Underscore, Grp(index, Eq, lower), Caret, Grp(upper), Sp);
}
