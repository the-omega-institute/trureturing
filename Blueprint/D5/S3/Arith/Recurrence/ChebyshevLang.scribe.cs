using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Recurrence;

internal sealed class ChebyshevLangDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef A220671 =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/lang2013a220671");
    private static readonly LibraryNoteRef A220672 =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/lang2013a220672");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lang's fifth-power Chebyshev conjectures for the integer polynomials H and h.",
        H("Lang's fifth-power Chebyshev conjectures"),
        Blocks(Describe.Lean(
            DescribeId.Create("lang-fifth-power"),
            DeclarationHandle.Create("D5/S3/Arith/Recurrence/ChebyshevLang.lang_fifth_power"),
            H("Exact polynomial quotients and evaluation for positive indices"),
            StatementSource.FromAuthor(Disp(Claim())),
            AssessedProvenance.FromRepo(A220671, A220672),
            Blocks(
                Paragraph(Text("Let x be the indeterminate in the fraction field of the integer polynomial ring and write y = x². "
                    + "Use S₋₁ = 0, S₀ = 1 and Sⱼ₊₁ = xSⱼ − Sⱼ₋₁. Set Z(n) = (−1)ⁿS₂ₙ(x), P(n) = (1 − Z(n))/x² "
                    + "and N(n) = (x² − 3)(x⁴ − 5x² + 5) times the sum of (−1)ᵏ(S₂ₖ₋₁(x)/x)⁵ for 0 ≤ k ≤ n. "
                    + "A220671 defines the factor as the product of 2T₂ⱼ₊₁(x/2)/x for j = 0, 1, 2. "
                    + "The three factors are 1, x² − 3 and x⁴ − 5x² + 5. The k = 0 summand is zero. "
                    + "The entries assign the zeroth row separately, and the quotient assertion starts at n = 1.")),
                Paragraph(Text("Write Cₙ(y) for Z(n) and Wₖ(y) for (−1)ᵏ⁺¹S₂ₖ₋₁(x)/x. "
                    + "The odd subsequence gives W₀ = 0, W₁ = 1 and Wₖ₊₂ = (2 − y)Wₖ₊₁ − Wₖ. "
                    + "Then Cₙ = Wₙ₊₁ − Wₙ. The recurrence gives Cₙ(0) = 1 and degree n, so Pₙ = (1 − Cₙ)/y has degree n − 1 for positive n. "
                    + "The recurrence preserves Wₖ₊₁² − WₖWₖ₊₂ = 1, which yields CₖCₖ₊₁ = 1 − yWₖ₊₁².")),
                Paragraph(Text("For Q(z) = (y − 3)z⁵ − 5(y − 2)z³ + (10y − 15)z, expand the difference of powers. "
                    + "Using Cₖ₊₁ − Cₖ = −yWₖ₊₁, this gives Q(Cₖ₊₁) − Q(Cₖ) = −y³(y − 3)(y² − 5y + 5)Wₖ₊₁⁵. "
                    + "The sum telescopes to Q(Cₙ) − Q(1). The factorization "
                    + "Q(z) − Q(1) = (z − 1)²[y(z³ + 2z² − 2z − 6) − (z − 1)(3z² + 9z + 8)] "
                    + "gives the squared divisor. Substitute Cₙ − 1 = −yPₙ and cancel y³ in the integer polynomial ring.")),
                Paragraph(Text("The resulting H is Cₙ³ + 2Cₙ² − 2Cₙ − 6 + Pₙ(3Cₙ² + 9Cₙ + 8). "
                    + "The corresponding h is −14 + (y + 1)Pₙ(3Cₙ² + 9Cₙ + 8). "
                    + "The cubic term determines the degree of H, and the product determines the degree of h. "
                    + "The factor y + 1 gives the evaluation of h.")),
                Paragraph(Text("A separate comment in A220671 prints (1 + F₂ₙ₊₁)² in the denominator of its Fibonacci evaluation. "
                    + "The defining Pₙ gives (1 − F₂ₙ₊₁)². At n = 1 the polynomial H evaluates to 44 at y = −1, "
                    + "while the printed plus-sign formula gives 44/9."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("oeis-a220671-a220672-lang-fifth-power"), ResolutionKind.Proved)))));

    private static Formula Claim()
    {
        var n = F.Id("n");
        var x = F.Id("x");
        var upper = F.Id("H");
        var lower = F.Id("h");
        var integers = Seq(Mathbb, Grp(F.Id("Z")));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var y = F.Id("y");
        var degree = Seq(D(3), n);
        Formula At(string name, Formula t) => Call(name, t);
        Formula Square(Formula t) => new Formula.Power(t, D(2));
        Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
        var z = Call("Z", n);
        var p = Call("P", n);
        var ratio = new Formula.Fraction(Call("N", n), Square(p));
        return Seq(Forall, Sp, n, InMacro, naturals, Comma, Sp, D(0), Lt, n, Sp, Implies, Sp,
            NotEqual(p, D(0)), Sp, Land, Sp, Open,
            Exists, Sp, upper, Comma, lower, InMacro, Seq(integers, OpenBracket, y, CloseBracket), Comma, Sp,
            Equal(At("deg", upper), degree), Sp, Land, Sp,
            Equal(At("deg", lower), degree), Sp, Land, Sp,
            Equal(At("h", Seq(Minus, D(1))), Seq(Minus, D(1, 4))), Sp, Land, Sp,
            Equal(At("H", Square(x)), ratio), Sp, Land, Sp,
            Equal(At("h", Square(x)), Seq(ratio, Plus, D(3), z, Minus,
                D(8), Square(z), Minus, D(4), new Formula.Power(z, D(3)))), Close);
    }
}
