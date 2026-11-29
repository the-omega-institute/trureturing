using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic.FloorSeries;

internal sealed class KimberlingA289262StrictIncreaseDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S1/Recurrence/Algebraic/FloorSeries/KimberlingA289262StrictIncrease.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/kimberling2017a289262");

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Series =>
        Seq(Mathbb, Grp(F.Id("Z")), OpenBracket, OpenBracket, F.Id("X"), CloseBracket, CloseBracket);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula OriginalCoefficients()
    {
        Formula n = F.Id("n");
        Formula magnitude = Seq(Lfloor, Frac,
            Grp(Multiply(Num(11), Seq(Open, Add(n, Num(1)), Close))), Grp(Num(7)), Rfloor);
        Formula sign = new Formula.Power(Seq(Open, new Formula.Negate(Num(1)), Close), n);
        return Bind(FormulaQuantifier.ForAll, "n", Nat,
            Equal(Call("coeff", n, Seq(Mathrm, Grp(F.Id("floorSeries")))), Multiply(sign, magnitude)));
    }

    private static Formula FullClaim()
    {
        Formula a = F.Id("A");
        Formula b = F.Id("B");
        Formula n = F.Id("n");
        Formula Inverse(Formula candidate) =>
            Equal(Multiply(candidate, Seq(Mathrm, Grp(F.Id("floorSeries")))), Num(1));

        Formula uniqueness = Bind(FormulaQuantifier.Exists, "A", Series,
            Logic(Inverse(a), FormulaLogicOperator.And,
                Bind(FormulaQuantifier.ForAll, "B", Series,
                    Logic(Inverse(b), FormulaLogicOperator.Implies, Equal(b, a)))));
        Formula increase = Bind(FormulaQuantifier.ForAll, "A", Series,
            Logic(Inverse(a), FormulaLogicOperator.Implies, Bind(FormulaQuantifier.ForAll, "n", Nat,
                new Formula.Relation(Call("coeff", n, a), FormulaRelationOperator.LessThan,
                    Call("coeff", Add(n, Num(1)), a)))));
        return Logic(uniqueness, FormulaLogicOperator.And, increase);
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coefficients of Kimberling's original reciprocal floor series are strictly increasing.",
        H("Strict increase for Kimberling's A289262"),
        Blocks(
            Describe.Lean(DescribeId.Create("a289262-floor-series"),
                DeclarationHandle.Create(Prefix + "floorSeries"), H("The original denominator"),
                StatementSource.FromAuthor(Disp(OriginalCoefficients())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Kimberling's denominator is a formal series over the integers. Its degree-zero "
                    + "coefficient is floor(11/7) = 1, and its signs alternate from positive."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a289262-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("The strict-increase claim"),
                StatementSource.FromAuthor(Disp(Logic(Seq(Mathrm, Grp(F.Id("claim"))),
                    FormulaLogicOperator.Iff, FullClaim()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The inverse exists uniquely over the integers. Its coefficient of degree n is "
                    + "the term of index n, so the comparison includes the pair at indices zero and one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a289262-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Proof of strict increase"),
                StatementSource.FromAuthor(Disp(FullClaim())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let F be the denominator, P = 1 − 3x + 4x² − 6x³ + 7x⁴ − 9x⁵ + 11x⁶ "
                    + "its first seven terms and S = Σ (−x)^n for n ≥ 0. The floor increases by "
                    + "11 under the seven-step shift and the sign reverses, giving F = P − x⁷(F + 11S). "
                    + "Multiplication by 1 + x, using (1 + x)S = 1, gives "
                    + "D = (1 + x)(1 + x⁷)F = 1 − 2x + x² − 2x³ + x⁴ − 2x⁵ + 2x⁶. "
                    + "The inverse A of F therefore satisfies DA = 1 + x + x⁷ + x⁸. "
                    + "Coefficient comparison gives a₀ through a₈ as "
                    + "1, 3, 5, 9, 18, 36, 71, 138, 268. For n ≥ 9 the same identity gives "
                    + "aₙ − aₙ₋₁ = (aₙ₋₁ − aₙ₋₂) + aₙ₋₃ + (aₙ₋₃ − aₙ₋₄) "
                    + "+ 2(aₙ₋₅ − aₙ₋₆). Strong induction gives positive coefficients and "
                    + "strictly positive adjacent differences."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a289262-strict-increase"),
                    ResolutionKind.Proved)))));
}
