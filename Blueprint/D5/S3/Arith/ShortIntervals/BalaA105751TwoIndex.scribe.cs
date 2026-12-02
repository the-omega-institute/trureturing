using System.Collections.Immutable;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ShortIntervals;

internal sealed class BalaA105751TwoIndexDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ShortIntervals/BalaA105751TwoIndex";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Short Gaussian products bound the common prime power of two nearby A105751 terms.",
        H("Two-index gcd bound for Bala's sequence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bala-a105751-interval-product"),
                DeclarationHandle.Create(Module + ".intervalProduct"),
                H("Gaussian interval product"),
                StatementSource.FromAuthor(ProductFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write P(n,m) for the product of 1 + ki over n < k ≤ m. "
                    + "The imaginary part of P(0,m) is OEIS A105751(m). The index-zero "
                    + "factor in the published product equals one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bala-a105751-two-index-bound"),
                DeclarationHandle.Create(Module + ".twoIndexBound"),
                H("Interval nonvanishing and the common prime power"),
                StatementSource.FromAuthor(BoundFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write X and Y for the real and imaginary parts of P(0,n), "
                        + "W for the imaginary part of P(0,m), V for the imaginary part of P(n,m), "
                        + "and g for gcd(X,Y). The gcd takes values in the natural numbers. "
                        + "The quotient Y/g is computed in the integers.")),
                    Paragraph(Text(
                        "Rotating each interval factor by a quarter turn gives k − i. "
                        + "The magnitude of the total angle is the sum of arctan(1/k), "
                        + "which is positive and bounded by (m − n)/(n + 1) < 1. "
                        + "Both coordinates are therefore nonzero, and quarter turns preserve "
                        + "their nonvanishing. The product of the individual norm bounds gives "
                        + "the bound on the absolute value of V.")),
                    Paragraph(Text(
                        "Split P(0,m) at n to express W as X times V plus a multiple of Y. "
                        + "After taking out the common content g, coprimality removes the "
                        + "remaining real coordinate from the gcd. The remaining prime power "
                        + "divides the nonzero absolute value of V. Bala's pointwise "
                        + "split-prime asymptotic remains open."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        Seq(Operatorname, Grp(F.Id(name)), Open,
            arguments.Aggregate((left, right) => Seq(left, Comma, Sp, right)), Close);

    private static Formula.BoundVariable Nat(string name) =>
        new(FormulaIdentifier.Create(name), Seq(Mathbb, Grp(F.Id("N"))));

    private static Formula Universal(ImmutableArray<Formula.BoundVariable> variables, Formula body) =>
        Disp(new Formula.BindMany(FormulaQuantifier.ForAll, variables, body));

    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);

    private static Formula Pow(Formula basis, Formula exponent) => new Formula.Power(basis, exponent);

    private static Formula And(params Formula[] parts) =>
        parts.Aggregate((left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));

    private static Formula ProductFormula()
    {
        Formula n = F.Id("n"), m = F.Id("m"), k = F.Id("k");
        Formula index = Seq(n, Sp, Lt, Sp, k, Sp, Le, Sp, m);
        Formula factor = Seq(Open, D(1), Sp, Plus, Sp, k, F.Id("i"), Close);
        Formula product = Seq(new Formula.Subscript(Prod, index), Sp, factor);
        return Universal([Nat("n"), Nat("m")], Seq(Call("P", n, m), Sp, Eq, Sp, product));
    }

    private static Formula BoundFormula()
    {
        Formula p = F.Id("p"), n = F.Id("n"), m = F.Id("m");
        Formula x = Call("Re", Call("P", D(0), n));
        Formula y = Call("Im", Call("P", D(0), n));
        Formula w = Call("Im", Call("P", D(0), m));
        Formula v = Call("Im", Call("P", n, m));
        Formula g = Call("gcd", x, y);
        Formula d = Call("gcd", y, w);
        Formula quotient = Seq(Open, y, Slash, g, Close);
        Formula bound = Pow(Seq(Open, Mul(D(2), n), Sp, Plus, Sp, D(1), Close),
            Seq(m, Sp, Minus, Sp, n));
        Formula hypotheses = And(Call("Prime", p), Seq(D(1), Sp, Le, Sp, n),
            Seq(n, Sp, Lt, Sp, m), Seq(m, Sp, Le, Sp, Mul(D(2), n)));
        Formula conclusion = And(Seq(v, Sp, Neq, Sp, D(0)),
            Seq(new Formula.Absolute(v), Sp, Le, Sp, bound),
            Seq(d, Sp, Eq, Sp, Mul(g, Call("gcd", quotient, v))),
            Seq(Pow(p, Call("padicValNat", p, d)), Sp, Le, Sp,
                Mul(Pow(p, Call("padicValNat", p, g)), bound)));
        return Universal([Nat("p"), Nat("n"), Nat("m")],
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, conclusion));
    }
}
