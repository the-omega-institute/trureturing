using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PolynomialValues;

internal sealed class KurkovNumeratorValuesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/PolynomialValues/KurkovNumeratorValues.";
    private static readonly Formula N = F.Id("n");
    private static readonly Formula M = F.Id("m");
    private static readonly Formula K = F.Id("k");
    private static readonly Formula J = F.Id("j");
    private static readonly Formula HIndex = F.Id("h");
    private static readonly Formula P = F.Id("P");
    private static readonly Formula Q = F.Id("Q");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact evaluations and factorial blocks for Kurkov's numerator polynomials.",
        H("Kurkov Numerator Evaluations and Factorial Blocks"),
        Blocks(
            Paragraph(Text("Write F for A000522, P for the integer numerator indexed by n, "
                + "and Q for the unit-step polynomial indexed by m. The n-th row of A248669 "
                + "and A248670 uses Q at index n−1.")),
            Node("unit_values", "Unit-step values and derivative", UnitValues(),
                "For m≥0 the evaluations are Q_m(0)=F_m and Q_(m+1)(−1)=F_m. "
                + "The derivative is evaluated at zero. The inner factorial sum includes 0! "
                + "and extends through j=k, which corresponds to j<i when i=k+1. "
                + "This is the index convention for OEIS A248670 and A093344."),
            Node("coefficient_rows", "Ascending and descending coefficient rows", Rows(),
                "Q_m has degree m. Its coefficients at indices 0 through m give row m+1 "
                + "of A248669. Their reversal gives row m+1 of A248670. The coefficient "
                + "recurrence follows by multiplying the preceding polynomial by X+m+1 "
                + "and adding one."),
            Node("source_constant_and_primitive", "Constant coefficient and primitivity", Primitive(),
                "For n≥1 the constant term is F_(n−1). The leading coefficient is "
                + "n^(n−1), and reduction modulo any prime dividing n gives only the "
                + "constant coefficient. This gives the gcd criterion in the comments to OEIS A248667."),
            Node("source_eval_one", "Evaluation at one", Evaluation(),
                "The identities hold for n≥1. The binomial sum is Peter Bala's formula "
                + "for A248668. Splitting the descending-factorial expansion at k=n gives "
                + "the subtraction formula with F_(n−1) in the tail."),
            Node("factorial_block", "A complete factorial block", Block(),
                "For h > 0 the inclusive denominator indices run from hm through hm+h−1. "
                + "The subtraction in that endpoint is natural subtraction, and at h = 0 the sum is empty. "
                + "Rewriting each descending factorial relative to the last factorial in a nonempty block "
                + "gives the grouping used in the comments to OEIS A248664 and A248665."),
            Node("factorial_series", "Equality of the convergent series", Series(),
                "For h≥2, quotient and remainder modulo h partition the original sum. "
                + "The ratio of successive bounds on the first term of each block is at "
                + "most one half. All terms are nonnegative, and the block series and the "
                + "original series each converge."),
            Node("factorial_series_one", "The unit block size", UnitBlock(),
                "At h=1 all terms of both series are one and each series diverges."))));

    private static DocumentBlock Node(string name, string title, Formula formula, string text) =>
        Describe.Lean(DescribeId.Create("kurkov-values-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    private static Formula Fraction(Formula top, Formula bottom) => Seq(Frac, Grp(top), Grp(bottom));
    private static Formula Factorial(Formula index) => Seq(Open, index, Close, Bang);
    private static Formula Sum(Formula bound, Formula term) => Seq(new Formula.Subscript(F.Sum, bound), Sp, term);
    private static Formula Below(Formula index, Formula limit) => Seq(index, Sp, Lt, Sp, limit);
    private static Formula At(Formula symbol, Formula index) => new Formula.Subscript(symbol, index);
    private static Formula Value(Formula symbol, Formula index, Formula input) =>
        Seq(At(symbol, index), Open, input, Close);
    private static Formula FValue(Formula index) => At(F.Id("F"), index);

    private static Formula UnitValues()
    {
        var derivative = Call("derivativeAt", At(Q, M), D(0));
        var inner = Sum(Seq(J, Sp, Le, Sp, K), Fraction(D(1), Factorial(J)));
        var outer = Sum(Below(K, M), Multiply(Fraction(D(1), Add(K, D(1))), inner));
        return Seq(Equal(Value(Q, M, D(0)), FValue(M)), Comma, Sp,
            Equal(Value(Q, Add(M, D(1)), Seq(Minus, D(1))), FValue(M)), Comma, Sp,
            Equal(derivative, Multiply(Factorial(M), outer)));
    }

    private static Formula Rows() => Seq(Equal(Call("deg", At(Q, M)), M), Comma, Sp,
        Equal(Call("A248669", Add(M, D(1))), Call("coefficientsAscending", At(Q, M))), Comma, Sp,
        Equal(Call("A248670", Add(M, D(1))), Call("coefficientsDescending", At(Q, M))));

    private static Formula Primitive() => Seq(Equal(Call("coeff", At(P, N), D(0)),
        FValue(Subtract(N, D(1)))), Comma, Sp, Call("IsPrimitive", At(P, N)), Sp, Leftrightarrow, Sp,
        Equal(Seq(Gcd, Open, N, Comma, FValue(Subtract(N, D(1))), Close), D(1)));

    private static Formula Evaluation()
    {
        var index = Subtract(Multiply(D(2), N), D(1));
        var previous = Subtract(N, D(1));
        var binomial = Call("choose", index, K);
        return Equal(Value(P, N, D(1)), Equal(Sum(Below(K, N), Multiply(Factorial(K), binomial)),
            Subtract(FValue(index), Multiply(Fraction(Factorial(index), Factorial(previous)), FValue(previous)))));
    }

    private static Formula BlockTerm() => Fraction(Multiply(new Formula.Power(Factorial(M), HIndex),
        Value(P, HIndex, M)), Factorial(Subtract(Add(Multiply(HIndex, M), HIndex), D(1))));

    private static Formula Block() => Equal(Sum(Seq(Multiply(HIndex, M), Sp, Le, Sp, N, Sp, Lt, Sp,
        Add(Multiply(HIndex, M), HIndex)), Fraction(new Formula.Power(Factorial(M), HIndex), Factorial(N))),
        BlockTerm());

    private static Formula Series() => Equal(Sum(Seq(D(0), Sp, Le, Sp, N),
        Fraction(new Formula.Power(Factorial(Call("floorQuotient", N, HIndex)), HIndex), Factorial(N))),
        Sum(Seq(D(0), Sp, Le, Sp, M), BlockTerm()));

    private static Formula UnitBlock() => Seq(new Formula.Not(Call("Summable", Call("factorialTerm", D(1)))),
        Sp, Land, Sp, new Formula.Not(Call("Summable", Call("blockTerm", D(1)))));
}
