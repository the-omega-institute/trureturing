using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class SparsePrimeLocalizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Separator/SparsePrimeLocalization.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five narrow source cells confine the logarithmic prime samples to four dyadic shifts.",
        H("Dyadic localization of the Weil prime term"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-integer-logarithmic-separation"),
                DeclarationHandle.Create(Prefix + "log_nat_step_lower"),
                H("An explicit logarithmic gap"),
                StatementSource.FromAuthor(LogStepStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive integers a<b, log b-log a is at least 1/(a+1). "
                        + "Apply log x≥1-1/x at x=(a+1)/a, then use monotonicity of log. "
                        + "This separates unequal integer logarithms when a correlation "
                        + "peak is confined to a sufficiently narrow interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("five-logarithmic-source-cells"),
                DeclarationHandle.Create(Prefix + "fiveClusterSupport"),
                H("Five source cells"),
                StatementSource.FromAuthor(SupportStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The cells have half-width e and centers at minus two, minus one, zero, one "
                        + "and two times log 2. The definition also includes nonpositive half-widths."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("native-prime-term-has-four-dyadic-shifts"),
                DeclarationHandle.Create(Prefix + "primeTerm_eq_four_dyadic"),
                H("The full prime term equals its four dyadic contributions"),
                StatementSource.FromAuthor(PrimeStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Two nonzero source values in the correlation integral force their logarithmic "
                            + "separation to lie within 2e of k log 2 for an integer k between minus "
                            + "four and four. At a positive integer logarithm the index k must be positive. "
                            + "For m at most sixteen, distinct positive integers have logarithms separated "
                            + "from log m by at least 1/17. This follows from the lower bound "
                            + "log x at least 1 minus the reciprocal of x and monotonicity.")),
                    Paragraph(Text(
                        "Since 2e is below 1/17, every surviving integer equals a power of two "
                            + "with exponent from one to four. All other correlation integrands vanish "
                            + "pointwise; the von Mangoldt factor removes zero and one. Thus the original "
                            + "infinite prime term equals the stated finite sum, with the original "
                            + "complex correlations and weights. Gamma and pole terms are unaffected. "
                            + "The identity alone does not assert positivity of the Weil form."))),
                DescribeRole.Theorem)),
        []));

    private static Formula LogStepStatement()
    {
        Formula a = F.Id("a"), b = F.Id("b");
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, a);
        Formula ordered = new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
        Formula gap = new Formula.Relation(new Formula.Fraction(D(1), Add(a, D(1))),
            FormulaRelationOperator.LessThanOrEqual, Subtract(Call("log", b), Call("log", a)));
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("a", F.Id("Nat")), Bound("b", F.Id("Nat"))],
            Seq(Open, positive, Sp, Land, Sp, ordered, Close, Sp, Rightarrow, Sp, gap)));
    }

    private static Formula SupportStatement()
    {
        Formula e = F.Id("e");
        Formula h = Call("log", D(2));
        Formula Cell(Formula center) => Call("Icc", Subtract(center, e), Add(center, e));
        Formula cells = Seq(Cell(Multiply(Seq(Minus, D(2)), h)), Sp, Cup, Sp,
            Cell(Seq(Minus, h)), Sp, Cup, Sp, Cell(D(0)), Sp, Cup, Sp,
            Cell(h), Sp, Cup, Sp, Cell(Multiply(D(2), h)));
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("e", F.Id("Real"))],
            new Formula.Relation(Call("fiveClusterSupport", e), FormulaRelationOperator.Equal, cells)));
    }

    private static Formula PrimeStatement()
    {
        Formula f = F.Id("f");
        Formula e = F.Id("e");
        Formula n = F.Id("n");
        Formula square = Call("convolutionSquare", f);
        Formula small = new Formula.Relation(e, FormulaRelationOperator.LessThan,
            new Formula.Fraction(D(1), D(3, 4)));
        Formula support = new Formula.Relation(Call("tsupport", f), FormulaRelationOperator.SubsetOf,
            Call("fiveClusterSupport", e));
        Formula indices = Seq(OpenBrace, D(2), Comma, Sp, D(4), Comma, Sp, D(8), Comma, Sp,
            D(1, 6), CloseBrace);
        Formula sum = Seq(Sum, Underscore,
            Grp(new Formula.Relation(n, FormulaRelationOperator.MemberOf, indices)), Sp,
            Call("primeSummand", square, n));
        Formula equality = new Formula.Relation(Call("primeTerm", square),
            FormulaRelationOperator.Equal, sum);
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("f", F.Id("WeilTestFunction")), Bound("e", F.Id("Real"))],
            Seq(Open, small, Sp, Land, Sp, support, Close, Sp, Rightarrow, Sp, equality)));
    }

    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
