using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class NCellPrimeLocalizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Separator/NCellPrimeLocalization.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sufficiently narrow finite comb localizes the native Weil prime term to dyadic addresses.",
        H("Dyadic localization for any finite number of source cells"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("centered-logarithmic-cell-comb"),
                DeclarationHandle.Create(Prefix + "nCellSupport"),
                H("The source support"),
                StatementSource.FromAuthor(SupportStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The cell centers are c(N,j)=(j-(N-1)/2) log 2 for j in Fin N. "
                        + "Subtraction N-1 is natural subtraction, so it is zero when N is zero. "
                        + "The support is empty for N=0 or negative half-width."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("finite-dyadic-address-set"),
                DeclarationHandle.Create(Prefix + "dyadicAddresses"),
                H("The allowed integer addresses"),
                StatementSource.FromAuthor(AddressStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The address set is the image of k mapped to 2 to the power k on the "
                        + "closed natural interval from one to N-1. It is empty for N=0 and N=1. "
                        + "For N=5 it consists of 2, 4, 8 and 16."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("integer-logarithmic-overlap-is-dyadic"),
                DeclarationHandle.Create(Prefix + "dyadic_of_n_cell_support"),
                H("Support overlap identifies an exact dyadic shift"),
                StatementSource.FromAuthor(OverlapStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Since the width threshold is at most one half and log 2 exceeds one half, "
                        + "overlap at log n for n at least two forces the first cell index to exceed "
                        + "the second. Their difference k lies between one and N-1, and log n is "
                        + "within 2e of k log 2. Put m=2^k. If n and m differ, the frozen "
                        + "log_nat_step_lower estimate and reciprocal monotonicity give a logarithmic "
                        + "gap at least 1/(2^(N-1)+1), a contradiction. The rational width condition "
                        + "is sufficient; no assertion of sharpness is made."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-prime-term-localizes-to-dyadic-addresses"),
                DeclarationHandle.Create(Prefix + "prime_term_eq_dyadic_addresses"),
                H("An exact finite identity for the original prime term"),
                StatementSource.FromAuthor(PrimeStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At every excluded integer n at least two, two nonzero source factors in "
                        + "the convolution-square integral would give the forbidden support overlap. "
                        + "Thus the integrand vanishes pointwise. The von Mangoldt factor removes "
                        + "zero and one, so the infinite prime term is exactly the displayed finite "
                        + "sum, retaining its complex correlations and arithmetic weights. The result "
                        + "holds for every natural N and real e satisfying the width bound, without "
                        + "assuming RH. It supplies the arithmetic localization for the mixed Schur "
                        + "problem; it asserts neither that norm bound nor Weil positivity."))),
                DescribeRole.Theorem)),
        []));

    private static Formula SupportStatement()
    {
        Formula n = F.Id("N"), e = F.Id("e"), x = F.Id("x"), j = F.Id("j");
        Formula c = Multiply(Subtract(j, new Formula.Fraction(Subtract(n, D(1)), D(2))),
            Call("log", D(2)));
        Formula cells = new Formula.BindMany(FormulaQuantifier.Exists,
            [Bound("j", Call("Fin", n))], And(Le(Subtract(c, e), x), Le(x, Add(c, e))));
        return ForAll([Bound("N", F.Id("Nat")), Bound("e", F.Id("Real")),
            Bound("x", F.Id("Real"))], Seq(Member(x, Call("nCellSupport", n, e)), Sp, Iff, Sp, cells));
    }

    private static Formula AddressStatement()
    {
        Formula n = F.Id("N"), a = F.Id("n"), k = F.Id("k");
        Formula exponents = new Formula.BindMany(FormulaQuantifier.Exists,
            [Bound("k", F.Id("Nat"))],
            And(Le(D(1), k), Le(k, Subtract(n, D(1))), Eq(a, new Formula.Power(D(2), k))));
        return ForAll([Bound("N", F.Id("Nat")), Bound("n", F.Id("Nat"))],
            Seq(Member(a, Call("dyadicAddresses", n)), Sp, Iff, Sp, exponents));
    }

    private static Formula OverlapStatement()
    {
        Formula n = F.Id("N"), e = F.Id("e"), x = F.Id("x"), a = F.Id("n");
        Formula support = Call("nCellSupport", n, e);
        Formula hypotheses = And(Width(n, e), Le(D(2), a), Member(x, support),
            Member(Subtract(x, Call("log", a)), support));
        return ForAll([Bound("N", F.Id("Nat")), Bound("e", F.Id("Real")),
            Bound("x", F.Id("Real")), Bound("n", F.Id("Nat"))],
            Seq(hypotheses, Sp, Rightarrow, Sp, Member(a, Call("dyadicAddresses", n))));
    }

    private static Formula PrimeStatement()
    {
        Formula f = F.Id("f"), n = F.Id("N"), e = F.Id("e"), a = F.Id("n");
        Formula square = Call("convolutionSquare", f);
        Formula hypotheses = And(Width(n, e),
            new Formula.Relation(Call("tsupport", f), FormulaRelationOperator.SubsetOf,
                Call("nCellSupport", n, e)));
        Formula sum = Seq(Sum, Underscore, Grp(Member(a, Call("dyadicAddresses", n))), Sp,
            Call("primeSummand", square, a));
        return ForAll([Bound("f", F.Id("WeilTestFunction")), Bound("N", F.Id("Nat")),
            Bound("e", F.Id("Real"))],
            Seq(hypotheses, Sp, Rightarrow, Sp, Eq(Call("primeTerm", square), sum)));
    }

    private static Formula Width(Formula n, Formula e) =>
        new Formula.Relation(Multiply(D(2), e), FormulaRelationOperator.LessThan,
            new Formula.Fraction(D(1), Add(new Formula.Power(D(2), Subtract(n, D(1))), D(1))));

    private static Formula ForAll(Formula.BoundVariable[] variables, Formula body) =>
        Disp(new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body));

    private static Formula And(params Formula[] xs)
    {
        Formula result = xs[0];
        for (int i = 1; i < xs.Length; i++)
            result = Seq(result, Sp, Land, Sp, xs[i]);
        return Seq(Open, result, Close);
    }

    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);

    private static Formula Member(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);

    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
