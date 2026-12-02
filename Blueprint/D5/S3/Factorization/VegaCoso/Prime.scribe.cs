using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class PrimeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/Prime";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Under positive evaluation at two, the signed factor is allocated to one side and the base power is split between the two sides.",
        H("Factorization of a corrected base power"),
        Blocks(Describe.Lean(
            DescribeId.Create("vega-coso-prime"),
            DeclarationHandle.Create(Module + ".positive_factors_of_linearBase_power_mul"),
            H("Factorization of a corrected base power"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                    "In the coordinate Y, linearBase(n) is nY + n² + 1 and linearFactor is Y − 1. Primality "
                    + "allocates the linear factor and the base factors. Positive evaluations fix the unit sign."))),
            DescribeRole.Theorem))));

    private static Formula Statement() =>
        new Formula.Aligned([
            Bind(
                Forall,
                "n",
                MathbbType("N"),
                Seq(
                    Seq(D(0), Sp, Lt, Sp, F.Id("n")),
                    Sp,
                    Rightarrow,
                    Sp,
                    Bind(
                        Forall,
                        "k",
                        MathbbType("N"),
                        Bind(
                            Forall,
                            "p",
                            Seq(MathbbType("Z"), OpenBracket, F.Id("Y"), CloseBracket),
                            Bind(
                                Forall,
                                "q",
                                Seq(MathbbType("Z"), OpenBracket, F.Id("Y"), CloseBracket),
                                Seq(
                                    Seq(D(0), Sp, Lt, Sp, Call("eval", F.Id("p"), D(2))),
                                    Sp,
                                    Rightarrow,
                                    Sp,
                                    Seq(D(0), Sp, Lt, Sp, Call("eval", F.Id("q"), D(2))),
                                    Sp,
                                    Rightarrow,
                                    Sp,
                                    Seq(
                                        Seq(F.Id("p"), Sp, Cdot, Sp, F.Id("q")),
                                        Sp,
                                        Eq,
                                        Sp,
                                        Seq(
                                            Seq(Call("linearBase", F.Id("n")), Caret, Grp(F.Id("k"))),
                                            Sp,
                                            Cdot,
                                            Sp,
                                            F.Id("linearFactor"))),
                                    Sp,
                                    Rightarrow)))))),
            Seq(
                Exists,
                Sp,
                F.Id("a"),
                Sp,
                Le,
                Sp,
                F.Id("k"),
                Comma,
                Sp,
                Seq(
                    Open,
                    Seq(
                        Seq(
                            Open,
                            Conjunction(
                                Seq(
                                    F.Id("p"),
                                    Sp,
                                    Eq,
                                    Sp,
                                    Seq(
                                        Seq(Call("linearBase", F.Id("n")), Caret, Grp(F.Id("a"))),
                                        Sp,
                                        Cdot,
                                        Sp,
                                        F.Id("linearFactor"))),
                                Seq(
                                    F.Id("q"),
                                    Sp,
                                    Eq,
                                    Sp,
                                    Seq(
                                        Call("linearBase", F.Id("n")),
                                        Caret,
                                        Grp(Seq(F.Id("k"), Sp, Minus, Sp, F.Id("a")))))),
                            Close),
                        Sp,
                        Lor,
                        Sp,
                        Seq(
                            Open,
                            Conjunction(
                                Seq(
                                    F.Id("q"),
                                    Sp,
                                    Eq,
                                    Sp,
                                    Seq(
                                        Seq(Call("linearBase", F.Id("n")), Caret, Grp(F.Id("a"))),
                                        Sp,
                                        Cdot,
                                        Sp,
                                        F.Id("linearFactor"))),
                                Seq(
                                    F.Id("p"),
                                    Sp,
                                    Eq,
                                    Sp,
                                    Seq(
                                        Call("linearBase", F.Id("n")),
                                        Caret,
                                        Grp(Seq(F.Id("k"), Sp, Minus, Sp, F.Id("a")))))),
                            Close)),
                    Close))]);

    private static Formula MathbbType(string symbol) => Seq(Mathbb, Grp(F.Id(symbol)));

    private static Formula Conjunction(params Formula[] clauses)
    {
        var terms = new List<Formula> { clauses[0] };
        foreach (var clause in clauses.Skip(1))
        {
            terms.AddRange([Sp, Land, Sp, clause]);
        }
        return Seq([.. terms]);
    }

    private static Formula Bind(Formula quantifier, string variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, F.Id(variable), Colon, Sp, type, Comma, Sp, body);

    private static Formula Call(string name, params Formula[] arguments)
    {
        var terms = new List<Formula> { Operatorname, Grp(F.Id(name)), Open, arguments[0] };
        foreach (var argument in arguments.Skip(1))
        {
            terms.AddRange([Comma, Sp, argument]);
        }
        terms.Add(Close);
        return Seq([.. terms]);
    }
}
