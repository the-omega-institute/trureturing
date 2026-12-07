using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class MonoidDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/Monoid";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every fixed-one factorization of a realized polynomial lifts to a factorization in the integral polynomial ring.",
        H("Lifting arbitrary fixed-one factorizations"),
        Blocks(Describe.Lean(
            DescribeId.Create("vega-coso-monoid"),
            DeclarationHandle.Create(Module + ".realize_factorization"),
            H("Lifting arbitrary fixed-one factorizations"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                    "M is the symmetric odd-augmentation submonoid on all real exponents. The function val forgets "
                    + "the subtype proof. Realization substitutes X + X⁻¹ for Y, takes natural coefficients and then "
                    + "includes the integer exponent lattice into the reals."))),
            DescribeRole.Theorem))));

    private static Formula Statement() =>
        new Formula.Aligned([
            Bind(
                Forall,
                "d",
                F.Id("M"),
                Bind(
                    Forall,
                    "e",
                    F.Id("M"),
                    Bind(
                        Forall,
                        "p",
                        Seq(MathbbType("Z"), OpenBracket, F.Id("Y"), CloseBracket),
                        Seq(
                            Call("LaurentNonneg", Call("symmetricEval", F.Id("p"))),
                            Sp,
                            Rightarrow,
                            Sp,
                            Seq(
                                Seq(Call("val", F.Id("d")), Sp, Cdot, Sp, Call("val", F.Id("e"))),
                                Sp,
                                Eq,
                                Sp,
                                Call("realize", F.Id("p"))),
                            Sp,
                            Rightarrow)))),
            Bind(
                Exists,
                "q",
                Seq(MathbbType("Z"), OpenBracket, F.Id("Y"), CloseBracket),
                Bind(
                    Exists,
                    "r",
                    Seq(MathbbType("Z"), OpenBracket, F.Id("Y"), CloseBracket),
                    Conjunction(
                        Seq(Call("val", F.Id("d")), Sp, Eq, Sp, Call("realize", F.Id("q"))),
                        Seq(Call("val", F.Id("e")), Sp, Eq, Sp, Call("realize", F.Id("r"))),
                        Call("LaurentNonneg", Call("symmetricEval", F.Id("q"))),
                        Call("LaurentNonneg", Call("symmetricEval", F.Id("r")))))),
            Seq(
                Land,
                Sp,
                Conjunction(
                    Seq(D(0), Sp, Lt, Sp, Call("eval", F.Id("q"), D(2))),
                    Seq(D(0), Sp, Lt, Sp, Call("eval", F.Id("r"), D(2))),
                    Seq(Seq(F.Id("q"), Sp, Cdot, Sp, F.Id("r")), Sp, Eq, Sp, F.Id("p"))))]);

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
