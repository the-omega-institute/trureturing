using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class SupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/Support";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each symmetric odd-augmentation factor of an integer-supported product comes from an integer-exponent sum.",
        H("Descent of factorizations to integer exponents"),
        Blocks(Describe.Lean(
            DescribeId.Create("vega-coso-support"),
            DeclarationHandle.Create(Module + ".factorization_descends"),
            H("Descent of factorizations to integer exponents"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                    "Augmentation is the sum of the coefficients. Symmetry and odd augmentation force strictly "
                    + "positive central coefficients. Those coefficients preserve the support of each factor in their "
                    + "product. The map integerToReal embeds the integer exponent lattice."))),
            DescribeRole.Theorem))));

    private static Formula Statement() =>
        new Formula.Aligned([
            Bind(
                Forall,
                "p",
                Call("AddMonoidAlgebra", MathbbType("N"), MathbbType("R")),
                Bind(
                    Forall,
                    "q",
                    Call("AddMonoidAlgebra", MathbbType("N"), MathbbType("R")),
                    Bind(
                        Forall,
                        "b",
                        Call("AddMonoidAlgebra", MathbbType("N"), MathbbType("Z")),
                        Seq(
                            Call("Symmetric", F.Id("p")),
                            Sp,
                            Rightarrow,
                            Sp,
                            Call("Symmetric", F.Id("q")),
                            Sp,
                            Rightarrow)))),
            Seq(
                Call("Odd", Call("augmentation", F.Id("p"))),
                Sp,
                Rightarrow,
                Sp,
                Call("Odd", Call("augmentation", F.Id("q"))),
                Sp,
                Rightarrow,
                Sp,
                Seq(Seq(F.Id("p"), Sp, Cdot, Sp, F.Id("q")), Sp, Eq, Sp, Call("integerToReal", F.Id("b"))),
                Sp,
                Rightarrow),
            Bind(
                Exists,
                "u",
                Call("AddMonoidAlgebra", MathbbType("N"), MathbbType("Z")),
                Bind(
                    Exists,
                    "v",
                    Call("AddMonoidAlgebra", MathbbType("N"), MathbbType("Z")),
                    Conjunction(
                        Seq(Call("integerToReal", F.Id("u")), Sp, Eq, Sp, F.Id("p")),
                        Seq(Call("integerToReal", F.Id("v")), Sp, Eq, Sp, F.Id("q")),
                        Seq(Seq(F.Id("u"), Sp, Cdot, Sp, F.Id("v")), Sp, Eq, Sp, F.Id("b")))))]);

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
