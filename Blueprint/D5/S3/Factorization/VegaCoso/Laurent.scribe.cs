using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class LaurentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/Laurent";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coefficientwise nonnegativity is invariant under the shifts relating the two coordinates.",
        H("Feasibility in Laurent coordinates"),
        Blocks(Describe.Lean(
            DescribeId.Create("vega-coso-laurent"),
            DeclarationHandle.Create(Module + ".laurent_feasible_iff"),
            H("Feasibility in Laurent coordinates"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                    "The symmetric base is Y⁻¹ base(n) and the signed factor is Y⁻¹ quadratic, both in the Laurent "
                    + "variable Y. LaurentNonneg tests every integer exponent and Nonneg tests every natural degree "
                    + "in an ordinary polynomial."))),
            DescribeRole.Theorem))));

    private static Formula Statement() =>
        Bind(
            Forall,
            "n",
            MathbbType("N"),
            Bind(
                Forall,
                "k",
                MathbbType("N"),
                Seq(
                    Call(
                        "LaurentNonneg",
                        Seq(
                            Seq(Call("symmetricBase", F.Id("n")), Caret, Grp(F.Id("k"))),
                            Sp,
                            Cdot,
                            Sp,
                            F.Id("signedFactor"))),
                    Sp,
                    Leftrightarrow,
                    Sp,
                    Call(
                        "Nonneg",
                        Seq(
                            Seq(Call("base", F.Id("n")), Caret, Grp(F.Id("k"))),
                            Sp,
                            Cdot,
                            Sp,
                            F.Id("quadratic"))))));

    private static Formula MathbbType(string symbol) => Seq(Mathbb, Grp(F.Id(symbol)));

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
