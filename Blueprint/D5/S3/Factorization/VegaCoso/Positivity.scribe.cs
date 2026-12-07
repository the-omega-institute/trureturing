using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class PositivityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/Positivity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive natural n makes the corrected ordinary polynomial coefficientwise nonnegative.",
        H("Coefficient absorption at exponent n"),
        Blocks(Describe.Lean(
            DescribeId.Create("vega-coso-positivity"),
            DeclarationHandle.Create(Module + ".nonneg_at_n"),
            H("Coefficient absorption at exponent n"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                    "Here base(n) = (Y + n)(nY + 1), quadratic = Y² − Y + 1, and Nonneg asserts that every "
                    + "coefficient is nonnegative. The binomial coefficient comparison for (Y + n)ⁿ controls the "
                    + "interior terms, and the constant and linear terms follow separately."))),
            DescribeRole.Theorem))));

    private static Formula Statement() =>
        Bind(
            Forall,
            "n",
            MathbbType("N"),
            Seq(
                Seq(D(0), Sp, Lt, Sp, F.Id("n")),
                Sp,
                Rightarrow,
                Sp,
                Call(
                    "Nonneg",
                    Seq(Seq(Call("base", F.Id("n")), Caret, Grp(F.Id("n"))), Sp, Cdot, Sp, F.Id("quadratic")))));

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
