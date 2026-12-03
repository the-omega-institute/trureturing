using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.VegaCoso;

internal sealed class RealLiftDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/VegaCoso/RealLift";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The augmentation of a symmetric integral Laurent sum is evaluation at two in its ordinary polynomial coordinate.",
        H("Augmentation in the symmetric polynomial coordinate"),
        Blocks(Describe.Lean(
            DescribeId.Create("vega-coso-reallift"),
            DeclarationHandle.Create(Module + ".augmentation_symmetricEval"),
            H("Augmentation in the symmetric polynomial coordinate"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                    "The two Laurent monomials X and X⁻¹ both augment to 1, so their sum augments to 2."))),
            DescribeRole.Theorem))));

    private static Formula Statement() =>
        Bind(
            Forall,
            "p",
            Seq(MathbbType("Z"), OpenBracket, F.Id("Y"), CloseBracket),
            Seq(
                Call("laurentAugmentation", Call("symmetricEval", F.Id("p"))),
                Sp,
                Eq,
                Sp,
                Call("eval", F.Id("p"), D(2))));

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
