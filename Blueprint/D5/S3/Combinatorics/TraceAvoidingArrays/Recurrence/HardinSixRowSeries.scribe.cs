using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence;

internal sealed class HardinSixRowSeriesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational generating function for the six-row literal array counts.",
        H("Six-row generating function"),
        Blocks(
            Definition("coefficient", "literalCoefficient", "Literal coefficient",
                "The constant term is zero. At positive width n the coefficient is the literal A233179 array count."),
            Definition("denominator", "denominator", "Unscaled denominator",
                "The polynomial has constant coefficient one. Its coefficient at lag j is minus the normalized lag from the six-row pair transfer."),
            Definition("numerator", "numerator", "Unscaled numerator",
                "The numerator is the finite convolution of the normalized sequence with the unscaled denominator. The width-one coefficient is 936 and the leading coefficient in degree 25 is -267300."),
            Describe.Lean(DescribeId.Create("rational-coefficients"),
                DeclarationHandle.Create(Owner + "rational_coefficients"), H("Exact rational coefficients"),
                StatementSource.FromAuthor(Disp(CoefficientsFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At width one the column graph is edgeless and the literal count is 1248. The connected-strip normalization applies at each width at least two. Multiplying the normalized series by the recurrence polynomial produces the verified prefix, then the literal recurrence makes every coefficient from degree 26 onward vanish. Rescaling by 64 and dividing by the constant factor 48 yields the stated coefficient identity at every degree."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string name, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))), DescribeRole.Definition);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);

    private static Formula CoefficientsFormula()
    {
        var n = F.Id("n");
        var denominator = Seq(Call("C", D(4, 8)), Sp, Cdot, Sp,
            Call("rescale", D(6, 4), Named("denominator")));
        var expression = Seq(Call("rescale", D(6, 4), Named("numerator")), Sp, Cdot, Sp,
            new Formula.Power(Seq(Open, denominator, Close), Seq(Minus, D(1))));
        var equality = new Formula.Relation(Call("literalCoefficient", n),
            FormulaRelationOperator.Equal, Call("coeff", n, expression));
        return Seq(Forall, Sp, n, Colon, Sp, Named("Nat"), Comma, Sp, equality);
    }
}
