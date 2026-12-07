using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class TwoBoundaryPfaffianDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bordered Pfaffian comparison.",
        H("The bordered Pfaffian comparison"),
        Blocks(Describe.Lean(
            DescribeId.Create("comparison"),
            DeclarationHandle.Create("D5/S3/Combinatorics/PerfectMatchings/TwoBoundaryPfaffian.bordered_ge_corner"),
            H("The bordered Pfaffian comparison"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The interior B uses labels 1 through m and has nonnegative padded interval coefficients. The last-edge sequence satisfies v(0) = 0 and is nondecreasing from 0 through m. The border adjoins labels 1 and m+2 to the shifted interior, with first-edge values 1 and corner c. The zero-corner Pfaffian is nonnegative. The arbitrary real corner contributes c times the interior Pfaffian with positive sign."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var b = F.Id("B");
        var v = F.Id("v");
        var c = F.Id("c");
        var m = F.Id("m");
        return F.Disp(F.Seq(new Formula.Relation(Call("v", F.D(0)), FormulaRelationOperator.Equal, F.D(0)),
            F.Comma, F.Sp, Call("NonnegativeCoefficients", m, b), F.Comma, F.Sp,
            Call("NondecreasingThrough", v, m), F.Sp, F.To, F.Sp,
            Le(new Formula.Binary(c, FormulaBinaryOperator.Multiply, Call("PfOnInterval", m, b)),
                Call("PfOnInterval", new Formula.Binary(m, FormulaBinaryOperator.Add, F.D(2)), Call("Border", m, b, v, c)))));
    }

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
