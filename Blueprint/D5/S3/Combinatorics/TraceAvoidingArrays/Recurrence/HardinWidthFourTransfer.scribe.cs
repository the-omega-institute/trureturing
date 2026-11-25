using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence;

internal sealed class HardinWidthFourTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinWidthFourTransfer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The saturated source quotient for proper diagonal words of length four.",
        H("Width-four powers and continuations"),
        Blocks(
            Describe.Lean(DescribeId.Create("quotient"), DeclarationHandle.Create(Prefix + "quotient"),
                H("The saturated transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the source class order U, A, B, C the quotient rows are (1,0,0,0), (0,3,1,4), (0,1,1,2), and (0,2,1,3). The saturated flag excludes U for every word. The fixed point on U completes the quotient on all four class indices."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("power-action"), DeclarationHandle.Create(Prefix + "power_action"),
                H("Every power on a class readout"), StatementSource.FromAuthor(Disp(PowerFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let c be the existing saturated source classifier, R the proper-word transfer for both diagonals, and Q the saturated quotient. The imported width-four raw-successor theorem gives sixteen times each proper successor count as the corresponding saturated entry of M. Divide that exact equality by sixteen, apply the quotient-power theorem, and evaluate at the current word. This works also at exponent zero and for signed readouts."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("continuation-recurrence"), DeclarationHandle.Create(Prefix + "continuation_recurrence"),
                H("The source continuation at every shift"), StatementSource.FromAuthor(Disp(RecurrenceFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The powers on ones at exponents zero through three give (1,1,1,1), (1,8,4,6), (1,52,24,38), and (1,332,152,242). The last vector is eight times the third minus eleven times the second plus four times the first. Acting by the m-th power of Q proves the corresponding identity at every shift m. The power action on ones carries it to every proper word, where the existing continuation theorem identifies the actual diagonal tail count. The coefficients sum to one."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(name.Split('.').SelectMany((part, index) => index == 0
        ? new[] { Seq(Operatorname, Grp(F.Id(part))) }
        : new[] { Dot, Seq(Operatorname, Grp(F.Id(part))) }).ToArray());
    private static Formula Call(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Parens(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, Parens(body));
    private static Formula Word() => Call(Name("Word"), D(3));
    private static Formula Shift(byte offset) => offset == 0 ? V("m") : Parens(Seq(V("m"), Plus, D(offset)));
    private static Formula Power(Formula matrix, Formula power) => new Formula.Power(Parens(matrix), power);
    private static Formula Eq(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula PowerFormula()
    {
        var v = V("v");
        var m = V("m");
        var p = V("p");
        var cls = Name("c");
        var pullback = Seq(v, Sp, Circ, Sp, cls);
        var lhs = Call(Name("Matrix.mulVec"), Power(Name("R"), m), Parens(pullback), p);
        var rhs = Call(Name("Matrix.mulVec"), Power(Name("Q"), m), v, Call(cls, p));
        return All("v", new Formula.TypeArrow(Call(Name("Fin"), D(4)), Name("Int")),
            All("m", Name("Nat"), All("p", Word(), Eq(lhs, rhs))));
    }

    private static Formula RecurrenceFormula()
    {
        Formula Count(byte offset) => Call(Name("continuation"), Name("true"), Shift(offset), V("p"));
        var rhs = Seq(D(8), Sp, Count(2), Sp, Minus, Sp, D(1, 1), Sp, Count(1), Sp, Plus, Sp, D(4), Sp, Count(0));
        return All("m", Name("Nat"), All("p", Word(), Eq(Count(3), rhs)));
    }
}
