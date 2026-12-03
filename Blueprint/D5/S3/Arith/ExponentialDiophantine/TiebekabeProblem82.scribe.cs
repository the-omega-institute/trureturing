using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ExponentialDiophantine;

internal sealed class TiebekabeProblem82Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/ExponentialDiophantine/TiebekabeProblem82";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create(
        "D5/L/ArithUnits/tiebekabe2026primeplussix");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integer solutions to the exponential equation in Tiebekabe's Problem 8.2.",
        H("Tiebekabe's Problem 8.2"),
        Blocks(Describe.Lean(
            DescribeId.Create("tiebekabe-problem-8-2"),
            DeclarationHandle.Create(Owner + ".result"),
            H("The unique positive solution with odd second exponent is (2, 3)"),
            StatementSource.FromAuthor(Disp(Claim())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("The equation is over the rationals and the exponent of 2 is "
                    + "an integer. Multiplication by four gives an equivalent equation over the "
                    + "natural numbers. For y = 1 the cleared equation is impossible modulo four.")),
                Paragraph(Text("For odd y at least five the power of 2 vanishes modulo eight "
                    + "and the power of 3 has residue 3. Every power of 5 has residue 1 or 5, "
                    + "so equality fails. At y = 3 the right-hand side is 25, so injectivity of "
                    + "the powers of 5 gives a = 2. Substitution verifies the converse."))),
            DescribeRole.Theorem))));

    private static Formula Claim()
    {
        var a = F.Id("a");
        var y = F.Id("y");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var integers = Seq(Mathbb, Grp(F.Id("Z")));
        var rationals = Seq(Mathbb, Grp(F.Id("Q")));
        var five = Seq(Open, D(5), Colon, rationals, Close);
        var three = Seq(Open, D(3), Colon, rationals, Close);
        var two = Seq(Open, D(2), Colon, rationals, Close);
        var exponent = Seq(Open, y, Colon, integers, Close, Minus, D(2));
        return Seq(Forall, Sp, a, Comma, y, InMacro, naturals, Comma, Sp,
            D(0), Lt, a, Sp, F.Implies, Sp, D(0), Lt, y, Sp, F.Implies, Sp,
            F.Id("Odd"), Sp, y, Sp, F.Implies, Sp, Open,
            five, Caret, Grp(a), F.Eq, three, Caret, Grp(y), Minus, two, Caret, Grp(exponent),
            Sp, F.Iff, Sp, a, F.Eq, D(2), Sp, Land, Sp, y, F.Eq, D(3), Close);
    }
}
