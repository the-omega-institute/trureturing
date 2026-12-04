using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence;

internal sealed class KimberlingMosesConjectures14To16Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/KimberlingMosesConjectures14To16.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/kimberlingmoses2021offsetdifferences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three conjectured signed differences hold at every index of the corresponding complementary sequences.",
        H("Kimberling–Moses Conjectures 14–16"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kimberling-moses-offset-solution"),
                DeclarationHandle.Create(Prefix + "Solution"),
                H("Increasing complementary solutions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Let S be the type of functions from the natural numbers to the natural numbers. "
                        + "Solution(c, a, b) requires a and b to increase strictly, take only positive values, "
                        + "have disjoint ranges, and together cover every positive integer. "
                        + "It imposes b(0) = 1 and the equation below for every natural index, including zero. "
                        + "The offsets in the two equations of each conjecture are fixed.")),
                    new DocumentBlock.DisplayFormula(Disp(Recurrence()))),
                DescribeRole.Definition),
            Paragraph(Text("In each block from 7q + 1 through 7q + 7, the first sequence takes position d(q), "
                + "while its complement lists the other six entries in order. The unshifted pair uses d(q) = 2 "
                + "when 3 divides q and d(q) = 3 otherwise, recovering Theorem 3. "
                + "The positive offsets 2, 3 and 5 use positions 4, 5, and either 7 or 6, respectively. "
                + "The last position is 7 exactly when 3 divides q.")),
            Paragraph(Text("Dividing 2n and 4n by six gives remainder pair (0, 0), (2, 4), or (4, 2). "
                + "For (0, 0) the quotient sum is n and neither entry skips the omitted position. "
                + "For the other pairs the quotient sum is n − 1, and the number of skips for offsets "
                + "0, 2, 3 and 5 is respectively 2, 1, 1 and 0. This verifies each recurrence for all n. "
                + "At a first disagreement between solutions, their ordered complements agree below the smaller "
                + "proposed entry. Both summands lie below it, so the equations give the same entry. "
                + "Thus the constructed pair is unique for each of the four offsets.")),
            Outcome(14, 2, 2, 1),
            Outcome(15, 3, 3, 2),
            Outcome(16, 5, 5, 3))));

    private static DocumentBlock Outcome(int number, byte offset, byte divisible, byte otherwise) =>
        Describe.Lean(
            DescribeId.Create($"kimberling-moses-conjecture-{number}"),
            DeclarationHandle.Create(Prefix + $"conjecture{number}"),
            H($"Conjecture {number}"),
            StatementSource.FromAuthor(Disp(Difference(offset, divisible, otherwise))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                $"For comparison offset {offset}, the signed difference is {divisible} at multiples of three "
                + $"and {otherwise} on both other residue classes. Both sequence values are cast to integers before subtraction."))),
            DescribeRole.Theorem);

    private static Formula Difference(byte offset, byte divisible, byte otherwise)
    {
        Formula n = F.Id("n"), a = F.Id("a"), b = F.Id("b"), ah = F.Id("ahat"), bh = F.Id("bhat");
        Formula s = F.Id("S");
        var baseSolution = Call("Solution", D(0), a, b);
        var shiftedSolution = Call("Solution", D(offset), ah, bh);
        var delta = Seq(Cast(Apply(ah, n)), Sp, Minus, Sp, Cast(Apply(a, n)));
        var condition = Equal(Call("mod", n, D(3)), D(0));
        var values = Seq(Named("if"), Sp, Par(condition), Sp, Named("then"), Sp, D(divisible),
            Sp, Named("else"), Sp, D(otherwise));
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("a", s), Bound("b", s), Bound("ahat", s), Bound("bhat", s), Bound("n", Naturals())],
            new Formula.Logic(Par(new Formula.Logic(baseSolution, FormulaLogicOperator.And, shiftedSolution)),
                FormulaLogicOperator.Implies, Equal(delta, values)));
    }

    private static Formula Recurrence()
    {
        var n = F.Id("n");
        return new Formula.BindMany(FormulaQuantifier.ForAll, [Bound("n", Naturals())],
            Equal(Call("a", n), Seq(Call("b", Seq(D(2), n)), Sp, Plus, Sp,
                Call("b", Seq(D(4), n)), Sp, Plus, Sp, F.Id("c"))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Apply(Formula function, Formula arg) => new Formula.Apply(function, [arg]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Par(Formula expression) => Seq(Open, expression, Close);
    private static Formula Cast(Formula expression) => Par(Seq(expression, Colon, Sp, Mathbb, Grp(F.Id("Z"))));
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
}
