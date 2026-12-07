using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic;

internal sealed class MatharA025272SixTermRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/mathar2014a025272");

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Product(params Formula[] factors) => factors.Aggregate(Multiply);
    private static Formula SumOf(params Formula[] terms) => terms.Aggregate(Add);
    private static Formula A(Formula index) => Call("a", index);
    private static Formula All(Formula body) => new Formula.Bind(FormulaQuantifier.ForAll,
        FormulaIdentifier.Create("n"), Nat, body);
    private static Formula AtLeast(int lower, Formula n, Formula body) =>
        new Formula.Logic(new Formula.Relation(Num(lower), FormulaRelationOperator.LessThanOrEqual, n),
            FormulaLogicOperator.Implies, body);

    private static Formula SourceSequence()
    {
        Formula n = F.Id("n"), i = F.Id("i");
        Formula convolution = Seq(new Formula.Subscript(F.Sum, Equal(i, Num(1))),
            Caret, Grp(Subtract(n, Num(1))), Sp, Product(A(i), A(Subtract(n, i))));
        Formula tail = All(AtLeast(5, n, Equal(A(n), convolution)));
        return new Formula.Logic(InitialValues(), FormulaLogicOperator.And, Par(tail));
    }

    private static Formula InitialValues()
    {
        Formula values = Equal(A(Num(0)), Num(0));
        for (int i = 1; i <= 4; i++)
            values = new Formula.Logic(values, FormulaLogicOperator.And,
                Equal(A(Num(i)), Num(i == 4 ? 2 : 1)));
        return values;
    }

    private static Formula Recurrence()
    {
        Formula n = F.Id("n");
        Formula z = Par(Seq(n, Colon, Z));
        Formula Lag(int i) => A(Subtract(n, Num(i)));
        Formula lhs = SumOf(
            Product(z, A(n)),
            Product(Par(Add(z, Num(1))), Lag(1)),
            Product(Num(10), Par(Add(Multiply(new Formula.Negate(Num(2)), z), Num(5))), Lag(2)),
            Product(Num(2), Par(Subtract(Multiply(Num(2), z), Num(9))), Lag(3)),
            Product(Num(2), Par(Subtract(Multiply(Num(12), z), Num(67))), Lag(4)),
            Product(Num(20), Par(Subtract(z, Num(7))), Lag(5)));
        return All(AtLeast(6, n, Equal(lhs, Num(0))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mathar's integer recurrence for the original convolution sequence A025272.",
        H("Mathar's six-term recurrence for OEIS A025272"),
        Blocks(
            Describe.Lean(DescribeId.Create("a025272-definition"), DeclarationHandle.Create(Prefix + "a025272"),
                H("The convolution sequence"), StatementSource.FromAuthor(Disp(SourceSequence())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The published sequence starts at index one with 1, 1, 1, 2. "
                    + "The Lean definition extends it by zero at index zero. For n at least five, "
                    + "the finite sum ranges from 1 through n minus 1, with both endpoints included."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a025272-recurrence"), DeclarationHandle.Create(Prefix + "mathar_recurrence"),
                H("The six-term recurrence"), StatementSource.FromAuthor(Disp(Recurrence())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient polynomials and sequence values are integers. "
                    + "Index six is the first index for which all six terms lie in the published sequence. "
                    + "The convolution gives A² − A = −X + X³ + X⁴ for the ordinary formal generating series A. "
                    + "Differentiate and multiply by 2A − 1. Coefficient extraction gives the four-term "
                    + "recurrence credited to Václav Kotešovec in OEIS A025272, valid from index five. "
                    + "Its left-hand side at n plus five times its left-hand side at n − 1 gives Mathar's identity."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("mathar-a025272-six-term-recurrence"),
                    ResolutionKind.Proved)))));
}
