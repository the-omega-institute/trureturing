using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.MetaFibonacci;

internal sealed class IsgurCeilingRecurrenceRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrenceRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/isgur2012nestedceiling");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A homogeneous nested recurrence generates a ceiling sequence of reduced slope 3/8.",
        H("A counterexample to Isgur–Kuznetsov–Tanny Conjecture 3.3"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("generated-ceiling-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The generated ceiling conjecture"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Conjecture 3.3 says that if the ceiling of rn/q is the solution generated "
                    + "by a recursion of the form (1.1), then r equals one. Take r/q positive and "
                    + "in lowest terms. Equation (1.1) has a nonempty list of outer summands, "
                    + "each with a nonempty list of positive inner lags. The outer shifts and the "
                    + "additive constant are integers. Generation means that the positive "
                    + "initial values and the legal recursive steps determine one sequence on "
                    + "the positive integers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-integer-recurrence"),
                DeclarationHandle.Create(Module + ".ceiling_recurrence"),
                H("The identity on signed integer indices"),
                StatementSource.FromAuthor(RecurrenceFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let B(n) be the ceiling of 3n/8. Put A = n − B(n − 1) − B(n − 2) "
                        + "and H = n − 2 − B(n − 6) − B(n − 7). "
                        + "The displayed identity holds for every integer n.")),
                    Paragraph(Text(
                        "Write n = 16t + d with 0 ≤ d < 16. The quotient formula "
                        + "B(n) = floor((3n + 7)/8) gives B(n + 16) = B(n) + 6. "
                        + "Replacing n by n + 16 raises each outer index by four. "
                        + "Two such indices differ by four within each pair, so the paired "
                        + "outer sums each increase by three. Lean checks the identity "
                        + "in the sixteen residue classes using integer arithmetic."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reduced-slope-refutation"),
                DeclarationHandle.Create(Module + ".isgur_ceiling_recurrence_refutation"),
                H("The four outer terms generate the sequence"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Admissible means that r and q are positive coprime naturals, "
                        + "T is a nonempty list of integer shifts paired with nonempty lists "
                        + "of positive natural lags, and I is a list of positive integer seeds. "
                        + "The constant c is an arbitrary integer. Generates means the rational "
                        + "ceiling sequence with numerator r and denominator q agrees with I, "
                        + "satisfies the recursion with terms T and constant c at every later "
                        + "index using positive earlier lookups, and is unique on positive indices.")),
                    Paragraph(Text(
                        "The four shift and lag tuples are (0,1,2), (4,1,2), (2,6,7), "
                        + "and (6,6,7), with additive constant zero. The seeds are "
                        + "1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6.")),
                    Paragraph(Text(
                        "At every index n from seventeen onward, each inner index and "
                        + "each computed outer index lies between one and n − 1. "
                        + "The seeds and the integer identity therefore give a legal "
                        + "solution. Strong induction shows that any legal solution agrees at every "
                        + "positive index. Its inner values agree first, which makes its outer "
                        + "indices agree, and the outer values then agree by the same hypothesis.")),
                    Paragraph(Text(
                        "The exact solution is the ceiling of 3n/8. Since three and eight are "
                        + "coprime and three exceeds one, this refutes the conjecture."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("isgur-kuznetsov-tanny-2012-conjecture-3-3"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        var r = Id("r");
        var q = Id("q");
        var terms = Id("T");
        var constant = Id("c");
        var initial = Id("I");
        var integers = F.Seq(F.Mathbb, F.Grp(F.Id("Z")));
        var naturals = F.Seq(F.Mathbb, F.Grp(F.Id("N")));
        var admissible = Call("Admissible", r, q, terms, initial);
        var generates = Call("Generates", terms, constant, initial, r, q);
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("r", naturals), Bound("q", naturals), Bound("T", Call("List", Id("Term"))),
                Bound("c", integers), Bound("I", Call("List", integers))],
            new Formula.Logic(Parenthesized(new Formula.Logic(admissible, FormulaLogicOperator.And, generates)),
                FormulaLogicOperator.Implies, Equal(r, Num(1))));
    }

    private static Formula RecurrenceFormula()
    {
        var n = Id("n");
        var a = Subtract(Subtract(n, Call("B", Subtract(n, Num(1)))), Call("B", Subtract(n, Num(2))));
        var h = Subtract(Subtract(Subtract(n, Num(2)), Call("B", Subtract(n, Num(6)))),
            Call("B", Subtract(n, Num(7))));
        var first = Add(Call("B", a), Call("B", Subtract(a, Num(4))));
        var second = Add(Call("B", h), Call("B", Subtract(h, Num(4))));
        var integers = F.Seq(F.Mathbb, F.Grp(F.Id("Z")));
        return F.Disp(new Formula.BindMany(FormulaQuantifier.ForAll, [Bound("n", integers)],
            Equal(Call("B", n), Add(first, second))));
    }

    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);

    private static Formula Parenthesized(Formula formula) => F.Seq(F.Open, formula, F.Close);
}
