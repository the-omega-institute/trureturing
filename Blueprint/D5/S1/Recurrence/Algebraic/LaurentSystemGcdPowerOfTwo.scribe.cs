using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic;

internal sealed class LaurentSystemGcdPowerOfTwoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/svinin2026laurent");
    private static Formula Nat => F.Seq(F.Mathbb, F.Grp(Id("N")));
    private static Formula Rat => F.Seq(F.Mathbb, F.Grp(Id("Q")));
    private static Formula Sequence(Formula output) => F.Seq(Nat, F.To, output);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula Claim()
    {
        Formula x = Id("x"), y = Id("y"), n = Id("n");
        Formula source = Call("IsSourcePair", x, y);
        Formula integer = All("n", Nat, And(
            Equal(Call("den", Call("x", n)), Num(1)), Equal(Call("den", Call("y", n)), Num(1))));
        Formula power = All("n", Nat, Equal(Call("g", x, y, n), new Formula.Power(Num(2), Call("e", n))));
        Formula monotone = All("n", Nat,
            new Formula.Relation(Call("e", n), FormulaRelationOperator.LessThanOrEqual, Call("e", Add(n, Num(1)))));
        return And(Exists("x", Sequence(Rat), Exists("y", Sequence(Rat), source)),
            All("x", Sequence(Rat), All("y", Sequence(Rat),
                new Formula.Logic(source, FormulaLogicOperator.Implies,
                    And(integer, Exists("e", Sequence(Nat), And(power, monotone)))))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Forward coupled recurrences and gcd in Svinin's integer example.",
        H("Svinin's Section 6 gcd conjecture"),
        Blocks(
            Definition("IsSourcePair", "The source equations", AssessedProvenance.FromLiterature(Source),
                "Both sequences are positive rationals at every natural index. Their initial triples "
                + "are (1, 1, 2) and (1, 1, 3). Equation (0.2) reads "
                + "x(n)y(n+3) = 4x(n+1)y(n+2) + 2x(n+2)y(n+1) and "
                + "y(n)x(n+3) = 4y(n+1)x(n+2) + y(n+2)x(n+1)."),
            Definition("g", "The gcd of the reduced numerators", AssessedProvenance.FromRepo(),
                "Take the natural gcd of the absolute values of the reduced numerators. "
                + "For integer-valued arguments this is the ordinary integer gcd."),
            Definition("claim", "The forward gcd assertion", AssessedProvenance.FromLiterature(Source),
                "The statement asserts a positive source pair exists and makes the integrality "
                + "and gcd claims for every such pair at all natural indices, including zero."),
            Describe.Lean(DescribeId.Create("svinin-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Integrality and nondecreasing gcd exponents"), StatementSource.FromAuthor(F.Disp(Claim())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Division by positive terms constructs the forward rational pair. "
                        + "The ratio v(n) = x(n)y(n+1)/(y(n)x(n+1)) preserves the first integral 39/2. "
                        + "The scalar Somos-5 recurrence with coefficients 14 and 87 gives the two integral "
                        + "terms at index 5 from their initial quintuples.")),
                    Paragraph(Text("The five-step rational formulas exchange the residue classes "
                        + "(1, 3) and (3, 1) for (v(n), 2v(n+1)) modulo 8. The resulting ten-periodic "
                        + "valuation recurrence gives quadratic formulas for the two term valuations. "
                        + "Both are nonnegative. Their pointwise minimum is nondecreasing.")),
                    Paragraph(Text("Over an integral prefix the coupled equations exclude common zeros modulo "
                        + "every odd prime other than 7 and exclude adjacent zeros in either component. "
                        + "Earlier equations supply a multiplier coprime to the prime when the next update "
                        + "would divide by a nonunit. Modulo 7 both updates and both unit conditions hold "
                        + "at all 36 cyclic indices, including the wraparound windows. The initial triples "
                        + "and division by units identify the integral prefix with this cycle. These facts "
                        + "and the nonnegative 2-adic valuations extend "
                        + "integrality by induction. They also give the gcd's prime support."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("svinin-2026-forward-gcd"), ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string name, string title, AssessedProvenance provenance, string statement) =>
        Describe.Lean(DescribeId.Create("svinin-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            provenance, Blocks(Paragraph(Text(statement))), DescribeRole.Definition);
}
