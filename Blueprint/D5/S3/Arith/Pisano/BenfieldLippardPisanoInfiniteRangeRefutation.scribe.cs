using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Pisano;

internal sealed class BenfieldLippardPisanoInfiniteRangeRefutationDocument
    : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/benfieldlippard2025pisanozeros");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The (3, 4)-Fibonacci sequence has at most two zeros in any least eventual period "
            + "modulo any integer greater than one, refuting Conjecture 5.3(vi).",
        H("A Finite Range of Pisano Zero Counts Outside the Printed Cases"),
        Blocks(
            Node("fibonacci-recurrence", "The integer recurrence", "fib",
                RecurrenceFormula(),
                "Page 14 sets the initial values to zero and one. Each subsequent term is "
                    + "a times the preceding term plus b times the term before it.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("tail-period", "A period on a tail", "TailPeriod",
                TailPeriodFormula(),
                "The shift p is a period from index s onward if shifting any index at or after "
                    + "s by p preserves the residue modulo m.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("least-eventual-period", "The least eventual period", "IsLeastEventualPeriod",
                LeastEventualPeriodFormula(),
                "The period p is positive and works from some start. Its length is at most "
                    + "every other positive shift that works from any start. This makes "
                    + "the shortest-period convention on page 1 explicit for eventual tails.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("zero-count", "The number of zeros in the period block", "zeroCount",
                ZeroCountFormula(),
                "The count includes the index s and excludes s + p. An empty set of zero "
                    + "indices gives count zero, as stipulated on page 15. For a valid tail "
                    + "start and a least eventual period, moving the start later rotates "
                    + "the block of residues and preserves the count.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("outside-the-printed-cases", "The pairs covered by clause (vi)", "OutsidePrintedCases",
                OutsidePrintedCasesFormula(),
                "The exclusions are the cases (i) through (v) on page 15. The second set of "
                    + "pairs is covered by (i) when m equals two and by (ii) when m exceeds two. "
                    + "Case (v) uses the signed difference of the two absolute values.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("infinite-range-claim", "Conjecture 5.3(vi)", "claim",
                ClaimFormula(),
                "For each fixed integer pair outside the printed cases and every natural bound "
                    + "B, there must be a modulus greater than one whose least eventual period "
                    + "has more than B zeros. Unboundedness expresses infinitude of a set of "
                    + "natural numbers.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("infinite-range-refuted", "The uniform bound at (3, 4)", "result",
                Disp(new Formula.Not(F.Id("claim"))),
                "At (a, b) = (3, 4) the signed difference is minus one, and none of the other "
                    + "printed cases applies. For even m, every term after the initial zero "
                    + "is odd, and a repeating tail cannot start at the initial zero. For odd "
                    + "m, the identity 5 F(n) = 4^n - (-1)^n forces every zero index to be a "
                    + "multiple of the multiplicative order z of -4 modulo 5m. The shift 2z "
                    + "is a period from index zero, so the least eventual period has length at "
                    + "most 2z. Every such block contains at most two multiples of z. The "
                    + "modulus 5m permits integer cancellation of the factor 5, including "
                    + "when 5 divides m. The bound B = 2 refutes the claim.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("benfield-lippard-2025-pisano-infinite-range"),
                    ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        Formula formula, string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(Paragraph(Text(prose))),
            role, resolution);

    private static Formula RecurrenceFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var n = F.Id("n");
        var recurrence = All([NatVar("n")], Equal(
            Call("fib", a, b, Add(n, D(2))),
            Add(Product(a, Call("fib", a, b, Add(n, D(1)))),
                Product(b, Call("fib", a, b, n)))));
        return Disp(All([IntVar("a"), IntVar("b")], And(
            Equal(Call("fib", a, b, D(0)), D(0)),
            And(Equal(Call("fib", a, b, D(1)), D(1)), Par(recurrence)))));
    }

    private static Formula TailPeriodFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var m = F.Id("m");
        var s = F.Id("s");
        var p = F.Id("p");
        var n = F.Id("n");
        var body = All([NatVar("n")], Implies(AtMost(s, n),
            Congruent(Call("fib", a, b, Add(n, p)), Call("fib", a, b, n), m)));
        return Disp(All([IntVar("a"), IntVar("b"), NatVar("m"), NatVar("s"), NatVar("p")],
            Iff(Call("TailPeriod", a, b, m, s, p), Par(body))));
    }

    private static Formula LeastEventualPeriodFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var m = F.Id("m");
        var p = F.Id("p");
        var q = F.Id("q");
        var s = F.Id("s");
        var eventual = Some([NatVar("s")], Call("TailPeriod", a, b, m, s, p));
        var otherPeriod = Some([NatVar("s")], Call("TailPeriod", a, b, m, s, q));
        var minimum = All([NatVar("q")],
            Implies(Less(D(0), q), Implies(Par(otherPeriod), AtMost(p, q))));
        return Disp(All([IntVar("a"), IntVar("b"), NatVar("m"), NatVar("p")],
            Iff(Call("IsLeastEventualPeriod", a, b, m, p),
                Par(And(Less(D(0), p), And(Par(eventual), Par(minimum)))))));
    }

    private static Formula ZeroCountFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var m = F.Id("m");
        var s = F.Id("s");
        var p = F.Id("p");
        var n = F.Id("n");
        var zeros = Seq(OpenBrace, n, Sp, InMacro, Sp, Call("Ico", s, Add(s, p)),
            Sp, Mid, Sp, Congruent(Call("fib", a, b, n), D(0), m), CloseBrace);
        return Disp(All([IntVar("a"), IntVar("b"), NatVar("m"), NatVar("s"), NatVar("p")],
            Equal(Call("zeroCount", a, b, m, s, p), Call("card", zeros))));
    }

    private static Formula OutsidePrintedCasesFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var pair = Pair(a, b);
        var first = new Formula.SetLiteral([
            Pair(D(0), D(1)), Pair(D(1), D(0)), Pair(Negative(1), Negative(1)),
            Pair(Negative(2), Negative(1)), Pair(D(2), Negative(1))]);
        var second = new Formula.SetLiteral([
            Pair(Negative(1), D(0)), Pair(D(1), Negative(1)), Pair(D(0), Negative(1))]);
        var exceptional = new Formula.SetLiteral([Negative(2), Negative(1), D(0), D(1), D(2)]);
        var third = And(Equal(b, D(1)), NotEqual(a, D(0)));
        var fourth = And(Equal(b, Negative(1)), new Formula.Not(Member(a, exceptional)));
        var difference = Seq(new Formula.Absolute(a), Sp, Minus, Sp, new Formula.Absolute(b));
        var fifth = And(NotEqual(b, D(1)), And(NotEqual(b, Negative(1)), Equal(difference, D(1))));
        var excluded = Or(Member(pair, first),
            Or(Member(pair, second), Or(Par(third), Or(Par(fourth), Par(fifth)))));
        return Disp(All([IntVar("a"), IntVar("b")],
            Iff(Call("OutsidePrintedCases", a, b), new Formula.Not(Par(excluded)))));
    }

    private static Formula ClaimFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var bound = F.Id("B");
        var m = F.Id("m");
        var s = F.Id("s");
        var p = F.Id("p");
        var witness = Some([NatVar("m"), NatVar("s"), NatVar("p")],
            And(Less(D(1), m), And(Call("IsLeastEventualPeriod", a, b, m, p),
                And(Call("TailPeriod", a, b, m, s, p),
                    Less(bound, Call("zeroCount", a, b, m, s, p))))));
        var body = All([IntVar("a"), IntVar("b")],
            Implies(Call("OutsidePrintedCases", a, b), All([NatVar("B")], witness)));
        return Disp(Iff(F.Id("claim"), Par(body)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula.BoundVariable IntVar(string name) =>
        new(FormulaIdentifier.Create(name), new Formula.Integers());

    private static Formula.BoundVariable NatVar(string name) =>
        new(FormulaIdentifier.Create(name), Seq(Mathbb, Grp(F.Id("N"))));

    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);

    private static Formula Some(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists, [.. variables], body);

    private static Formula Pair(Formula first, Formula second) => Par(Seq(first, Comma, Sp, second));

    private static Formula Par(Formula value) => Seq(Open, value, Close);

    private static Formula Negative(byte value) => new Formula.Negate(D(value));

    private static Formula Add(Formula left, Formula right) => Seq(left, Sp, Plus, Sp, right);

    private static Formula Product(Formula left, Formula right) => Seq(left, Sp, Cdot, Sp, right);

    private static Formula Congruent(Formula left, Formula right, Formula modulus) =>
        Seq(left, Sp, Equiv, Sp, right, Sp, Pmod, Grp(modulus));

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula NotEqual(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Member(Formula value, Formula set) =>
        new Formula.Relation(value, FormulaRelationOperator.MemberOf, set);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
}
