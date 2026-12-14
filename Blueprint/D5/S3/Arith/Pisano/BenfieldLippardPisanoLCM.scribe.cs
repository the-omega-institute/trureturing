using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Pisano;

internal sealed class BenfieldLippardPisanoLCMDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/benfieldlippard2025pisanozeros");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least positive rank and period of the K-Fibonacci recurrence obey least common "
            + "multiple laws for arbitrary positive moduli. Their quotient counts the zero residues "
            + "and gives a criterion for one zero in the combined period.",
        H("Rank, Period and Zero Counts of the K-Fibonacci Recurrence"),
        Blocks(
            Paragraph(Text("Write F(K, j) for the integer recurrence with initial values "
                + "zero and one and next term K times the preceding term plus the term before it. "
                + "The Lucas parameter pair modulo m is p = K and q = minus one. EntryPoint "
                + "is its least positive zero index and MatrixPeriod is the order of its "
                + "invertible companion matrix. Congruences are taken in the indicated residue ring.")),
            Node("rank", "The rank of apparition", "rank", Definition("rank", "entryPoint"),
                "The Lucas zero-index description supplies the rank.",
                DescribeRole.Definition),
            Node("period", "The period", "period", Definition("period", "matrixPeriod"),
                "The matrix powers determine the consecutive residues of the recurrence.",
                DescribeRole.Definition),
            Node("zero-count", "Zeros in the first period block", "omegaCount", CountDefinition(),
                "The half-open interval includes index zero and excludes the first return.",
                DescribeRole.Definition),
            Node("least-positive-rank-and-period", "Least positive zero index and shift",
                "rank_period_spec", Specification(),
                "Induction identifies the integer recurrence modulo m with the Lucas sequence. "
                    + "The first two values detect a period because the companion power is the "
                    + "identity exactly when those two values return to zero and one. A positive "
                    + "modulus gives a finite group of companion units, including at modulus one.",
                DescribeRole.Theorem),
            Node("rank-and-period-lcm", "Least common multiples of moduli", "rank_period_lcm",
                LcmLaw(),
                "A congruence modulo the least common multiple holds exactly when it holds "
                    + "modulo both moduli. Apply this to each zero index and to each shift. "
                    + "Both conditions are divisibility by the corresponding rank or period, "
                    + "so their conjunction is divisibility by its least common multiple. "
                    + "This proves the two laws stated in Theorem 4.3.",
                DescribeRole.Theorem),
            Node("zero-count-quotient", "The period-to-rank quotient", "omegaCount_eq_div",
                Quotient(),
                "The period is a zero index and therefore a multiple of the rank. Exactly "
                    + "one index in each consecutive block of rank-many indices is a multiple "
                    + "of the rank. This gives the quotient in Theorem 4.2.",
                DescribeRole.Theorem),
            Node("combined-zero-count", "The combined zero count", "omegaCount_lcm_eq",
                CombinedCount(),
                "Let a and b be the ranks modulo m and n, and let w be the zero count modulo n. "
                    + "If the zero count modulo m is one, the periods are a and w times b. "
                    + "The least common multiple laws for the periods and ranks give the quotient.",
                DescribeRole.Theorem),
            Node("single-zero-criterion", "When the combined period has one zero",
                "omegaCount_lcm_eq_one_iff", SingleZeroCriterion(),
                "Write v2 for the exponent of two in a positive integer. The denominator divides "
                    + "the numerator because b divides w times b. The quotient is one exactly "
                    + "when w times b divides the least common multiple of a and b. For w equal "
                    + "to two or four, all odd-prime exponents already fit. At two, the required "
                    + "exponent v2(b) + v2(w) exceeds v2(b), so the first rank must supply it. "
                    + "This answers Question 4.32 by taking even K and at least one even modulus. "
                    + "The criterion holds for all integer K and positive moduli, including "
                    + "overlapping moduli and modulus one.",
                DescribeRole.Theorem),
            Paragraph(Text("For K = 2 and moduli 4 and 10, the ranks are 4 and 6, the periods "
                + "are 4 and 12, and the zero indices in those periods are {0} and {0, 6}. "
                + "Modulo 20 the period is 12 with zero index {0}. For moduli 2 and 10, "
                + "the first rank and period are both 2, and the first period has zero index {0}. "
                + "The exponent of two in the first rank is then 1, below the required 2. "
                + "The combined modulus is 10 and its period has two zeros."))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Definition(string name, string lucasName)
    {
        var k = F.Id("K");
        var m = F.Id("m");
        return All([IntVar("K"), NatVar("m")],
            Equal(Call(name, k, m), Call(lucasName, Call("res", k, m), new Formula.Negate(D(1)))));
    }

    private static Formula CountDefinition()
    {
        var k = F.Id("K");
        var m = F.Id("m");
        var j = F.Id("j");
        var zeroIndices = SetOf(j, Call("Ico", D(0), Call("period", k, m)),
            Congruent(Call("F", k, j), D(0), m));
        return All([IntVar("K"), NatVar("m")],
            Equal(Call("omegaCount", k, m), Call("card", zeroIndices)));
    }

    private static Formula Specification()
    {
        var k = F.Id("K");
        var m = F.Id("m");
        var j = F.Id("j");
        var t = F.Id("t");
        var zeros = SetOf(j, Naturals(), And(Less(D(0), j),
            Congruent(Call("F", k, j), D(0), m)));
        var shifts = SetOf(t, Naturals(), And(Less(D(0), t), Par(All([NatVar("j")],
            Congruent(Call("F", k, Seq(j, Sp, Plus, Sp, t)), Call("F", k, j), m)))));
        return All([IntVar("K"), NatVar("m")], Implies(Less(D(0), m),
            Par(And(Call("IsLeast", zeros, Call("rank", k, m)),
                Call("IsLeast", shifts, Call("period", k, m))))));
    }

    private static Formula LcmLaw()
    {
        var k = F.Id("K");
        var m = F.Id("m");
        var n = F.Id("n");
        Formula Law(string name) => Equal(Call(name, k, Call("lcm", m, n)),
            Call("lcm", Call(name, k, m), Call(name, k, n)));
        return All([IntVar("K"), NatVar("m"), NatVar("n")], And(Law("rank"), Law("period")));
    }

    private static Formula Quotient()
    {
        var k = F.Id("K");
        var m = F.Id("m");
        return All([IntVar("K"), NatVar("m")], Implies(Less(D(0), m),
            Equal(Call("omegaCount", k, m), new Formula.Fraction(Call("period", k, m),
                Call("rank", k, m)))));
    }

    private static Formula CombinedCount()
    {
        var k = F.Id("K");
        var m = F.Id("m");
        var n = F.Id("n");
        var a = Call("rank", k, m);
        var b = Call("rank", k, n);
        var w = Call("omegaCount", k, n);
        var wb = new Formula.Binary(w, FormulaBinaryOperator.Multiply, b);
        return All([IntVar("K"), NatVar("m"), NatVar("n")],
            Implies(CountPremises(k, m, n),
                Equal(Call("omegaCount", k, Call("lcm", m, n)),
                    new Formula.Fraction(Call("lcm", a, wb), Call("lcm", a, b)))));
    }

    private static Formula SingleZeroCriterion()
    {
        var k = F.Id("K");
        var m = F.Id("m");
        var n = F.Id("n");
        var w = Call("omegaCount", k, n);
        var powersOfTwo = Par(new Formula.Logic(Equal(w, D(2)), FormulaLogicOperator.Or,
            Equal(w, D(4))));
        var needed = new Formula.Binary(Call("v2", Call("rank", k, n)),
            FormulaBinaryOperator.Add, Call("v2", w));
        var sufficient = new Formula.Relation(needed, FormulaRelationOperator.LessThanOrEqual,
            Call("v2", Call("rank", k, m)));
        return All([IntVar("K"), NatVar("m"), NatVar("n")],
            Implies(And(CountPremises(k, m, n), powersOfTwo),
                Par(new Formula.Logic(Equal(Call("omegaCount", k, Call("lcm", m, n)), D(1)),
                    FormulaLogicOperator.Iff, sufficient))));
    }

    private static Formula CountPremises(Formula k, Formula m, Formula n) =>
        And(And(Less(D(0), m), Less(D(0), n)), Equal(Call("omegaCount", k, m), D(1)));

    private static Formula SetOf(Formula v, Formula domain, Formula condition) =>
        Seq(OpenBrace, v, Sp, InMacro, Sp, domain, Sp, Mid, Sp, condition, CloseBrace);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula.BoundVariable IntVar(string name) =>
        new(FormulaIdentifier.Create(name), new Formula.Integers());

    private static Formula.BoundVariable NatVar(string name) =>
        new(FormulaIdentifier.Create(name), Naturals());

    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);

    private static Formula Congruent(Formula left, Formula right, Formula m) =>
        Seq(left, Sp, Equiv, Sp, right, Sp, Pmod, Grp(m));

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula And(Formula left, Formula right) => Seq(left, Sp, Land, Sp, right);

    private static Formula Implies(Formula left, Formula right) =>
        Seq(left, Sp, Rightarrow, Sp, right);
}
