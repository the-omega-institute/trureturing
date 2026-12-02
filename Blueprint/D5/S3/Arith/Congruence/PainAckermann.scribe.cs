using static StrataLint.Scribe.DefinitionDsl;
using L = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Congruence;

internal sealed class PainAckermannDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Congruence/PainAckermann.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/pain2026modularackermann");

    public DocumentDefinition Create()
    {
        var modulus = Id("N");
        var k = Id("k");
        var m = Id("m");
        var n = Id("n");
        var threshold = Id("tau");
        var cutoff = Sub(k, Num(3));
        var power = TwoPow(k);
        var residue = Sub(power, Num(3));
        var value = Row(power, m, n);
        var absorbed = Equal(value, residue);

        return DocumentDefinition.Create(ScribeNode.Create(
            "The modular Ackermann map modulo two to the k has least uniform absorption threshold k minus three for depths at least three.",
            H("Universal threshold absorption for the modular Ackermann map"),
            Blocks(
                Node("row", "The modular Ackermann recursion",
                    Recurrence(modulus, m, n),
                    "A(N, m, n) is the natural-valued map at modulus N, depth m and input n. "
                    + "rem(a, N) denotes the natural remainder. Definition 2.1 uses N at least two. "
                    + "The Lean definition is total on naturals and the conjecture uses only N at least eight.",
                    DescribeRole.Definition),
                Node("row_three", "The depth-three row",
                    All("N", All("n", Equal(Row(modulus, Num(3), n),
                        Remainder(Sub(TwoPow(Add(n, Num(3))), Num(3)), modulus)))),
                    "The first two rows are the residues "
                    + "of n + 2 and 2n + 3. The third starts at the residue of five and sends its "
                    + "previous output r to the residue of 2r + 3.",
                    DescribeRole.Theorem),
                Node("row_threshold", "Growth below the threshold and absorption above it",
                    All("k", All("m", Implies(And(Le(Num(3), k), Le(Num(3), m)),
                        And(All("n", Implies(Lt(n, cutoff), Lt(n, value))),
                            All("n", Implies(Le(cutoff, n), absorbed)))))),
                    "At depth three, the exponential formula gives strict growth below k minus three "
                    + "and the residue c = 2^k minus three at and above that threshold. "
                    + "Write h = k minus three. Any row f with both properties satisfies "
                    + "f(x) >= min(x + 1, c). Starting from one, t iterations reach at least "
                    + "min(t + 1, c). The next row at n is the (n + 1)-st iterate. For n >= h the "
                    + "n-th iterate is already at least h, so the last step yields c. For n < h, "
                    + "the bound at the (n + 1)-st iterate yields strict growth.",
                    DescribeRole.Theorem),
                Node("least_threshold", "The least threshold uniform in depth",
                    All("k", All("tau", Implies(Le(Num(3), k),
                        new Formula.Logic(
                            All("m", Implies(Le(Num(3), m),
                                All("n", Implies(Le(threshold, n), absorbed)))),
                            FormulaLogicOperator.Iff, Le(cutoff, threshold))))),
                    "If a natural threshold tau is below k minus three, the row at depth three "
                    + "and input tau has residue 2^(tau + 3) minus three, strictly below the "
                    + "absorption value. For k = 3 the least threshold is zero. "
                    + "The sharpness is for one threshold that works at every depth at least three.",
                    DescribeRole.Theorem),
                Node("pain_conjecture_2_5", "Pain's Conjecture 2.5",
                    All("k", Implies(Le(Num(3), k), All("m", Implies(Le(Num(3), m),
                        Bind(FormulaQuantifier.Exists, "tau",
                            And(Le(threshold, k), All("n", Implies(Le(threshold, n), absorbed)))))))),
                    "Choose tau = k minus three at every depth. The input n ranges over all "
                    + "natural numbers, including values at least the modulus.",
                    DescribeRole.Theorem,
                    new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("pain-modular-ackermann-conjecture-2-5"), ResolutionKind.Proved))),
            []));
    }

    private static DocumentBlock Node(string name, string heading, Formula statement, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("pain-ackermann-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(heading),
            StatementSource.FromAuthor(L.Disp(statement)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Recurrence(Formula modulus, Formula depth, Formula input)
    {
        var nextDepth = Add(depth, Num(1));
        var nextInput = Add(input, Num(1));
        return All("N", And(
            All("n", Equal(Row(modulus, Num(0), input), Remainder(nextInput, modulus))),
            All("m", And(
                Equal(Row(modulus, nextDepth, Num(0)), Row(modulus, depth, Num(1))),
                All("n", Equal(Row(modulus, nextDepth, nextInput),
                    Row(modulus, depth, Row(modulus, nextDepth, input))))))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), L.Seq(L.Mathbb, L.Grp(L.Id("N"))), body);

    private static Formula All(string name, Formula body) => Bind(FormulaQuantifier.ForAll, name, body);
    private static Formula Row(Formula modulus, Formula depth, Formula input) =>
        Call("A", modulus, depth, input);
    private static Formula Remainder(Formula value, Formula modulus) => Call("rem", value, modulus);
    private static Formula TwoPow(Formula exponent) => new Formula.Power(Num(2), exponent);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
