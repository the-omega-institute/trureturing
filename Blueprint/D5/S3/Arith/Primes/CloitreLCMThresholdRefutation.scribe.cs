using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes;

internal sealed class CloitreLCMThresholdRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/cloitre2026primeslcm");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least permanent 1-hit stock threshold at modulus two is four.",
        H("Cloitre's permanent 1-hit stock threshold"),
        Blocks(
            Node("eligiblePrimes", "Eligible primes", EligibleFormula(),
                "Definition 3.5 counts primes up to and including m, excludes 3, and requires "
                + "the residue −1 modulo p. Divisibility of q+1 expresses that residue.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("stock", "The 1-hit stock", StockFormula(),
                "The stock is the cardinality of the eligible finset. Each eligible prime contributes one.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("Admissible", "Permanent threshold admissibility", AdmissibleFormula(),
                "Definition 5.1 takes the least positive t for which every checkpoint "
                + "p^k−1 with k at least t has stock at least k.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The universal threshold bound", ClaimFormula(),
                "Section 7.4 asks whether the least threshold is at most three for all primes. "
                + "This is equivalent to each prime having an admissible threshold at most three.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("admissible_two_iff", "The least threshold at two is four",
                Disp(All("t", Iff(Apply("Admissible", D(2), F.Id("t")), Le(D(4), F.Id("t"))))),
                "At exponent three the eligible primes are 5 and 7. At exponent four they are "
                + "5, 7, 11 and 13. For each k ≥ 4, Bertrand's postulate at 2^k−1 gives a prime "
                + "strictly above that checkpoint and at most 2(2^k−1), strictly below the next "
                + "checkpoint. This prime exceeds 3 and is odd, so it is eligible at the next "
                + "checkpoint. The earlier eligible primes remain, giving strict finset inclusion "
                + "and at least one additional hit. Induction proves the stock bound for every "
                + "k ≥ 4, establishing the value listed as a numerical candidate in Remark 5.4.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("result", "The universal bound fails at two", Disp(new Formula.Not(F.Id("claim"))),
                "For p=2, every proposed threshold at most three requires at least three hits "
                + "at exponent three, where the stock is two.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cloitre-2026-lcm-permanent-threshold-three"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("cloitre-lcm-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
            provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula EligibleFormula()
    {
        var p = F.Id("p");
        var m = F.Id("m");
        var q = F.Id("q");
        var eligible = And(Le(q, m), And(Apply("Prime", q), And(NotEqual(q, D(3)),
            new Formula.Relation(p, FormulaRelationOperator.Divides, Add(q, D(1))))));
        return Disp(All("p", All("m", All("q", Iff(
            new Formula.Relation(q, FormulaRelationOperator.MemberOf, Apply("eligiblePrimes", p, m)),
            eligible)))));
    }

    private static Formula StockFormula()
    {
        var p = F.Id("p");
        var m = F.Id("m");
        return Disp(All("p", All("m", Equal(Apply("stock", p, m),
            Apply("card", Apply("eligiblePrimes", p, m))))));
    }

    private static Formula AdmissibleFormula()
    {
        var p = F.Id("p");
        var t = F.Id("t");
        var k = F.Id("k");
        var checkpoint = new Formula.Binary(new Formula.Power(p, k), FormulaBinaryOperator.Subtract, D(1));
        return Disp(All("p", All("t", Iff(Apply("Admissible", p, t), And(Le(D(1), t),
            All("k", Imp(Le(t, k), Le(k, Apply("stock", p, checkpoint)))))))));
    }

    private static Formula ClaimFormula()
    {
        var p = F.Id("p");
        var t = F.Id("t");
        return Disp(Iff(F.Id("claim"), All("p", Imp(Apply("Prime", p),
            Bind(FormulaQuantifier.Exists, "t", And(Le(t, D(3)), Apply("Admissible", p, t)))))));
    }

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula body) => Bind(FormulaQuantifier.ForAll, name, body);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), Seq(Mathbb, Grp(F.Id("N"))), body);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Iff(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Imp(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula And(Formula left, Formula right) => Logic(left, FormulaLogicOperator.And, right);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), op, Seq(Open, right, Close));
}
