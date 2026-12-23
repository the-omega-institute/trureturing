using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Congruence.IntegerComplexity;

internal sealed class ZhangQuestion5Document : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Arith/Congruence/IntegerComplexity/ZhangQuestion5.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/zhang2024lcomplexity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two optimal representations of eleven give different complexity behavior under replacement.",
        H("Replacing ones by twos in Zhang’s Question 5"),
        Blocks(
            Paragraph(Text(
                "Zhang asks on page 11 whether replacing every literal one by two in a restricted "
                + "optimal expression always preserves the minimum leaf count. The same expression "
                + "tree is evaluated at two. The minimum for each resulting value is taken over "
                + "all expressions using twos.")),
            Node("Admissible", "Restricted optimal representations", AdmissibleFormula(),
                "An expression for n evaluates to n at base one and has the unrestricted minimum "
                + "number of leaves. In each block of connected addition nodes, at most three "
                + "summands are literal ones. Multiplication separates additive blocks.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The equality asked in Question 5", ClaimFormula(),
                "The proposed equality quantifies over every positive natural number and every "
                + "admissible expression for it. The base-two complexity of the replacement value "
                + "would have to equal the base-one complexity of the original number.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("both_behaviors_at_eleven", "Two exact witnesses at eleven", WitnessesFormula(),
                "Both expressions use eight ones and meet the additive-block restriction. "
                + "The expression (1+1+1)(1+1+1)+(1+1) gives 40 after replacement, whose "
                + "base-two complexity is six. The expression (1+1)((1+1)(1+1)+1)+1 gives 74, "
                + "whose base-two complexity is eight. The exact spectra certify the three minima "
                + "by testing attainable values at each leaf count through the first hit. "
                + "Positive subexpression values permit pruning above 74. At this same integer, "
                + "the choice of expression determines whether equality holds.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("question5_refuted", "Strict refutation of the universal equality",
                new Formula.Not(Named("claim")),
                "The first witness is admissible at eleven, and its replacement has minimum "
                + "leaf count six, strictly below the original minimum of eight. "
                + "The pair of witnesses gives a partial answer to the paper’s follow-up.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("zhang-2024-l-complexity-question-5"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
        DescribeId.Create("zhang-l-complexity-q5-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name),
        H(title),
        StatementSource.FromAuthor(Disp(formula)),
        provenance,
        Blocks(Paragraph(Text(prose))),
        role,
        resolution);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Named(name), [.. arguments]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
    private static Formula ReplacementComplexity(Formula expression) =>
        Call("complexity", D(2), Parenthesized(Call("value", D(2), expression)));

    private static Formula AdmissibleFormula()
    {
        var n = F.Id("n");
        var e = F.Id("e");
        var leaves = new Formula.Apply(Seq(Named("Expr"), Dot, Named("leaves")), [e]);
        var conditions = And(Eq(Call("value", D(1), e), n),
            And(Eq(leaves, Call("complexity", D(1), n)),
                Eq(Call("respectsAdditiveBlockLimit", e), Named("true"))));
        return All("n", Named("Nat"), All("e", Named("Expr"),
            new Formula.Logic(Call("Admissible", n, e), FormulaLogicOperator.Iff,
                Parenthesized(conditions))));
    }

    private static Formula ClaimFormula()
    {
        var n = F.Id("n");
        var e = F.Id("e");
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        var equality = Eq(ReplacementComplexity(e), Call("complexity", D(1), n));
        var assertion = All("n", Named("Nat"), All("e", Named("Expr"),
            Implies(positive, Implies(Call("Admissible", n, e), equality))));
        return new Formula.Logic(Named("claim"), FormulaLogicOperator.Iff,
            Parenthesized(assertion));
    }

    private static Formula WitnessesFormula()
    {
        var eleven = D(1, 1);
        var violating = Named("violatingExpr");
        var preserving = Named("preservingExpr");
        return And(Call("Admissible", eleven, violating),
            And(Call("Admissible", eleven, preserving),
                And(Eq(Call("value", D(2), violating), D(4, 0)),
                    And(Eq(Call("value", D(2), preserving), D(7, 4)),
                        And(Eq(Call("complexity", D(1), eleven), D(8)),
                            And(Eq(ReplacementComplexity(violating), D(6)),
                                Eq(ReplacementComplexity(preserving), D(8))))))));
    }
}
