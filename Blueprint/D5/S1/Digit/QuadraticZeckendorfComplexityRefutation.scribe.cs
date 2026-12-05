using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit;

internal sealed class QuadraticZeckendorfComplexityRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Zeckendorf parity word along squares has maximum order complexity "
            + "at least a constant times the cube root of the prefix length.",
        H("Maximum order complexity along squares"),
        Blocks(
            Paragraph(Text(
                "Jamet, Popoli and Stoll state Conjecture 3 on page 18 of arXiv:2106.09959v1. "
                    + "Definition 1 uses the least positive number of inputs of a feedback "
                    + "polynomial over the field with two elements, with separate values zero "
                    + "and N minus one for the two constant-history cases. The sampled bit is "
                    + "the parity of the number of occupied indices in the canonical "
                    + "Zeckendorf expansion. In the lower bound, phi is the golden "
                    + "ratio (1 + sqrt(5))/2.")),
            Describe.Lean(
                DescribeId.Create("quadratic-zeckendorf-complexity-lower"),
                DeclarationHandle.Create(Prefix + "square_complexity_lower"),
                H("A cube-root lower bound"),
                StatementSource.FromAuthor(LowerBound()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For even a at least eight, the histories starting at Lucas indices "
                        + "3a+2 and 3a+6 have equal counts of occupied Fibonacci indices "
                        + "for every offset below F_a. The lower part, the Lucas multiple "
                        + "and the upper part of each square have separated supports. The "
                        + "relative digits of the Lucas multiple translate with its center, "
                        + "as in Stoll's Proposition 2.5. At offset L_a the canonical "
                        + "supports have nine and ten indices. The first unequal successor "
                        + "precludes a feedback polynomial of any length up to F_a. Prefix "
                        + "monotonicity and the growth of the Lucas indices give the bound "
                        + "for every N at least L_30 + L_8 + 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("jps-conjecture-three-refuted"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The polynomial subsequence conjecture is false"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The claim asks for positive lower and upper constants at exponent "
                        + "1/(2d) for every integer polynomial of degree d at least two "
                        + "that maps the natural numbers to themselves. The monic polynomial "
                        + "X squared is admissible. Its cube-root lower bound eventually "
                        + "exceeds every constant multiple of the fourth root, contradicting "
                        + "the proposed upper bound."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("zeckendorf-polynomial-maximum-order-complexity"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula LowerBound()
    {
        var n = F.Id("N");
        var third = new Formula.Fraction(D(1), D(3));
        var scale = new Formula.Binary(
            new Formula.Power(D(5), third), FormulaBinaryOperator.Multiply,
            new Formula.Power(F.Id("phi"), D(6)));
        var lower = new Formula.Fraction(new Formula.Power(n, third), scale);
        var m = new Formula.Apply(F.Id("M"), [F.Id("b"), n]);
        var threshold = new Formula.Apply(F.Id("prefixLength"), [D(8)]);
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create("N"), Seq(Mathbb, Grp(F.Id("N"))))],
            new Formula.Logic(new Formula.Relation(threshold, FormulaRelationOperator.LessThanOrEqual, n),
                FormulaLogicOperator.Implies,
                new Formula.Relation(lower, FormulaRelationOperator.LessThan, m))));
    }
}
