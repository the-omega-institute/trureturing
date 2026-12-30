using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class OneBitEvidenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/OneBitEvidence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minority segments force a quantitative empirical entropy gap.",
        H("How a single binary distinction forces an entropy gain"),
        Blocks(
            Paragraph(Text(
                "Let A be a finite alphabet with decidable equality and B an arbitrary type "
                + "of segments. Fix positive integers q and J. A reader assigns q observations "
                + "in A to each segment. Choose a distinguished symbol a in A and any sequence "
                + "of J segments. Repeated segments are allowed. "
                + "DecidableEq(A) and Fintype(A) mean that the corresponding instances are supplied.")),
            Paragraph(Text(
                "Write tᵢ(c) for the number of occurrences of c in segment i divided by q. "
                + "The pooled frequency of c is the average of tᵢ(c) over all J segments. "
                + "For a frequency vector t, its entropy is −∑c t(c) log t(c), using natural "
                + "logarithms and assigning zero contribution to a zero frequency.")),
            Paragraph(Text(
                "Give segment i the label yᵢ = 1 when tᵢ(a) = 1 and yᵢ = 0 otherwise. "
                + "Write K = ∑ᵢ yᵢ and k = min(K, J − K). Thus k/J is the fraction of "
                + "segments in the smaller class, with either class eligible in a tie.")),
            Paragraph(Text(
                "In the statement, Reader(B,q,A) means B → Fin q → A and Tape(J,B) means "
                + "Fin J → B. H(read,J,input) denotes pooled entropy. S(read,J,input) "
                + "denotes ∑ᵢ H(read,1,fun _ => input i). K(read,a,J,input) denotes the "
                + "label sum above. The functions div, mul and sub denote real division, "
                + "multiplication and subtraction, with natural numbers converted to reals.")),
            Describe.Lean(DescribeId.Create("empirical_slack"),
                DeclarationHandle.Create(Prefix + "empirical_slack"),
                H("The entropy gain forced by the minority class"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Put xᵢ = tᵢ(a). Whenever xᵢ differs from one, at most q − 1 "
                        + "observations equal a. Consequently every pair with different "
                        + "labels satisfies |xᵢ − xⱼ| ≥ 1/q. For all pairs we obtain "
                        + "(yᵢ − yⱼ)² ≤ q²(xᵢ − xⱼ)².")),
                    Paragraph(Text(
                        "There are 2K(J − K) ordered pairs with different labels. "
                        + "Expanding the squared differences gives "
                        + "∑ᵢ∑ⱼ(xᵢ − xⱼ)² = 2J² Var(x), where variance uses denominator J. "
                        + "Hence q²J² Var(x) ≥ K(J − K) = k(J − k) ≥ kJ/2.")),
                    Paragraph(Text(
                        "The function −u log u + u²/2 is continuous on [0,1] and has "
                        + "second derivative 1 − 1/u ≤ 0 in the interior. Jensen’s inequality "
                        + "therefore bounds each coordinate’s entropy gain below by half "
                        + "its variance. Summing and retaining the distinguished coordinate "
                        + "gives H − S/J ≥ Var(x)/2 ≥ k/(4Jq²). Multiplication by q yields "
                        + "the stated bound, including k = 0."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var A = F.Id("A");
        var B = F.Id("B");
        var q = F.Id("q");
        var read = F.Id("read");
        var a = F.Id("a");
        var J = F.Id("J");
        var input = F.Id("input");

        var type = F.Id("Type");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var reader = new Formula.Apply(F.Id("Reader"), [B, q, A]);
        var tape = new Formula.Apply(F.Id("Tape"), [J, B]);
        var decidable = new Formula.Apply(F.Id("DecidableEq"), [A]);
        var finite = new Formula.Apply(F.Id("Fintype"), [A]);

        var K = new Formula.Apply(F.Id("K"), [read, a, J, input]);
        var minority = new Formula.Apply(F.Id("min"), [K, Sub(J, K)]);
        var pooled = new Formula.Apply(F.Id("H"), [read, J, input]);
        var sum = new Formula.Apply(F.Id("S"), [read, J, input]);

        var lhs = Div(Div(minority, J), Mul(D(4), q));
        var rhs = Mul(q, Sub(pooled, Div(sum, J)));
        var conclusion = Le(lhs, rhs);

        var samples = All("J", nat,
            Implies(Lt(D(0), J),
                All("input", tape, conclusion)));

        var observations = All("read", reader,
            Implies(Lt(D(0), q),
                All("a", A, samples)));

        var assumptions = Implies(decidable,
            Implies(finite, observations));

        return Disp(All("A", type,
            All("B", type,
                All("q", nat, assumptions))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            domain, body);

    private static Formula Div(Formula a, Formula b) =>
        new Formula.Apply(F.Id("div"), [a, b]);

    private static Formula Mul(Formula a, Formula b) =>
        new Formula.Apply(F.Id("mul"), [a, b]);

    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Apply(F.Id("sub"), [a, b]);

    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);

    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
