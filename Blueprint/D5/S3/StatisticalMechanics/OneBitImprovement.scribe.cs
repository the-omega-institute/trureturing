using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class OneBitImprovementDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/OneBitImprovement.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single segment rules out a uniform work improvement for every singleton memory engine.",
        H("Why one memory state cannot improve the worst-case work guarantee"),
        Blocks(
            Paragraph(Text(
                "Fix an alphabet of size d ≥ 2 and positive integers p and q. Each segment of length m = qp consists "
                + "of q consecutive words of length p. A tape contains J ≥ 1 segments. Write H for "
                + "the entropy of the empirical distribution of all Jq words, using natural "
                + "logarithms and assigning zero contribution to zero frequencies. For a single "
                + "segment b write H(b) for that entropy. The sum S of exp(−q H(b)) over the "
                + "M = dᵐ possible segments determines the memoryless benchmark log(S)/m.")),
            Paragraph(Text(
                "A finite cascade has at least one stage. Each stage acts for a fixed nonnegative "
                + "time on the current segment and its own memory coordinate. Its rate matrix "
                + "has nonnegative off-diagonal entries, zero row sums and detailed balance "
                + "with weights proportional to the exponential of minus the energy. Exponentiating "
                + "the time-scaled matrix gives the transition probabilities. A transition pays "
                + "the outgoing energy minus the incoming energy. The next segment replaces "
                + "the old one and retains the joint memory distribution.")),
            Paragraph(Text(
                "The predicate singletonImprovement(d,p,q) asks for one such cascade, a fixed "
                + "initial memory distribution and a positive margin. Each coordinate has positive "
                + "size and the product of the sizes is at most one. For every positive J and "
                + "every deterministic tape, its expected total work W must make "
                + "log(d) − H/p − W/(mJ) at most log(S)/m minus that same margin.")),
            Paragraph(Text(
                "When p = q = 1 and d = 2, a single segment has zero empirical entropy and "
                + "S = 2. A stage with zero energy and zero rates pays zero work. Its shortfall "
                + "therefore meets the benchmark exactly on both possible single segments.")),
            Describe.Lean(DescribeId.Create("singleton"), DeclarationHandle.Create(Prefix + "no_singleton"),
                H("A single-segment obstruction"), StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Every coordinate has size one. A stage can therefore be identified "
                        + "with a reversible transition on the segment alone. Compute the "
                        + "conditional expected remaining work backwards, starting with zero "
                        + "after the last stage. An exchange of two finite sums identifies "
                        + "this recursion with the forward update of distribution and work.")),
                    Paragraph(Text(
                        "For each incoming state apply Jensen’s inequality to the exponential "
                        + "of the expected energy increment plus continuation. Detailed balance "
                        + "turns the transition probability times the exponential of the increment "
                        + "into the reverse transition probability. Summing over incoming states "
                        + "removes that probability by the row-sum identity. Thus the sum of "
                        + "exponentials of conditional expected work is at most M.")),
                    Paragraph(Text(
                        "Assign each segment b probability exp(−q H(b))/S. If the expected "
                        + "work on each b exceeded the logarithm of the product of M and that probability, "
                        + "summing the exponentials would exceed M. At a segment where the "
                        + "inequality fails, the shortfall is at least log(S)/m. The requested "
                        + "positive margin already fails for J = 1."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var d = F.Id("d");
        var p = F.Id("p");
        var q = F.Id("q");
        var goal = new Formula.Apply(F.Id("singletonImprovement"), [d, p, q]);
        var body = Implies(Le(D(2), d),
            Implies(Lt(D(0), p), Implies(Lt(D(0), q), new Formula.Not(Parenthesized(goal)))));
        return Disp(All("d", All("p", All("q", body))));
    }

    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            Seq(Mathbb, Grp(F.Id("N"))), body);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
