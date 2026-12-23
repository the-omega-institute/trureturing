using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Buchweitz;

internal sealed class BuchweitzProfileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cap multiplicities for a prescribed signed excess profile and a nonpositive tail.",
        H("Inverse finite differences and cap multiplicities"),
        Blocks(
            Paragraph(Text("Let M=(2N)! and let the desired signed value at order n be 1−M·missing(n), where missing(n) is zero at n=1 and at every true entry of the Boolean indicator, and one elsewhere. Write Δ(n) for the difference of the desired values at n and n−1.")),
            Node("slope", "The linear coefficient", DescribeRole.Definition,
                "The integer coefficient subtracted per additional summand is 2+2NM. The factorial M is divisible by each odd denominator 2n−1 for 2 ≤ n ≤ N."),
            Node("W", "The cap threshold counts", DescribeRole.Definition,
                "For 2 ≤ n ≤ N the threshold count W(N,T,n) is (2NM+Δ(n))/(2n−1)−1 in the integers. It is zero outside that interval. For a cap of height at least n, the change of its truncated square at order n is 2n−1."),
            Node("W_nonneg", "Nonnegative threshold counts", DescribeRole.Theorem,
                "For every Boolean indicator and every n ≥ 2, the integer threshold count is nonnegative."),
            Node("depthTwoBudget", "The depth-two inequality", DescribeRole.Theorem,
                "For N ≥ 2 and any indicator, the slope minus 2·(W(N,T,2)+3) is at least two in the integers."),
            Node("H", "The square profile", DescribeRole.Definition,
                "The low block contributes (min(n,2N−1)+1)². For each j from 2 through N the contribution is min(n,j)² times W(N,T,j)−W(N,T,j+1). The profile is integer-valued."),
            Node("beta", "The signed profile", DescribeRole.Definition,
                "From H(N,T,n) subtract both 3+W(N,T,2) and the product of the slope with n−1 in the integers."),
            Node("beta_tail_nonpos", "Nonpositivity above N", DescribeRole.Theorem,
                "If N ≥ 2 and n > N, the signed profile is nonpositive, regardless of the indicator. The cap contributions are constant after N. The remaining low block grows up to saturation at a rate bounded by the subtracted linear slope."),
            Node("finite_target", "Exact positive support", DescribeRole.Theorem,
                "Let N ≥ 2 and let T be a finite set of natural numbers contained in [2,N]. For every natural n, the conjunction that n ≥ 2 and that the signed profile for the membership indicator of T is positive holds exactly when n belongs to T. This includes the empty target."),
            Node("cap", "Individual cap heights", DescribeRole.Definition,
                "Use one column for each index h below the natural value of W(N,T,2). Its height is the largest j in [2,N] whose threshold count exceeds h, with the natural supremum convention for an empty set."),
            Node("cap_bounds", "Range of the cap heights", DescribeRole.Theorem,
                "Every indexed cap has height between 2 and N, inclusive. A cap of height exactly j comes from the columns counted at j and absent at j+1."),
            Node("fringe_profile", "Realization of the square profile", DescribeRole.Theorem,
                "For N ≥ 2 put R=2N−1 and b=2R+1. Choose a ≥ (K+1)b, where K is the natural value of W(N,T,2). At every natural order n, the integer cardinality of the iterated sumset of the fringe with these caps, restricted to points below (R+1)a, equals H(N,T,n).")),
        edges: [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe"))]));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string commentary) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(commentary))), role);
}
