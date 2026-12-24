using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class EvenClassBoundaryFillDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At a gap-class boundary, the suffix score equals the continuous count-hull minimum exactly when that boundary is optimal for all even radii.",
        H("Even-Radius Class-Boundary Probes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("even-class-boundary-fill"),
                DeclarationHandle.Create(Module + "EvenClassBoundaryFill.class_boundary_even_criterion"),
                H("Exact even-radius criterion and finite separation bound"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix natural margins L and R in the wall-free rectangular whole-source model. Reachable(D) means that at least one feasible original direction exists for the prescribed nearest distance D. "
                        + "Assume Reachable(D) and D at least the number k of bilateral axes. The supplied axis numbering e is arbitrary. "
                        + "Classes(n,m,g,e,beta) supplies the class-position bijection beta in that numbering, "
                        + "strictly increasing gaps g, positive class sizes m, and pointwise gap matching. "
                        + "The proof sorts by gap internally and composes the resulting class map back into e.")),
                    Paragraph(Text(
                        "The count hull C is the convex hull of nonnegative integer vectors p with p(j) at most m(j) "
                        + "and weighted count sum at least the capacity threshold at height 2D minus the base capacity. "
                        + "MinCost(q,C) says q belongs to C and minimizes the sum of the absolute signed class totals 2q(j) minus m(j). "
                        + "Put delta equal to that sum. SuffixMinima(u) means that for each boundary j from 0 through n, "
                        + "the least number of positives in the suffix from j onward is u(j) and is attained. "
                        + "S(j) is twice u(j) minus the number of axes in that suffix. Largest(a,S) says "
                        + "a is a boundary from 0 through n maximizing S.")),
                    Paragraph(Text(
                        "Step(r,a,v) gives an actual probe on the fine grid of width r+1 with minimum feasible-sign score v. "
                        + "Its aligned coordinates are zero before class a and r from class a onward. "
                        + "Since the doubled centered coordinates have the parity of r, this witness is asserted for even r. "
                        + "P(r) is the largest minimum feasible-sign score on the entire original grid.")),
                    Paragraph(Text(
                        "For a step probe its real linear score depends only on signed class totals. Projection to C "
                        + "transports the suffix lower bound. Lifting an integer count attaining u(a) gives equality, because "
                        + "the minimum of a linear functional on the direction hull equals the minimum on its generators. "
                        + "The same projection and lift identify delta with the attained minimum L1 norm of the direction hull.")),
                    Paragraph(Text(
                        "The real hull gives P(r) at most r times delta. The exact doubled tick identity and the "
                        + "uniform timing estimate give P(r) at least r times delta minus k. "
                        + "At equality of delta and S(a) the realized even-radius step meets the upper bound. "
                        + "At every natural radius r with r times the difference between delta and S(a) greater than k, "
                        + "P(r) strictly exceeds the scalar r times S(a). At even radii that scalar is the attained step score. "
                        + "If delta exceeds S(a), the strict gap holds for all sufficiently large even radii, "
                        + "so optimality at every even radius forces equality of the coefficients."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Module + "ClassCountFillRate")),
         DocumentEdge.Dependency.Create(GidRef.Create(Module + "CommonSuffixFill")),
         DocumentEdge.Dependency.Create(GidRef.Create(Module + "ComplementaryFillShift")),
         DocumentEdge.Dependency.Create(GidRef.Create(Module + "ConvexFillRate"))]));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Statement()
    {
        var e = F.Id("e");
        var beta = F.Id("beta");
        var n = F.Id("n");
        var m = F.Id("m");
        var g = F.Id("g");
        var u = F.Id("u");
        var p = F.Id("q");
        var r = F.Id("r");
        var a = F.Id("a");
        var j = F.Id("j");
        var k = F.Id("k");
        var distance = F.Id("D");
        var delta = F.DeltaLower;
        var score = Apply("S", a);
        var grid = Apply("P", r);
        var rate = Seq(r, score);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, F.Id("d"), Comma, Sp, k, Comma, Sp, F.Id("L"), Comma, Sp,
                F.Id("R"), Comma, Sp, e, Comma, Sp, distance, Comma, Sp,
                k, Sp, Le, Sp, distance, Sp, Land, Sp, Apply("Reachable", distance), Sp, Rightarrow),
            Seq(Exists, Sp, n, Comma, Sp, m, Comma, Sp, g, Comma, Sp, beta, Comma, Sp,
                Apply("Classes", n, m, g, e, beta), Sp, Land, Sp,
                Exists, Sp, p, Comma, Sp, Apply("MinCost", p, F.Id("C")), Sp, Land, Sp,
                Exists, Sp, u, Comma, Sp, Apply("SuffixMinima", u)),
            Seq(Land, Sp, Open, Exists, Sp, j, Sp, Le, Sp, n, Comma, Sp,
                Apply("Largest", j, F.Id("S")), Close),
            Seq(Land, Sp, Open, Forall, Sp, a, Sp, Le, Sp, n, Comma, Sp,
                Open, Forall, Sp, r, Comma, Sp, Apply("Even", r), Sp, Rightarrow, Sp,
                Apply("Step", r, a, rate), Close),
            Seq(Land, Sp, Open, Open, Forall, Sp, r, Comma, Sp, Apply("Even", r), Sp, Rightarrow, Sp,
                grid, Sp, Eq, Sp, rate, Close, Sp, Leftrightarrow, Sp, delta, Sp, Eq, Sp, score, Close),
            Seq(Land, Sp, Open, Forall, Sp, r, Comma, Sp, k, Sp, Lt, Sp,
                r, Open, delta, Minus, score, Close, Sp, Rightarrow, Sp, rate, Sp, Lt, Sp, grid, Close, Close)
        ]));
    }
}
