using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.LeeYang;

internal sealed class PhysicalPathWeightsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/LeeYang/PhysicalPathWeights.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/StatisticalMechanics/fiolmartinezmontoyariosfukelman2020quiver");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The physical all-vertex weights on a two-edge path have unit-circle zeros whenever the smaller edge total is two.",
        H("Physical boundary family at tau=-1"),
        Blocks(
            Node("endpointFactor", "Endpoint factorial factor", DescribeRole.Definition,
                "The endpoint factor at a natural number t is (2t)!/((t-1)!t!), "
                + "with factorials cast to the real numbers before division."),
            Node("vertexFactor", "The full vertex factor", DescribeRole.Definition,
                "For a list of incident endpoint parts of total mass d and length alpha, "
                + "the vertex factor is (d-1)!/(d-alpha+2)! times the product of their "
                + "endpoint factors. This is equation (2.15); on physical splits every "
                + "part is positive and the natural subtractions have their integer meaning."),
            Node("physicalWeight", "Both edge factors and all three vertex factors", DescribeRole.Definition,
                "For totals a,b and split k, multiply choose(2a,2k(0)) and choose(2b,2k(1)) "
                + "by the vertex factors at [k(0)], [a-k(0),b-k(1)], and [k(1)]. "
                + "Thus both degree-one leaves and the degree-two centre are retained. "
                + "The native path is 0 -> 1 <- 2; its source endpoints receive k, "
                + "opposite to the arrows used in the paper. The all-vertex interpretation "
                + "uses the explicit construction preceding (2.16) and its products over "
                + "m+1 vertices. The product limit m printed in (2.31) is read accordingly; "
                + "no published erratum is asserted."),
            Node("boundaryWeight", "The cancelled boundary sequence", DescribeRole.Definition,
                "The sequence is 12 choose(2b,b) choose(b,l) choose(b,l+1)/(b+1-l). "
                + "For 1<=l<b every binomial factor and the denominator are positive."),
            Node("boundary_weight_cancellation", "Exact all-vertex cancellation", DescribeRole.Theorem,
                "For every 1<=l and l+1<=b, the physical weight at totals (2,b) and split "
                + "(1,l) equals the boundary sequence. Write f(t) for the endpoint factor. "
                + "The leaf factor is f(l)/(l(l+1)); the centre factor is "
                + "2f(b-l)/(b+1-l); and the left leaf factor is one. Expanding binomial "
                + "coefficients into factorials gives "
                + "choose(2b,2l)f(l)f(b-l)/(l(l+1))="
                + "choose(2b,b)choose(b,l)choose(b,l+1). "
                + "All factorial denominators are nonzero. The remaining edge total two "
                + "contributes the factor six, giving the factor twelve overall."),
            Node("physical_boundary_roots", "Every fixed total pair with minimum two", DescribeRole.Theorem,
                "For all a,b at least two with min(a,b)=2, every complex root of the "
                + "existing treePoly on 0 -> 1 <- 2, with totals (a,b), the displayed "
                + "physicalWeight, and tau=-1, has norm one. Totals stay attached to "
                + "their named edges; no permutation average or tree sum is taken. "
                + "For totals (2,b) every split is (1,l) with 1<=l<b. The native mass "
                + "definition gives (1,b+1-l,l). Summing the eight Boolean states gives "
                + "(1-X)(1+X^(b+1-l))(1-X^l). The exact factorial cancellation therefore "
                + "identifies treePoly with the positive-sequence polynomial. Exchanging "
                + "the two leaves proves the case (a,2). This establishes the infinite "
                + "boundary family only. Both totals at least three, all physical trees, "
                + "all stars, and the all-tau variant remain open. The arbitrary joint "
                + "weight refutation has a different scope and is not a physical witness."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("physical-path-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            role == DescribeRole.Definition && name != "boundaryWeight"
                ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
