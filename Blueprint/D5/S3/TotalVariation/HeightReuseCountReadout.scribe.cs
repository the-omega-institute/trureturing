using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.TotalVariation;

internal sealed class HeightReuseCountReadoutDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/TotalVariation/HeightReuseCountReadout.";
    private static Formula V(string name) => F.Id(name);
    private static Formula Histogram() => Seq(
        Sum, Underscore, Grp(V("k")), Sp, V("q"), Underscore, Grp(V("k")),
        V("P"), Underscore, Grp(V("k")), Open, V("X"), Close, Sp, Eq, Sp,
        Sum, Underscore, Grp(V("r")), Sp, V("w"), Underscore, Grp(V("r")),
        V("X"), Caret, Grp(Call("h",V("r"))));
    private static Formula Gain() => Seq(
        Forall, Sp, V("B"), Comma, Sp, Open,
        Forall, Sp, V("e"), Sp, InMacro, Sp, V("H"), Comma, Sp,
        Call("v",Seq(V("L"),V("e"))), Sp, Le, Sp, V("B"), Call("v",V("e")), Close,
        Sp, Iff, Sp, D(4), Cdot, D(5), Caret, Grp(V("n")), Sp, Le, Sp, V("B"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If a detector retains only the number of agreements, can it still recover how many gates reused their phase?",
        H("Decoding the reuse count after discarding the labels"),
        Blocks(
            Paragraph(Text("Fix d gates and an arbitrary law w on labelled reuse masks r. Given any mask, each gate draws two independent uniform circle phases θ and φ, independently across gates. Its first sign is prepared with mean cos θ. For a reused gate the second sign is prepared with mean cos θ using an independent coin; for a refreshed gate its mean is cos φ using an independent coin. All preparation coins are conditionally independent given the mask and phases. Averaging cos θ and cos² θ gives the ideal agreement probabilities 1/2 on refresh and 3/4 on reuse. The recorded data are the count probabilities qₖ, for k=0 through d. This homogeneous phase experiment is the limiting model described in the six-prime source. The shared-height finite octaves have their own joint observation laws. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615")),
            Paragraph(Text("For each k form Pₖ(X)=(3−2X)^(d−k)(2X−1)^k. Write h(r) for the number of reused gates in mask r. Its probability of having size m is the sum of wᵣ over h(r)=m. No symmetry assumption on w is needed. The formula also holds for arbitrary signed real weights by linearity.")),
            Describe.Lean(
                DescribeId.Create("count-reconstruction"), DeclarationHandle.Create(Prefix+"count_law_reconstruction"),
                H("The polynomial recovered from the count histogram"),
                StatementSource.FromAuthor(Disp(Histogram())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assign a disagreement the linear polynomial 3−2X and an agreement 2X−1. At a refreshed gate their conditional expectation is 1. At a reused gate it is X. For a fixed mask the bit laws factor across gates, so the expectation of the product is X raised to the reuse count. On grouping the same outcomes by their agreement count, the product assigned to count k is exactly Pₖ. Taking a mixture of masks proves the identity.")),
                    Paragraph(Text("For two gates with the first always reused and the second always refreshed, q=(1/8,1/2,3/8). The three coefficient columns by increasing degree are (9,−12,4), (−3,8,−4), and (1,−4,4). Their weighted sum is (0,1,0): exactly one gate was reused. Exchanging the two gate labels gives the same count histogram."))),
                DescribeRole.Theorem),
            Paragraph(Text("For positive dimension put d=n+1. Let L have entry in row m and column k equal to the coefficient of Xᵐ in Pₖ. Define v(e)=½∑ₖ|eₖ| and let H consist of signed count errors of total mass zero. Then v(Le) is the total-variation error in the inferred reuse-count distribution. Let B be any real candidate upper bound.")),
            Describe.Lean(
                DescribeId.Create("count-gain"), DeclarationHandle.Create(Prefix+"count_inverse_gain"),
                H("The sharp amplification of count errors"),
                StatementSource.FromAuthor(Disp(Gain())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In column k the coefficient of degree m has sign (−1)^(m+k) whenever it is nonzero. The column's sum of absolute coefficients is 5^(d−k)3^k. Thus the largest column norm is 5^d at k=0. For k≥1 it is at most 3·5^(d−1). The half-distance between any two distinct columns is at most half the sum of these bounds. Columns zero and one have opposite coefficient signs at every degree and attain equality. The signed unit error moving a unit from one agreement to zero therefore realizes 4·5^(d−1). The signed zero-mass column criterion transfers this pairwise maximum to every count error. The maximum is positive, so each negative B fails on the same unit contrast.")),
                    Paragraph(Text("With two gates the extremal column difference is (12,−20,8), with half-norm 20. With six gates the gain is 12,500, the same as for the full labelled phase-torus decoder. The count decoder recovers the seven weights for the numbers of reuses from zero through six. Masks of the same size have the same count response."))),
                DescribeRole.Theorem))));
}
