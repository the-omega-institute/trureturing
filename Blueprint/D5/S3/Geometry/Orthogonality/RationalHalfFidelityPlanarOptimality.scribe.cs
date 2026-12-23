using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality;

internal sealed class RationalHalfFidelityPlanarOptimalityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Orthogonality/RationalHalfFidelityPlanarOptimality";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four fixed projective directions are necessary and sufficient on the rational plane.",
        H("The minimum number of planar half-fidelity probes"),
        Blocks(Describe.Lean(
            DescribeId.Create("rational-half-fidelity-planar-optimality"),
            DeclarationHandle.Create(Module + ".optimality"),
            H("Four directions suffice and every family of at most three fails"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let A be a rational 2×2 matrix. At a rational input x, read the signed "
                    + "overlap x·Ax and the squared output norm Ax·Ax using the ordinary dot product. "
                    + "The test is the polynomial equation 2(x·Ax)² = (x·x)(Ax·Ax). It is equivalent "
                    + "to squared normalized overlap one half whenever x and Ax are both nonzero.")),
                Paragraph(Text("For every A, including singular matrices, the test holds on every rational "
                    + "input exactly when it holds at (1,0), (0,1), (1,1), and (1,2). These are the "
                    + "two axes and the slopes 1 and 2 from the finite-coordinate theorem. The independent "
                    + "source for that theorem gives n² sufficient tests in every positive finite rational "
                    + "dimension and gives the hypotheses for varying the two slopes. "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7409880594")),
                Paragraph(Text("Fix any family of at most three rational rays before choosing the matrix. "
                    + "The representatives are nonzero and every pair has nonzero determinant. There is "
                    + "an invertible rational matrix that passes all the chosen tests and fails at some "
                    + "nonzero rational input. The lower bound uses both input and output in dimension two. "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7409791215")),
                Paragraph(Text("For three rays, order the representatives p, q, r so that r has nonzero "
                    + "dot product with each of p and q. Write Δ(u,v)=det(u,v), a=Δ(p,r)(q·r), "
                    + "b=−Δ(r,q)(p·r), and Dx=aΔ(x,q)p+bΔ(p,x)q. Both a and b are nonzero. "
                    + "The choice gives r·Dr=0. If a=b then D is a nonzero scalar map, which "
                    + "contradicts r·Dr=0. The eigenvalues aΔ(p,q) and bΔ(p,q) are therefore distinct.")),
                Paragraph(Text("Set J(x₀,x₁)=(−x₁,x₀) and A=(I+J)D. Its determinant is "
                    + "2abΔ(p,q)² ≠ 0. The half-fidelity defect factors into a constant times the "
                    + "dot product and determinant of x and Dx. The determinant vanishes at p and q "
                    + "and the dot product vanishes at r. The distinct eigenvalues make the "
                    + "determinant nonzero at p+q, p+2q, and p+3q. After removing Δ(p,q), the "
                    + "dot product is a quadratic in the slope with nonzero constant term, so at least "
                    + "one of these three inputs fails. Extend a pair p,q by p+q and a singleton p "
                    + "by Jp. Start the empty family with the two axes. A nonzero rescaling of any "
                    + "representative multiplies its defect by the fourth power of the scale.")),
                Paragraph(Text("The least cardinality is four among fixed, nonadaptive sets of distinct "
                    + "rational projective directions. The planar proof records the witness matrix and "
                    + "the failing input as existential conclusions. The original book question and "
                    + "the three-slope classification give the matrix and fidelity convention. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407542713 "
                    + "https://github.com/the-omega-institute/trureturing/pull/39725 "
                    + "https://github.com/the-omega-institute/trureturing/issues/39740"))),
            DescribeRole.Theorem))));
}
