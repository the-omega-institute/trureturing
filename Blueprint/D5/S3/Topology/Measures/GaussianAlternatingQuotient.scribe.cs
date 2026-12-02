using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class GaussianAlternatingQuotientDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/GaussianAlternatingQuotient.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gaussian alternating bilinear quotient", H("Gaussian alternating bilinear quotient"), Blocks(
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-alternating-quotient-assemble"), DeclarationHandle.Create(Owner + "assemble"),
                H("Coordinate assembly"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For finite input-coordinate type I, sample index type R, real inner product space V and orthonormal basis b indexed by I, assemble b z r sums z(r,i) times b i over I for z in the real Euclidean space indexed by R × I and r in R."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-alternating-quotient-quotient"), DeclarationHandle.Create(Owner + "quotient"),
                H("Ordered energy quotient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For a real bilinear map T from V × V to a real inner product space W, quotient b T z sums the squared norms of the images of all ordered pairs of assembled vectors, divided by the square of their total squared norm. At zero the quotient is zero by real division."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ddvv-gaussian-alternating-quotient-expectation"), DeclarationHandle.Create(Owner + "expectation"),
                H("The Gaussian alternating bilinear expectation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For nonempty finite R and I, an orthonormal basis b of V indexed by I, any real bilinear T with T(x,x)=0 for every x, and any positive real sigma, the integral of quotient b T (sigma times z) under the standard Gaussian of the product coordinate space is m(m−1)C/[md(md+2)]. Here m=card R, d=card I and C is the sum of squared norms of T(b i,b j) over all ordered basis pairs. Parseval gives the exact denominator and cancellation of the common scale. The fourth-moment identity leaves one pairing for different sample blocks. Equal sample indices contribute zero."))),
                DescribeRole.Theorem))));
}
