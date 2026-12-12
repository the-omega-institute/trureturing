using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class AffineOdeSeparationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separate the solutions of a weighted affine differential pencil on a half-ray.",
        H("Separation in affine differential pencils"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-ode-separate"),
                DeclarationHandle.Create("D5/S3/Analysis/AffineOdeSeparation.separate"),
                H("Weighted decay separates solutions with distinct parameters"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take finitely many distinct real or complex parameters and derivative data of any fixed finite order on an open half-ray. Each solution satisfies the same linear differential expression plus its parameter times the derivative of the solution multiplied by a common weight and a second nonzero scalar factor. The common weight is nonzero throughout the ray, and all weighted solutions tend to zero at positive infinity.")),
                    Paragraph(Text("If the unweighted sum of the solutions vanishes throughout the ray, the differential equations imply a recurrence for their parameter moments. When one moment vanishes, its derivative data also vanish. The next weighted moment has zero derivative, and the decay makes its constant zero. The resulting Vandermonde system has trivial kernel because the parameters are distinct.")),
                    Paragraph(Text("For the radiation mode equation, the derivative order is three and the common weight is the square root of the absolute value of the curvature coefficient. The calculation also uses the mode decay and the Wronskian. [Radiation experiment](https://github.com/the-omega-institute/trureturing-experiments/blob/6caba094b220deed2b675b738d04ee9aa66df374/experiments/quantum-geometry/anomaly-massive-tensor-coupling/README.md)"))),
                DescribeRole.Theorem)), []));
}
