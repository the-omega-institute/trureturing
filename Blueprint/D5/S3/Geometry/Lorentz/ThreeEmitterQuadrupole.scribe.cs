using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class ThreeEmitterQuadrupoleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized three-emitter quadrupole Gram has a sharp quartic rate at coalescence.",
        H("Small-separation collective quadrupole emission"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-emitter-quartic-rate"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/ThreeEmitterQuadrupole.min_rate_quartic"),
                H("The sharp quartic coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The overlap is the cosine average with normalized weight five times one plus six times the squared inclination cosine plus its fourth power, divided by thirty-two, on the interval from minus one to one.")),
                    Paragraph(Text("For nonzero dimensionless spacing with absolute value at most one, the determinant of the even block divided by the fourth power of spacing differs from 20/441 by at most five twenty-fourths times the squared spacing. Its punctured limit is therefore 20/441. The lower even-mode rate eventually lies below the odd-mode rate. Dividing their minimum by the fourth power gives a limit of 20/1323.")),
                    Paragraph(Text("The proof writes the determinant as twice the variance of the cosine, integrates the uniform quadratic approximation and uses the exact angular moments. The even-block trace tends to three. The theorem concerns the defined scalar spectral rates of the identical-transition common-record model. A physical application requires quadrupole calibration and the emission premises.")),
                    Paragraph(Text("Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/2135"))),
                DescribeRole.Theorem)), []));
}
