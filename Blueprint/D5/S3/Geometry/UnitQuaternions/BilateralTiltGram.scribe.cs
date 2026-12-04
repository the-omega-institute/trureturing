using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class BilateralTiltGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When two native gates agree on a scalar input, which imaginary input directions distinguish them?",
        H("Seven directional forms for bilateral gate differences"),
        Blocks(
            Paragraph(Text("A six-bit address specifies two Hurwitz units. The corresponding gate multiplies the input quaternion by the left unit and by the conjugate of the right unit. Compare outputs at a fixed choice of overall sign, using their squared Euclidean distance in the four real coordinates. Allowing both signs gives the two candidate distances used in a projective reading.")),
            Describe.Lean(DescribeId.Create("bilateral-tilt-gram"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/BilateralTiltGram.bilateral_tilt_gram"),
                H("Scalar coincidences reduce to seven real quadratic forms"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("comparisonLaw"), Open, F.Id("negative"), Comma, Sp, F.Id("read"), Open, F.Id("negative"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Compare two distinct addresses on either sign sheet. At the scalar input one their squared output separation is either at least one or zero. In the zero case, one of seven particular quadratic forms gives their squared separation on every imaginary input (x,y,z). The same shape must work for every direction. All seven shapes and the unit scalar gap already occur using the ordinary signed comparison.")),
                    Paragraph(Text("With u = (x,y,z), three shapes are four times the squared length of the projection of u perpendicular to a coordinate axis. The other four are 3 times the squared length of u minus the square of a signed sum of its coordinates. Reversing all signs in that sum preserves the shape. Its null line follows a body diagonal.")),
                    Paragraph(Text("Double each Hurwitz unit to convert its coordinates to integers. This multiplies a gate output by four, so its squared norm or Gram product gains a factor sixteen. The scalar and imaginary basis readings then have exact integer arithmetic. Linearity of both real quaternion multiplications shows that the six Gram entries give the entire quadratic form on a changing imaginary input."))),
                DescribeRole.Theorem))));
}
