using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OutputPlane;

internal sealed class Klein64OutputPlaneNormalizerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneNormalizer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational orthogonal normalizer of the Klein64 output plane splits over the rational orthogonal group of the plane, with kernel the rational orthogonal group of the four payload coordinates.",
        H("The normalizer of the Klein64 output plane"),
        Blocks(
            Paragraph(Text(
                "The output plane is the set of eight-by-eight rational matrices output(x,z), which tensor the two-by-two sheet matrix with diagonal (1+z)/2, (1-z)/2 and off-diagonal x/2 with I/4 on four payload coordinates. " +
                "A state matrix Q is rational orthogonal when its transpose times Q is the identity; conjugation by Q sends M to QMQ transposed.")),
            Describe.Lean(
                DescribeId.Create("klein64-output-plane-split-normalizer"),
                DeclarationHandle.Create(Module + "output_plane_split"),
                H("The plane normalizer splits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The normalizer is the subgroup of rational orthogonal matrices whose conjugation maps the output plane onto itself. " +
                    "Each normalizer element acts on plane coordinates by a rational orthogonal two-by-two matrix, giving a homomorphism to the plane's orthogonal group. " +
                    "Its kernel is the image of the injective embedding of the rational orthogonal group on four payload coordinates as identity on the sheet tensored with the payload matrix, " +
                    "and an explicit section built from sheet rotations and reflections makes the sequence split. " +
                    "The induced plane action is orthogonal because conjugation preserves the squared radius of the output; that step reuses the radius invariance of Klein64PayloadRotationLift through output(x,z) = sheetOutput(z,x) at four payload coordinates. " +
                    "The theorem has no hypothesis."))),
                DescribeRole.Theorem))));
}
