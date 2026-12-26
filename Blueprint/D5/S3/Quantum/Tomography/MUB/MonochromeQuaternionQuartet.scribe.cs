using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Tomography.MUB;

internal sealed class MonochromeQuaternionQuartetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Monochrome quaternion packet quartet obstruction",
        H("Monochrome quaternion packet quartet obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("monochrome-quaternion-quartet-obstruction"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MonochromeQuaternionQuartet.no_monochrome_quartet"),
                H("No four literal monochrome quaternion packet frames"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For four unit quaternion sector frames, the actual relative complex-component " +
                    "cyclic autocorrelation equations and balanced first-component Born sums, " +
                    "together with the explicit zero-profile matching premise, are incompatible. " +
                    "The theorem uses the existing quaternion star-algebra matrix map and " +
                    "protected quaternion component inner product to compute the actual axial Gram in the relative frame, the adjacent signed-area obstruction, " +
                    "the actual sector Gram pencil and the repeated-sector quaternion " +
                    "contradiction. The zero-profile matching premise is retained explicitly; " +
                    "the earlier written chirp exclusion supplies it for full monochrome MU " +
                    "packets. The separate determinant-color and orbit-profile reductions and " +
                    "unrestricted six-dimensional MUB existence are not claimed native here."))),
                DescribeRole.Theorem))));
}
