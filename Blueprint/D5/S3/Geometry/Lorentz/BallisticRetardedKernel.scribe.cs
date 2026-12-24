using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class BallisticRetardedKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A straight subluminal trajectory has one positive retarded radius.",
        H("The retarded radius and the moving-source denominator"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ballistic-retarded-radius"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/BallisticRetardedKernel.retarded_radius_iff"),
                H("Positive retarded root and weighted distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write the light-cone equation using one minus the squared speed, the velocity projection on the present separation, and the squared separation. Completing the square and using the positive radius determines the sign of the square root.")),
                    Paragraph(Text("The radius multiplied by the retarded change-of-variables determinant equals that square root. This gives the denominator used by the moving-source kernel. An independent replay encloses the differentiated kernel for a compact collisionless source. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1923"))),
                DescribeRole.Theorem)), []));
}
