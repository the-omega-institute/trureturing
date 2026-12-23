using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation;

internal sealed class SingularTangentKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Kernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The singular tangent readout and its kernel.",
        H("The singular tangent readout and its kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("singular-tangent-instrument"),
                DeclarationHandle.Create(Module + "singular_average_eq_read"),
                H("The actual randomized readout"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weighted mean of the identity and six quarter-turn conjugations gives the singular readout."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-tangent-scalar"),
                DeclarationHandle.Create(Module + "scalar_preserves_relation"),
                H("Scalar preservation of observation equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every left continuation that preserves baseline equality for all tangents is scalar. The three symmetric off-diagonal test matrices determine its entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-tangent-rep-dimensions"),
                DeclarationHandle.Create(Module + "residual_dimensions"),
                H("Residual dimensions for the five representatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The joint kernel dimensions are three, one, one, zero, and zero for identity, coordinate half turn, edge half turn, quarter turn, and third turn."))),
                DescribeRole.Theorem))));
}
