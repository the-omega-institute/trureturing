using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation;

internal sealed class SingularTangentNativeRotationsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All proper signed-axis continuations.",
        H("All proper signed-axis continuations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("singular-tangent-all-dimensions"),
                DeclarationHandle.Create(Module + "all_native_residual_dimensions"),
                H("Residual dimensions for all native rotations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conjugation by a native rotation transports the residual kernel by a linear equivalence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-tangent-class-conditions"),
                DeclarationHandle.Create(Module + "native_condition_by_class"),
                H("Conditioning by native rotation class"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Signed-axis conjugation preserves the observed Frobenius energies. The squared condition number is infinite for the identity and both half-turn classes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-tangent-optimal-quarter"),
                DeclarationHandle.Create(Module + "quarter_turn_optimal"),
                H("Optimality of the quarter turn"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Among all proper cube continuations, a quarter turn minimizes the squared Frobenius condition number of the joint observation."))),
                DescribeRole.Theorem))));
}
