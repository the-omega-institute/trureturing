using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation;

internal sealed class SingularTangentConditioningDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Conditioning.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact conditioning of the joint tangent observation.",
        H("Exact conditioning of the joint tangent observation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("singular-tangent-measured-energy"),
                DeclarationHandle.Create(Module + "scaled_normal_reads_joint_energy"),
                H("The two observed Frobenius energies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the coordinate matrix units, the scaled normal form is sixteen times the sum of the two squared Frobenius norms of the actual means."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-tangent-quarter-condition"),
                DeclarationHandle.Create(Module + "quarter_condition_squared"),
                H("Exact squared quarter-turn condition number"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An integer basis certificate reduces the characteristic polynomial to blocks and yields the extremal eigenvalue ratio."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-tangent-third-condition"),
                DeclarationHandle.Create(Module + "third_condition_squared"),
                H("Exact squared third-turn condition number"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A second integer certificate checks the spectral ratio for a cyclic third turn."))),
                DescribeRole.Theorem))));
}
