using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ProjectiveArc;

internal sealed class ArcRigidityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ArcRigidity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in the short projective triangle pins a unit vector up to sign.",
        H("Rigidity on the short projective arc"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rigidity-from-projective-angle-additivity"),
                DeclarationHandle.Create(Module + ".eq_or_eq_neg_pinArc_of_projectiveAngle_add"),
                H("Equality in the angle sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take orthonormal e,f and let q(t) = cos(t)e + sin(t)f. Suppose 0 < δ < π/2 "
                    + "and unit z has projective angles from e and to q(δ) that add to δ. "
                    + "If t is the projective angle from e to z, then z equals q(t) or −q(t). "
                    + "Choosing the sign with nonnegative overlap with e reduces the equality to the "
                    + "ordinary short arc, where the overlap with q(δ) fixes the remaining component."))),
                DescribeRole.Theorem))));
}
