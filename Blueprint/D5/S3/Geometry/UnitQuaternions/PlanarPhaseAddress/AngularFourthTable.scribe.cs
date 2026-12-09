using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class AngularFourthTableDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact fourth-moment table certificate",
        H("Exact fourth-moment table certificate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("angular-table-certificate-soundness"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.check_iff"),
                H("The rational replay computes the total mass and the fourth moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite list sums compute both rational components of the fourth moment. The checked geometric input supplies the held and shuffled moments used in the independent-clock proof."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("angular-table-shuffling-retains-marginals"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthTable.same_marginals"),
                H("Independent draws retain both angular marginals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the shuffled cell weights over the fourth digit returns the mass of each first-frame address. Summing over the first-frame addresses returns the mass of each fourth digit."))),
                DescribeRole.Theorem))));
}
