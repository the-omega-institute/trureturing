using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class KramersTetrahedralPlaneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual cubic alignment orbit and half-turn axis transport obstruct a tetrahedral configuration of quaternionic packets.",
        H("Kramers tetrahedral plane obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("kramers-tetrahedral-axes-no-go"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersTetrahedralPlane.no_tetrahedral_axes"),
                H("No compatible tetrahedral rooted axis charts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a rooted chart, the three external unit imaginary quaternion axes are perpendicular to the three cubic rotations of a common aligned unit axis. "
                    + "Pairwise transported axes are perpendicular under quaternionic conjugation by the unit i. "
                    + "For the tetrahedral plane in its first-root real coordinate chart, either the induced bilinear form is nonsingular and the three axes become parallel, "
                    + "or a kernel pair, after the actual half-turn transport and a common quaternionic conjugation, makes three axes parallel at the remaining root. "
                    + "The actual cubic orbit and unit-axis constraints exclude both alternatives. "
                    + "The theorem assumes the stated rooted charts and re-rooting identities; the reduction from full common Kramers MUB bases to those charts is written separately."))),
                DescribeRole.Theorem))));
}
