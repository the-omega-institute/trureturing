using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class DevelopingTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lifted edge walks retain the tetrahedral action and kill the squared meridians",
        H("Lifted edge walks retain the tetrahedral action and kill the squared meridians"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein-branched-connected"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.connected_faces"),
                H("Connectedness of the open cover"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The tree reaches every face while a meridian changes sheets. Relabelling the sheets changes only chart coordinates, so each lifted face can be reached for any simple branching."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-holonomy"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_full_holonomy"),
                H("Residual tetrahedral holonomy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An edge crossing keeps the shared signed axes and flips the opposite one. The five based loops reach all tetrahedral permutations. One meridian and the second based loop have the same action, but only the meridian changes sheets. Their composition corrects the sheet without changing the permutation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-orientation"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.branched_cover_orientation_reversing_loop"),
                H("An orientation-reversing closed walk"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The reflected top-to-bottom seam reverses orientation. Two basis loops cross it oddly and have opposite sheet displacements, so one gives a closed orientation-reversing walk in each cover."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-filled-meridian"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/DevelopingTransport.filled_meridian_transport"),
                H("Trivial transport at the filled vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A small loop about a branch point projects to two turns of the original link. Each original meridian is a half-turn, so its square acts as the identity."))),
                DescribeRole.Theorem))));
}
