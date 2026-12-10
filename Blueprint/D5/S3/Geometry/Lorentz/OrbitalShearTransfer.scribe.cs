using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class OrbitalShearTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixing orbital recoil and the momentum magnitude restricts the cross-shear amplitude.",
        H("Orbital recoil and cross shear"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("orbital-recoil-cross-shear"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/OrbitalShearTransfer.orbital_shear_iff"),
                H("Realizable orbital charge and cross shear"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix the squared transverse momentum magnitude. One momentum component gives the orbital transfer after division by the separation of the vertices. The product of the two components gives the normalized cross shear.")),
                    Paragraph(Text("The first component squared can be recovered by subtracting the normalized charge squared from the total. Thus the squared shear is the charge squared times that difference. Conversely, divide the signed shear by the charge when the charge is nonzero. At zero charge the shear vanishes and a square root supplies the remaining momentum component.")),
                    Paragraph(Text("The two-vertex replay applies this algebra to a positive worldline source that includes the complementary recoil legs. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/2022"))),
                DescribeRole.Theorem)), []));
}
