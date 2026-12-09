using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class CFMPOwnerSexticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Owner-averaged sextic coefficient for the corrected CFMP carrier",
        H("Owner-averaged sextic coefficient for the corrected CFMP carrier"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-physical-sine-square-sextic"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.local_sineSquared_sextic"),
                H("The two incident face jets determine the quintic angle coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Compare the degree-four and degree-six coefficients in the squared-sine equation after retaining the two incident face determinants and the cell determinant. This is a finite polynomial identity; the analytic signed branch and error bounds are not part of the Lean conclusion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-owner-deficit-six"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_deficit_six"),
                H("Owner-weighted cubic symmetry eliminates the inverse derivative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pull the symmetric sector cubic back along the actual owner map, which can identify different slots. Euler homogeneity converts the inverse derivative contraction into three times the weighted square of the owner-averaged cubic. The denominator twelve is the sextic straight-ray Schläfli coefficient; the analytic geometry needed to supply this coefficient is separate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-owner-square-variance"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.owner_square_defect"),
                H("Squaring individual sectors gives exactly a within-owner variance error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of sector squares minus the owner-weighted square of the averages equals the sum of squared residuals from the owner means. The local-square shortcut always overestimates the sextic term, with a quarter of this variance as its error."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-owner-sextic-regular-fixture"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.regular_deficit_fixture"),
                H("The regular ray has positive sextic coefficient 125/6"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The regular inverse scalar starts with coefficients one, five twelfths and twenty-five ninety-sixths. The fixed ledger has 960 sectors, giving undoubled volume deficit coefficients 240, 50 and 125/6."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-owner-sextic-anisotropic-fixture"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic.anisotropic_deficit_fixture"),
                H("The 1:100 positive-angle ray has a negative sextic coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A six-column incidence tally records the six local edge types of the ray with owners 1 and 24 at ratio one and all others one hundredth. The Lean kernel evaluates the actual local cosh, face and cell determinant formulas and this compressed tally exactly. Extraction of the tally from the 160-cell incidence data is separately replayed. The sextic coefficient has both signs on this fixed carrier; the full analytic volume argument and general CFMP are not established here."))), DescribeRole.Theorem))));
}
