using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class ConicalCuspFirstJetResidualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Multivariate volume and literal fixed-carrier angle certificates",
        H("Multivariate volume and literal fixed-carrier angle certificates"), Blocks(
            Describe.Lean(DescribeId.Create("physical-carrier-opposite-owners"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJetResidual.literal_opposite_owner_counts"),
                H("Two actual owner edges share 74 tetrahedra, always as opposites"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal owner lookup on the doubled 160-cell identifies the exact incidence split, not just a local simplex pattern."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-cusp-quartic-sign-reversal"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJetResidual.opposite_owner_direction"),
                H("The quartic volume polynomial is positive in a strictly positive nonregular direction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The formal incidence and polynomial calculation gives a positive fourth-order coefficient. The multivariate inverse angle map and its Schläfli volume attachment are written, not kernel-checked."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-fixed-carrier-boundary-genera"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJetResidual.actual_boundary_genera"),
                H("The literal compact carrier has five specified boundary genera"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal gluing counts and Fermi plane formulas are exact. The written local hyperbolic atlas and total area attachment require the separately developed exact 2pi root and are not promoted to Lean claims here."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-fixed-carrier-mixed-cone-box"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJetResidual.mixed_angle_box_exact"),
                H("The literal mixed cone allocation has sharp exact margins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The owner counts, mixed-angle slack, matching, and saturation obstruction are exact. Applying the existing generalized-metric theorem and geometric gluing is a separate written step, not a Lean realization claim."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-ten-flat-angle-assignment"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJetResidual.exact_vertex_slack"),
                H("Ten flat cells survive every literal 2pi angle-sum constraint"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The owner sectors, 25 totals, and strict genuine-cell vertex margins are exact in the angle polytope. This is not a generalized length realization or a statement about the volume maximizer."))), DescribeRole.Theorem))));
}
