using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class ConicalCuspFirstJetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Regular conical return in the actual parabolic cusp chart",
        H("Regular conical return in the actual parabolic cusp chart"), Blocks(
            Describe.Lean(DescribeId.Create("physical-regular-normal-pair"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.rotation_conjugate"),
                H("The physical conical return rotates the normalized screen"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed Lorentz reflections restrict to an exact rotation after scaling the collapsing normal coordinate. The other two coordinates stay fixed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-regular-star-first-jet"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.star_return_first_jet"),
                H("The first deformation of a complete edge return grows cubically in the sector count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-reflection exact remainder supplies the value and first coefficient in the unnormalized cusp screen. Multiplication of those coefficients gives the stated power law for every number of sectors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-regular-cap-distance"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.regular_axis_length_angle"),
                H("The true polar endpoints fix length from angle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Lorentz distance between the opposite polar endpoints is expressed by the measured face angle cosine. The carrier assembly and small-angle limits are written, not additional Lean claims."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-carrier-opposite-owners"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.MultivariateVolume.literal_opposite_owner_counts"),
                H("Two actual owner edges share 74 tetrahedra, always as opposites"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal owner lookup on the doubled 160-cell identifies the exact incidence split, not just a local simplex pattern."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-cusp-quartic-sign-reversal"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.MultivariateVolume.opposite_owner_direction"),
                H("The quartic volume polynomial is positive in a strictly positive nonregular direction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The formal incidence and polynomial calculation gives a positive fourth-order coefficient. The multivariate inverse angle map and its Schläfli volume attachment are written, not kernel-checked."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-fixed-carrier-boundary-genera"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.FixedCarrierBoundaryAtlas.actual_boundary_genera"),
                H("The literal compact carrier has five specified boundary genera"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal gluing counts and Fermi plane formulas are exact. The written local hyperbolic atlas and total area attachment require the separately developed exact 2pi root and are not promoted to Lean claims here."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-fixed-carrier-mixed-cone-box"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.FixedCarrierAngleSlack.mixed_angle_box_exact"),
                H("The literal mixed cone allocation has sharp exact margins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The owner counts, mixed-angle slack, matching, and saturation obstruction are exact. Applying the existing generalized-metric theorem and geometric gluing is a separate written step, not a Lean realization claim."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-ten-flat-angle-assignment"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.FixedCarrierFlatAngleWitness.exact_vertex_slack"),
                H("Ten flat cells survive every literal 2pi angle-sum constraint"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The owner sectors, 25 totals, and strict genuine-cell vertex margins are exact in the angle polytope. This is not a generalized length realization or a statement about the volume maximizer."))), DescribeRole.Theorem))));
}
