using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class AxialDoubleTubeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Disjoint collars for the actual small-angle hyperideal sectors",
        H("Disjoint collars for the actual small-angle hyperideal sectors"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-collar-screen-halfspace"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.whole_disk_clear"),
                H("The whole radial disk remains strictly inside a nonincident wall"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The future axial projection of a unit spacelike wall normal determines the exact transverse norm budget. The strict comparison holds for every screen direction and every axial parameter. For a nonincident polar wall, solve the literal signed vertex Gram equations to obtain the projection. For a nonincident old wall, the reciprocal inverse column supplies the correct normalized budget."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-collar-actual-reciprocal-column"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.reciprocal_column_bound"),
                H("Small physical Gram perturbations bound the actual reciprocal column"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the literal four-tip coordinates the ideal inverse has entries of modulus one quarter. Each perturbed row has three bounded coefficients. The explicit contraction makes every column coordinate at most one half in modulus; the diagonal bound consumes the actual normalization of each old wall."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-collar-incident-distance"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.incident_pair_collar"),
                H("Axes meeting one cap stay farther apart than the sum of their collar radii"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two cap feet are the actual normalized Lorentz projections. Their distance numerator is the product of the two axial Gram lengths plus the cross Gram value. Axial movement cannot reduce this distance, while the corresponding radius-sum numerator replaces that final cross value by one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-collar-opposite-distance"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.opposite_pair_collar"),
                H("The separated-axis estimate also covers opposite physical edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In each future axis plane the unit Lorentz condition bounds the sum of the two positive hyperideal coefficients. The literal four cross entries are all at most minus one, so multiplying those coefficient sums gives the required strict separation in the near-ideal range. No comparability of individual degeneration rates is needed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-collar-fermi-metric"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/AxialDoubleTube.fermi_metric"),
                H("The actual Fermi coordinate derivatives are orthogonal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The radial, axial and angular derivatives in the axis null frame have their exact diagonal metric coefficients. The per-cell radial slab and the gluing of its literal old-face and polar-cap sectors are written geometry, supported by exact carrier replay, and are not a full native quotient or general CFMP solution."))), DescribeRole.Theorem))));
}
