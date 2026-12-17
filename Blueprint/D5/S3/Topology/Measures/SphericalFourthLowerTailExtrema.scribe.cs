using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class SphericalFourthLowerTailExtremaDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/SphericalFourthLowerTailExtrema.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp lower spherical coordinate tails",
        H("Sharp lower spherical coordinate tails"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-boundary-exists"),
                DeclarationHandle.Create(Owner + "boundary_exists"),
                H("Boundary coverage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "For t ≤ 1, every feasible scaled moment c between 1/d and 1 is covered by the low adjacent knots, the low final segment, the mean threshold, the packed cap, or the terminal threshold. The uniform moment has its own boundary clause when t ≤ 1/d."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-sharp-lower-tails"),
                DeclarationHandle.Create(Owner + "sharp_lower_tails"),
                H("Lower probabilities and closed attainment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "For a permutation-invariant real sphere law and 0 < t ≤ 1, the scaled coordinate fourth moment is the expected simplex energy and the threshold count is d times the coordinate probability. Integrating the affine supports and using exact-moment orbit mixtures proves the strict minimum and the closed infimum. Below the mean threshold, the closed minimum exists at the uniform moment and above the last low knot. Between the mean and one, it exists below packed energy and at the axis moment. The separate mean and terminal formulas always attain their closed minima, including the one-dimensional case."))),
                DescribeRole.Theorem))));
}
