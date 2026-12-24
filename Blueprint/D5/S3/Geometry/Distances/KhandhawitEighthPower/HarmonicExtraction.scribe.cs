using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances.KhandhawitEighthPower;

internal sealed class HarmonicExtractionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Homogeneous zonal polynomials of degrees one through four are harmonic for unit directions. Separating odd and even restrictions, homogenizing and applying the polynomial Laplacian extracts the four weighted identities from an eighth-power distance potential.",
        H("Harmonic extraction"),
        Blocks(
            Paragraph(Text("The source problem is Khandhawit Conjecture 4.3 at p = 4.")),
            Describe.Lean(
                DescribeId.Create("khandhawit-separate"),
                DeclarationHandle.Create(Prefix + "separate"),
                H("separate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Homogeneous harmonic polynomials of degrees one through four and a constant that sum to zero on the unit sphere vanish individually in positive dimension."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-unit-zonal-rows"),
                DeclarationHandle.Create(Prefix + "unit_zonal_rows"),
                H("unit zonal rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Constancy of the eighth-power potential on the unit sphere forces the four weighted zonal equations. Zero radii contribute zero to every positive-degree term."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-sphere-zonal-rows"),
                DeclarationHandle.Create(Prefix + "sphere_zonal_rows"),
                H("sphere zonal rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Translation and positive scaling of the original testing sphere preserve the weighted zonal equations with radii divided by its radius."))),
                DescribeRole.Theorem)),
        []));
}
