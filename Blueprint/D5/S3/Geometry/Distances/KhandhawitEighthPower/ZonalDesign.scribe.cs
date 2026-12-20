using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances.KhandhawitEighthPower;

internal sealed class ZonalDesignDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/KhandhawitEighthPower/ZonalDesign.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The distinct unit directions form a finite set on the actual unit sphere. The direction moments of normalized round measure are the remaining premise in the averaging theorem.",
        H("Zonal equations and polynomial averaging"),
        Blocks(
            Paragraph(Text("The source problem is Khandhawit Conjecture 4.3 at p = 4.")),
            Describe.Lean(
                DescribeId.Create("khandhawit-polynomial-average-eq-of-zonal-moments"),
                DeclarationHandle.Create(Prefix + "polynomial_average_eq_of_zonal_moments"),
                H("polynomial average eq of zonal moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonempty injective unit-vector family in dimension at least two, the four unweighted zonal equations and the stated four round-measure directional moment identities give a direction set of cardinality N and agreement of equal-weight and normalized round averages for every real multivariate polynomial of total degree at most four. The zero-degree moment follows from probability normalization and nonemptiness."))),
                DescribeRole.Theorem)),
        []));
}
