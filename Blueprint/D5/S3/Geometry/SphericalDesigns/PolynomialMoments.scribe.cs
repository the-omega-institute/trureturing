using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.SphericalDesigns;

internal sealed class PolynomialMomentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/SphericalDesigns/PolynomialMoments.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Powers of linear forms span the polynomials of bounded degree by a coefficient-separation argument. Normalized Euclidean surface measure comes from the ambient Haar measure via the radial cone construction.",
        H("Directional powers and polynomial averages"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("khandhawit-directionalpowers-monomial-mem-span-powers"),
                DeclarationHandle.Create(Prefix + "monomial_mem_span_powers"),
                H("DirectionalPowers monomial mem span powers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every coordinate monomial of a given degree belongs to the span of directional powers of that degree."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-directionalpowers-mem-span-powers-of-totaldegree-le"),
                DeclarationHandle.Create(Prefix + "mem_span_powers_of_totalDegree_le"),
                H("DirectionalPowers mem span powers of totalDegree le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Directional powers of degrees at most t span every polynomial of total degree at most t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-directionalpowers-linearmap-eq-of-powers"),
                DeclarationHandle.Create(Prefix + "linearMap_eq_of_powers"),
                H("DirectionalPowers linearMap eq of powers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two real linear functionals agreeing on all directional powers through degree t agree on every polynomial of that degree bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-roundmeasure-isprobabilitymeasure"),
                DeclarationHandle.Create(Prefix + "roundMeasure_isProbabilityMeasure"),
                H("roundMeasure isProbabilityMeasure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalized spherical surface measure is a probability measure for a nonempty coordinate index type."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-polynomial-average-eq-of-moments-four"),
                DeclarationHandle.Create(Prefix + "polynomial_average_eq_of_moments_four"),
                H("polynomial average eq of moments four"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Agreement of equal-weight and normalized round directional moments of degrees zero through four implies agreement for every polynomial of total degree at most four."))),
                DescribeRole.Theorem)),
        []));
}
