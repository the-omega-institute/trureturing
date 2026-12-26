using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class PhysicalSchedulePolynomialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical schedule normalizer polynomial", H("Physical schedule normalizer polynomial"), Blocks(
            Describe.Lean(DescribeId.Create("actual-size-polynomial"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalSchedulePolynomial.actual_size_polynomial"),
                H("Exact literal normalizer polynomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every fixed excess, the actual literal inventory normalizer divided by the zero-excess local weight to the site count is exactly a polynomial in the site count. The degree equals the excess and the leading coefficient is the exact all-single-positive mass divided by the factorial."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-schedule-polynomial-identification"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalSchedulePolynomial.actual_schedule_polynomial_identification"),
                H("Exact schedule polynomial identification from cardinalities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For heterogeneous literal physical schedules, proportional normalized observation weights at all integer cardinalities up to a bound exceeding the total excess force proportional exact polynomials. The proof consumes the literal single-factor polynomial and degree bound, including values at infeasible low sizes."))), DescribeRole.Theorem))));
}
