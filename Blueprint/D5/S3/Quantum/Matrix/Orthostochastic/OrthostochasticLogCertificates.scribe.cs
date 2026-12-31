using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Orthostochastic;
internal sealed class OrthostochasticLogCertificatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "OrthostochasticLogCertificates", H("Exact orthostochastic log-product certificates"), Blocks(
            Describe.Lean(DescribeId.Create("mixed22-log-span"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticLogCertificates.mixed22_log_span"),
                H("Weighted equality-span identity for the 22-defect mixed chart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The five comparison forms with weights one, two, two, one, one add to exactly the two complementary rectangle equality forms. The identity holds on every real four-by-four matrix of logarithmic coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed24-log-span"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticLogCertificates.mixed24_log_span"),
                H("Weighted equality-span identity for the 24-defect mixed chart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six comparison forms add to the negative of the actual row-pair equal-product form. The equality-span identity is symbolic, with no assumption on logarithmic coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed22-positive-products-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticLogCertificates.mixed22_positive_products_impossible"),
                H("The final 22-defect product chart is impossible"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an actual strictly positive four-by-four magnitude matrix, the five strict product comparisons and two complementary rectangle equalities of support 14208178089, gauge 222 are contradictory. Logarithmic comparisons and equalities are derived from the actual products, not assumed; the preceding weighted identity gives the exact contradiction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed24-positive-products-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticLogCertificates.mixed24_positive_products_impossible"),
                H("The final 24-defect product chart is impossible"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an actual strictly positive four-by-four magnitude matrix, the six strict product comparisons and literal equal-product row-pair equality of support 14224702893, gauge 427 are contradictory. This is a native certificate component of the order-four argument; the finite exhaustive support classification is not asserted as a Lean theorem here."))), DescribeRole.Theorem)
        )));
}
