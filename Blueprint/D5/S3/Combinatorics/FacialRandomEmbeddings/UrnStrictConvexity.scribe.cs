using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class UrnStrictConvexityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact adjacent faces of normalized finite urn rows",
        H("Exact adjacent faces of normalized finite urn rows"), Blocks(
            Describe.Lean(DescribeId.Create("literal-urn-strict-secant"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict"),
                H("Hypergeometric secants increase strictly"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The active-to-one and two-to-one ratios come from literal binomial counts. A falling/rising factorial subtraction gives each secant, and the quadratic term orders consecutive secant slopes strictly for sample size at least three."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-urn-exposed-face"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face"),
                H("Exactly two adjacent urn rows are exposed on the positive-one window"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For sample size m at least three and ambient size m+r, each secant indexed by k from 1 to r supports the comparison rows indexed by j from 1 to r+1. Exactly rows k and k+1 attain equality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-urn-pell-knot"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.knot_ratio_iff_pell"),
                H("Three-sample target knots satisfy an exact Pell equation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Substituting the literal hypergeometric row identifies the target ratio 23/14 with norm 8085 in the quadratic Pell equation of discriminant 91."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-urn-unbounded-knots"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.unbounded_literal_three_sample_knots"),
                H("Actual three-sample urn knots occur at arbitrarily large lengths"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The knot at ambient length 13 starts an explicit increasing affine recurrence induced by a quadratic unit. The three-sample plateau theorem uses this recurrence to construct a common rational optimizer at two consecutive ambient sizes."))), DescribeRole.Theorem))));
}
