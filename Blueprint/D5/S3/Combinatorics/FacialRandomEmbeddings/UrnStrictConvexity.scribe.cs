using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class UrnStrictConvexityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact adjacent support for all finite cap urns",
        H("Exact adjacent support for all finite cap urns"), Blocks(
            Describe.Lean(DescribeId.Create("literal-urn-strict-secant"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.true_secant_strict"),
                H("Hypergeometric secants increase strictly"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The active-to-one and two-to-one ratios come from literal binomial counts. A falling/rising factorial subtraction gives each secant, and the quadratic term forces strictness at all finite lengths."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-urn-exposed-face"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.literal_urn_exposed_face"),
                H("Exactly two adjacent urn rows are exposed on the positive-one window"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every literal positive-one count row lies above a chosen adjacent secant, with equality exactly for its two endpoints. The boundary zero-one rows, target feasibility, actual TV optimum and iid limit are attached in the written argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-urn-pell-knot"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.knot_ratio_iff_pell"),
                H("Three-sample target knots satisfy an exact Pell equation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Substituting the literal hypergeometric row identifies the target ratio 23/14 with norm 8085 in the quadratic Pell equation of discriminant 91."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-urn-unbounded-knots"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.unbounded_literal_three_sample_knots"),
                H("Actual three-sample urn knots occur at arbitrarily large lengths"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The knot at ambient length 13 starts an explicit increasing affine recurrence induced by a quadratic unit. The optimal total-variation plateau is a separate written consequence, not part of the kernel statement."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-three-urn-tv-plateaus"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnStrictConvexity.ThreeSampleTV.unbounded_exact_tv_plateaus"),
                H("The exact three-sample total-variation optimum has infinitely many plateaus"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal normalized hypergeometric rows admit a factored dual certificate. Uniform deletion supplies one shared optimizer at both consecutive lengths along the Pell orbit. The kernel statement optimizes over finite rational convex combinations, not over the physical rotation sampler."))), DescribeRole.Theorem))));
}
