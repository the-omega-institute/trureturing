using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class GroupedMaskGuessingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact grouped physical mask guessing", H("Exact grouped physical mask guessing"), Blocks(
            Describe.Lean(DescribeId.Create("actual-weighted-family-bayes-exact"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_weighted_family_bayes_exact"),
                H("Exact weighted-family Bayes guessing optimum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any nonempty family of feasible latent masks, choose a prior proportional to the actual grouped coefficient powers. The exact physical union likelihood cancels these factors, so the best Bayes success is the sum of weights of reachable unions divided by the family's total weight. A deterministic decoder achieves it and no randomized decoder improves it, whether or not the population law is identifiable."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-prefix-guess-upper"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_prefix_guess_upper"),
                H("Exact physical prefix obstruction to worst-case success"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any guaranteed exact-guessing success is at most the weighted-family Bayes ratio at each nonempty cutoff of physical mask cardinality. This yields the necessary nested prefix inequalities directly from the grouped union law."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-union-allocation-guarantee"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_union_allocation_guarantee"),
                H("Actual compatible allocation yields a guaranteed decoder"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any nonnegative union-to-mask allocation supported on allowable containment, with actual union-weight row totals and coefficient-scaled demand at each target mask, produces a normalized decoder attaining the corresponding worst-case success. Zero-weight union rows are handled independently. Constructing the optimal scalar prefix allocation and the coupon-window asymptotics remain separately written mathematics."))), DescribeRole.Theorem))));
}
