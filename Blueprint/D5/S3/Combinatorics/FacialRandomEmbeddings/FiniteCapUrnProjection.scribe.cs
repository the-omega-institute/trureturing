using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class FiniteCapUrnProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite cap urn projection has an exact minimum in the first interval beyond the extension cutoff.",
        H("Finite urn projection for the capped diamond law"),
        Blocks(
            Paragraph(Text("For m observed sites and r extra sites, use the hypergeometric urn rows with k caps in the ambient population. The target one- and two-cap masses are a=63/[32(m+2)] and b=81/[64(m+2)]. Set R=(m−1)/(2r) and D=2(m−2)/[3(r+1)]. For normalized mixture weights and the actual tail of at least three caps, the target has zero tail mass. Its total variation distance from the mixture is the sum of the positive target deficits at zero, one and two.")),
            Describe.Lean(DescribeId.Create("finite-cap-urn-projection-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection.finite_urn_projection_bound"),
                H("Every urn mixture obeys a common lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose m≥3, r≥1 and 7(m−1)<9r. Every row has three-cap mass at least D(t−Ro), where t and o are its two- and one-cap masses. Nonnegative mixing preserves this inequality, and the tail input can be any upper bound on the row's three-cap mass. The sum of positive target deficits is at least D(b−Ra)/(1+D)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-cap-urn-projection-attained"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteCapUrnProjection.finite_urn_projection_attains"),
                H("The zero-, two- and three-cap rows attain the lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m≥3 and 7(m−1)<9r with r≤m−1, choose nonnegative weights alpha and beta for the two- and three-cap rows, with alpha+beta≤1. Give the remaining weight to the zero-cap row. This matches the target one-cap mass and total nonzero mass. The weighted tail equals D(t−Ro) for the resulting two- and one-cap masses t and o. The deficit attains D(b−Ra)/(1+D). The Lean conclusion is for rational urn mixtures with these target count masses."))),
                DescribeRole.Theorem),
            Paragraph(Text("The retained-pin application uses the separately verified literal mask counts. Summing by mask size and dividing by the total gives a and b. This normalization, uniqueness of the optimizer, and the attachment to a physical sampler remain written arguments.")))));
}
