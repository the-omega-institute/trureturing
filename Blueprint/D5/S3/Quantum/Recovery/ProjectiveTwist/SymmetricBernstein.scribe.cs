using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class SymmetricBernsteinDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nonzero symmetric physical scale residual and its distinct-root bound.",
        H("Nonzero symmetric physical scale residual and its distinct-root bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("symmetric-residual-nonzero"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_residual_not_identically_zero"),
                H("The symmetric residual cannot be identically zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For fixed nonzero signal g over the stated ordered field, the physical assumptions are 1/4 < Q < U < 1 and P = Q + 1 − U. " +
                        "The normalization x = (4Q − 1)/3 and y = (U − Q)/(1 − Q) maps this strict overlap triangle into the open unit square, where y and 1 − x are nonzero for cancellation.")),
                    Paragraph(Text("Vanishing at every field element k would force two cleared coefficient expressions to vanish. " +
                        "An exact rational Bernstein expansion of bidegree (9, 8) certifies strict positivity of a bilinear combination of the two normalized polynomials on the entire closed unit square, including its edges and corners. " +
                        "The normalized polynomials therefore cannot vanish together on the closed square.")),
                    Paragraph(Text("Wenlin Zhang (AlyciaBHZ) supplied the symmetric nonvanishing theorem and its exact Bernstein certificate. " +
                        "[Original submission #41789](https://github.com/the-omega-institute/trureturing/pull/41789) · " +
                        "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7516511008) · " +
                        "[Authored source](https://github.com/the-omega-institute/trureturing/commit/60d7720e2f598a95e6b4b3be22251f646d502de6)"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("symmetric-physical-root-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo"),
                H("The actual symmetric physical residual has at most two distinct compatible scales"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The two lanes use the shared literal squared-overlap deficit of DoubleSwapScale. " +
                        "The undivided symmetric residual is a quadratic in the common inverse intensity scale. " +
                        "The existing three-root theorem and the symmetric Bernstein nonvanishing proof show that any three roots coincide in at least one pair under the given overlap and fixed nonzero signal conditions.")),
                    Paragraph(Text("These conclusions concern the scalar residual for fixed data. " +
                        "Existence of a positive twist or scale, physical geometric realization, oriented source matching, stationarity, varying error, and the general RT problem remain open here."))),
                DescribeRole.Theorem))));
}
