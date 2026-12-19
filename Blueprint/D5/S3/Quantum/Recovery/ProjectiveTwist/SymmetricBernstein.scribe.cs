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
                Blocks(Paragraph(Text("For 1/4<Q<U<1 and nonzero real signal g (more generally the stated ordered-field conditions), set P=Q+1−U. Vanishing at every common scale would force two cleared coefficient expressions to vanish. In the normalized open square obtained from Q and U, the exact rational Bernstein certificate rules out their simultaneous vanishing."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("symmetric-physical-root-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/SymmetricBernstein.symmetric_physical_atMostTwo"),
                H("The actual symmetric physical residual has at most two distinct compatible scales"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two lanes use the shared literal squared-overlap deficit of DoubleSwapScale. The undivided symmetric residual is a quadratic in the common inverse intensity scale. The existing three-root theorem and the symmetric Bernstein nonvanishing proof show that any three roots coincide in at least one pair under the given overlap and signal conditions."))), DescribeRole.Theorem))));
}
