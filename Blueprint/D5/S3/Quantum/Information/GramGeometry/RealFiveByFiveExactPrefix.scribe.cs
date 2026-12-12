using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFiveExactPrefixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The leading five eigenvalues of a real product-capped Gram sum to at most nineteen.",
        H("The exact five-by-five real Gram prefix bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-five-by-five-exact-prefix"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveExactPrefix." +
                "raw_product_bounded_five_by_five_prefix_le_nineteen"),
            H("Sharp leading-five bound and equality profile"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let B be a real positive semidefinite Gram matrix on five-by-five tensors. " +
                    "Assume its quadratic form on each product of two real vectors is bounded by the " +
                    "product of their squared Euclidean norms. Its first five eigenvalues in decreasing " +
                    "order sum to at most nineteen. The inequality is strict when the first eigenvalue " +
                    "is below four. Equality holds exactly when the five values are five, four, four, " +
                    "four, and two, in that order.")),
                Paragraph(Text(
                    "For the middle interval, the existing fifth-eigenvalue bound reduces any candidate " +
                    "at or above nineteen to a small four-mode defect. Projecting the averaged " +
                    "contraction onto a plane at the odd zero controls the skew singular values. " +
                    "The skew polar trace bound then forces the fifth eigenvalue below three. " +
                    "The existing guarded equality theorem supplies the equality profile."))),
            DescribeRole.Theorem))));
}
