using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFiveByFivePrefixBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Upper bounds for the leading spectral sum of real five-by-five product-bounded Grams.",
        H("The leading-five sum under a unit product cap"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-five-by-five-joint-prefix"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Information/GramGeometry/RealFiveByFivePrefixBound.raw_product_bounded_five_by_five_prefix_le_305_div_16"),
            H("The leading-five sum is at most 305/16 and at most 19 when the largest eigenvalue is at least four"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let B be a real positive semidefinite Gram indexed by pairs in Fin 5 × Fin 5. " +
                    "For all real five-component vectors x and y, the quadratic form of B on their product " +
                    "vector is bounded above by the product of their squared Euclidean norms. Write λ₀ through λ₂₄ " +
                    "for the eigenvalues of B in nonincreasing order with multiplicities, including zero eigenvalues. " +
                    "Then λ₀ + λ₁ + λ₂ + λ₃ + λ₄ ≤ 305/16. If λ₀ ≥ 4, the same sum is at most 19. " +
                    "These are the raw eigenvalues of the original Gram at unit product cap.")),
                Paragraph(Text(
                    "The ordered spectral compression preserves the original leading eigenvalues and the " +
                    "product-vector cap. The odd determinant estimate bounds the second eigenvalue. " +
                    "Polar alignment, a transverse skew rank bound, and positive semidefinite completion " +
                    "of a real quadratic pencil control the symmetric energy in the same transverse slice. " +
                    "With the original largest eigenvalue denoted by a, ordering handles a ≤ 19/5, " +
                    "the completion estimate gives the conditional bound for a ≥ 4, and the remaining " +
                    "range is bounded by completing the square."))),
            DescribeRole.Theorem))));
}
