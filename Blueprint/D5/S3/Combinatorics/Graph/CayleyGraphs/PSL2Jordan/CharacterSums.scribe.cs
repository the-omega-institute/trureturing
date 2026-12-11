using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class CharacterSumsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Translation coefficient sums", H("Translation coefficient sums"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-quadraticchar-six-factor-sum"),
                DeclarationHandle.Create(Prefix + "quadraticChar_six_factor_sum"), H("The six-factor character sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In odd characteristic with χ(−1) = −1, the sum of χ(u(u−1)v(v−1)(u+v)(u+v−2)) over u and v is 2−q. The diagonal part is −1. Away from it the substitution s = u/v and t = (u−1)/(v−1) separates the factors and removes the diagonal of a product sum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projectivetriple"),
                DeclarationHandle.Create(Prefix + "projectiveTriple"), H("Projective determinant product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the affine chart with one point at infinity, the kernel is the quadratic character of the cyclic product of three pair determinants. Repeated points give zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-scaledequalitytriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "scaledEqualityTriple_translation_correlation"), H("Equality against equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With n = q+1 and the equality kernel scaled by n, its pairing against the two-coordinate translate of itself is n³q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-scaledequalitytriple-projectivetriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "scaledEqualityTriple_projectiveTriple_translation_correlation"), H("Equality against the signed kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pairing of the scaled equality kernel with the translated signed kernel is n²qχ(2)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projectivetriple-scaledequalitytriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "projectiveTriple_scaledEqualityTriple_translation_correlation"), H("Signed kernel against equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Swapping the first two coordinates reverses the sign when χ(−1) = −1, giving −n²qχ(2)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projectivetriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "projectiveTriple_translation_correlation"), H("Signed kernel against signed kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed pairing is −nq. The finite triples contribute q(2−q), each of the three single-infinity placements contributes −q, and all other terms vanish."))),
                DescribeRole.Theorem)),
        []));
}
