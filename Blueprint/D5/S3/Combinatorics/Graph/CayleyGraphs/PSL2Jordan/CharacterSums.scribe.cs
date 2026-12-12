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
                Blocks(Paragraph(Text("For a finite field F of odd characteristic with χ(−1) = −1 and q = |F|, the sum of χ(u(u−1)v(v−1)(u+v)(u+v−2)) over u and v in F is 2−q. The full quadratic-character correlation gives the diagonal contribution −1 by taking the two shifts to be 0 and 1. Away from the diagonal, after excluding the zero terms with v = 0 or 1, the substitution s = u/v and t = (u−1)/(v−1) separates the factors."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projectivetriple"),
                DeclarationHandle.Create(Prefix + "projectiveTriple"), H("Projective determinant product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F, represent affine points by (a,1) and infinity by (1,0). The integer-valued kernel is the quadratic character of the cyclic product of the three pair determinants. Repeated points give zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-scaledequalitytriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "scaledEqualityTriple_translation_correlation"), H("Equality against equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of odd characteristic, write q = |F| and n = q+1. Pair the integer-valued scaled equality kernel nU with itself shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing is n³q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-scaledequalitytriple-projectivetriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "scaledEqualityTriple_projectiveTriple_translation_correlation"), H("Equality against the signed kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of odd characteristic, write q = |F| and n = q+1. Pair the integer-valued scaled equality kernel nU with the signed kernel shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing over projective triples is n²qχ(2)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projectivetriple-scaledequalitytriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "projectiveTriple_scaledEqualityTriple_translation_correlation"), H("Signed kernel against equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of odd characteristic with χ(−1) = −1, write q = |F| and n = q+1. Pair the signed kernel with the integer-valued scaled equality kernel nU shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing over projective triples is −n²qχ(2)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projectivetriple-translation-correlation"),
                DeclarationHandle.Create(Prefix + "projectiveTriple_translation_correlation"), H("Signed kernel against signed kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of odd characteristic with χ(−1) = −1, write q = |F| and n = q+1. Pair the signed kernel with itself shifted by +1 in the first coordinate and −1 in the second, fixing infinity. The pairing over projective triples is −nq. The finite triples contribute q(2−q) and each of the three single-infinity placements contributes −q."))),
                DescribeRole.Theorem)),
        []));
}
