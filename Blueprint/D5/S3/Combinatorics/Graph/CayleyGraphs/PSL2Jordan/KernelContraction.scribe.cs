using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class KernelContractionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Injective projective contractions", H("Injective projective contractions"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-signedprojectivekernel"),
                DeclarationHandle.Create(Prefix + "signedProjectiveKernel"), H("Signed kernel in the affine chart"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cast the projective determinant character to the coefficient field. The signed kernel is cyclic, has zero sums in its third coordinate, and is alternating when χ(−1) = −1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-contractpair-injective"),
                DeclarationHandle.Create(Prefix + "projective_contractPair_injective"), H("Independence of the contracted copies"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Diagonal evaluation isolates the equality contraction. For the signed contraction at infinity, the translated character vectors have Gram entries q−1 on the diagonal and −1 otherwise. The mean-zero condition then recovers the remaining parameter."))),
                DescribeRole.Theorem)),
        []));
}
