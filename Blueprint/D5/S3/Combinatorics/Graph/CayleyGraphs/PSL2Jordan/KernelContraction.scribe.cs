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
                Blocks(Paragraph(Text("For a finite field F and a coefficient field K, cast the integer-valued projective determinant character to K. The resulting kernel is cyclic, its third-coordinate sums vanish in odd characteristic of F, and swapping the first two coordinates negates it when χ(−1) = −1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-contractpair-injective"),
                DeclarationHandle.Create(Prefix + "projective_contractPair_injective"), H("Independence of the contracted copies"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of odd characteristic and a coefficient field K of characteristic zero, contraction against the equality and signed kernels is injective on pairs of mean-zero functions on the projective line. Diagonal evaluation isolates the equality contraction. At infinity, the full quadratic-character correlation gives the Gram entries of the signed translates, q−1 on the diagonal and −1 otherwise, where q = |F|."))),
                DescribeRole.Theorem)),
        []));
}
