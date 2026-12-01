using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class H3CoreDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/H3Core";
    private const string Digest = "Copositive three-branch matrices are SPN.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("The signed three-branch copositive core"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spn-of-cop-branch-matrix"),
                DeclarationHandle.Create(Module + ".spn_of_cop_branchMatrix"),
                H("The normalized three-branch core"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The matrix has two hubs u, v and three pairs of branch vertices " +
                        "xᵢ, yᵢ, with all diagonal entries equal to one. The shared hub edge is −r, " +
                        "the u–xᵢ edges are −cᵢ, the v–yᵢ edges are −dᵢ, and the matching branch " +
                        "entries are tᵢ. All remaining off-diagonal entries vanish. The parameters " +
                        "r, cᵢ and dᵢ are strictly positive and tᵢ are nonnegative. Copositivity " +
                        "implies an SPN decomposition with unrestricted supports of both summands.")),
                    Paragraph(Text("A vanishing tᵢ leaves at most two positive unordered pairs, " +
                        "so the sparse-positive theorem applies. If all matching entries are positive, " +
                        "fix ε > 0 and divide the matrix plus ε times the identity by 1 + ε. The result " +
                        "has unit diagonal and the same signed support, with the original " +
                        "off-diagonal magnitudes divided by 1 + ε.")),
                    Paragraph(Text("Every principal block on both hubs and one vertex per branch " +
                        "is a copositive Z-matrix, because it contains no matching branch pair. " +
                        "It is PSD by the COP Z-matrix inequality. The corresponding regularized " +
                        "block is the positive scaling of this PSD block plus ε times the identity, " +
                        "which is positive definite. This holds for every selection.")),
                    Paragraph(Text("The positive-entry box theorem of H3ContactBridge now applies. " +
                        "Its vanished-branch case follows from the same two-positive-pair theorem. " +
                        "Continuity at ε = 0 and closedness of the SPN cone return an SPN decomposition " +
                        "of the original normalized matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spn-of-cop-branch-matrix-with-diagonal"),
                DeclarationHandle.Create(Module + ".spn_of_cop_branchMatrixWithDiagonal"),
                H("Arbitrary diagonal entries"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the same signed off-diagonal pattern, allow an arbitrary real " +
                        "diagonal a compatible with copositivity. For a positive diagonal, the " +
                        "nonnegative diagonal congruence with factors 1/√aⱼ gives the normalized " +
                        "matrix. Its off-diagonal magnitudes are multiplied by the two corresponding " +
                        "positive factors, preserving the required signs. Apply the normalized " +
                        "core theorem, then use the inverse congruence with factors √aⱼ to transfer " +
                        "the SPN decomposition to the original matrix.")),
                    Paragraph(Text("Copositivity forces every diagonal entry to be nonnegative. " +
                        "Adding ε times the identity therefore supplies a positive diagonal for " +
                        "every ε > 0, and SPN closedness removes the regularization. This handles " +
                        "the signed H3 matrix required after the path and sign-pattern reductions " +
                        "for the full finite T5 subdivision problem. " +
                        "https://github.com/the-omega-institute/trureturing/issues/37576."))),
                DescribeRole.Theorem))));
}
