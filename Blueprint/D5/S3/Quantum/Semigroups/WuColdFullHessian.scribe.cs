using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuColdFullHessianDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuColdFullHessian.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform weighted variation of Wu's full cold cubic deficit Hessian.",
        H("Uniform variation of the full cold deficit Hessian"),
        Blocks(
            Paragraph(Text("Use the four occupation states of one cold signed CAR mode and one tracial spectator " +
                "in Wu, arXiv:2610.33686v1, equation (3.54). Here t is the inverse cold ratio, " +
                "Mₜ(X) = diag(√t I,I) X diag(√t I,I) in cold-first order, and ‖·‖ is the operator norm. " +
                "For Hermitian Y, Wₜ(Y) is t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS².")),
            Entry("relative-deficit", "deficit", "Relative Gibbs deficit",
                "The deficit is Wu's exponent-three operator deficit evaluated on the root Mₜ(I+H) with ratios 1/t and 1.", DescribeRole.Definition),
            Entry("directional-hessian", "deficitHessian", "Directional deficit Hessian",
                "The Hessian is the second real derivative at zero of the deficit at H+yY.", DescribeRole.Definition),
            Entry("full-hessian-variation", "deficitHessian_variation", "Weighted full Hessian variation",
                "For every 0 < t ≤ 1/32 and Hermitian H,Y with ‖H‖ ≤ 1/16, the magnitude of the Hessian variation between H and zero is at most 1,799,952 ‖H‖ Wₜ(Y). The coefficient is the sum of the cubic, spectral-log, and mass-log coefficients 2,000, 784, and 1,797,168.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
