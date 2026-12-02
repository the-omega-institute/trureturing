using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuColdMassHessianDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuColdMassHessian.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform weighted Hessian variation for the cubic mass logarithm.",
        H("Cold cubic mass-log Hessian"),
        Blocks(
            Paragraph(Text("Use the four occupation states of one cold signed CAR mode and one tracial spectator " +
                "in Wu, arXiv:2610.33686v1, equation (3.54). Here t is the inverse cold ratio, " +
                "Mₜ(X) = diag(√t I,I) X diag(√t I,I) in cold-first order, and ‖·‖ is the operator norm. " +
                "For Hermitian Y, Wₜ(Y) is t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS².")),
            Entry("mass-log", "massLog", "Cubic mass logarithm",
                "For the physical root A = Mₜ(I+H), put T = Re Tr(A³). The mass term is T log(T/2).", DescribeRole.Definition),
            Entry("mass-log-hessian", "massLogHessian", "Directional mass-log Hessian",
                "The Hessian is the second real derivative at zero on the line H+yY.", DescribeRole.Definition),
            Entry("mass-log-mixed", "hasDerivAt_massLogHessian", "Weighted mass-log mixed derivative",
                "For 0 < t ≤ 1/32, Hermitian H with operator norm at most 1/16, and Hermitian K,Y, the derivative d along H+kK exists and α(1/t)|d| ≤ 1,797,168 ‖K‖ Wₜ(Y).", DescribeRole.Theorem),
            Entry("mass-log-variation", "hessian_variation", "Weighted mass-log Hessian variation",
                "Under the same temperature and center bounds, for Hermitian H,Y the variation of the directional Hessian from zero, scaled by α(1/t), is at most 1,797,168 ‖H‖ Wₜ(Y).", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
