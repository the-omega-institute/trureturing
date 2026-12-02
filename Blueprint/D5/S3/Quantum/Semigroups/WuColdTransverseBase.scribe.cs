using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuColdTransverseBaseDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuColdTransverseBase.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform weighted transverse deficit Hessian lower bound at the cold Gibbs base.",
        H("Transverse Hessian at the cold Gibbs base"),
        Blocks(
            Paragraph(Text("Use the four occupation states of one cold signed CAR mode and one tracial spectator " +
                "in Wu, arXiv:2610.33686v1, equation (3.54). Here t is the inverse cold ratio, " +
                "Mₜ(X) = diag(√t I,I) X diag(√t I,I) in cold-first order, and ‖·‖ is the operator norm. " +
                "For Hermitian Y, Wₜ(Y) is t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS².")),
            Entry("transverse-derivative", "hasDerivAt_operatorDeficit_transverse_base", "Second derivative of the physical deficit",
                "For t > 0 and a Hermitian direction Y with zero same-spectator entries, the actual deficit on the relative line I+bY has second derivative at zero equal to twice the energy quadratic coefficient minus twice the coefficient-scaled entropy quadratic coefficient.", DescribeRole.Theorem),
            Entry("transverse-hessian-bound", "transverse_base_deficit_hessian_lower_bound", "Weighted transverse deficit curvature",
                "For 0 < t ≤ 1/32 and a Hermitian Y in the kernel of spectator occupation pinching, the second derivative at zero is at least (9/4) Wₜ(Y). The CFC logarithm uses the integrated pair kernel, including coincident levels.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
