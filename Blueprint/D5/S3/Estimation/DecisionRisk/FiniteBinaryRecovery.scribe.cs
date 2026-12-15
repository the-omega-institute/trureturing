using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.DecisionRisk;

internal sealed class FiniteBinaryRecoveryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.";
    private static DocumentBlock Result(string id, string name, string title, string proof, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + name),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One two-row stochastic kernel simultaneously approximates an entire affine family.",
        H("Exact finite minimax recovery from a binary readout"),
        Blocks(
            Result("finite-binary-affine-endpoints", "affine_budget_iff",
                "One budget for every mixture is equivalent to an endpoint budget",
                "The recovered law is the same affine combination of the two recovered endpoint laws. "
                    + "Apply the triangle inequality to the signed residual at each label and sum. "
                    + "The two endpoint choices also belong to the full mixture interval.",
                DescribeRole.Theorem),
            Result("finite-binary-attained-budget", "finite_all_contrasts_budget_iff",
                "The larger class deficit determines the attainable budget",
                "In the positive-contrast case, invert the two endpoint observations to obtain "
                    + "nonnegative row constraints. Positive deficits give an event lower bound "
                    + "in each class. Balanced signed transfers meet the row constraints and match "
                    + "the larger deficit. When contrast vanishes, the constant reconstruction is exact.",
                DescribeRole.Theorem),
            Result("finite-binary-sum-adapter", "mass_toList",
                "Enumerated mass equals finite-set mass", "The enumeration counts each finset element once.",
                DescribeRole.Lemma),
            Result("finite-binary-filter-adapter", "mass_filter_toList",
                "Filtering commutes with the mass conversion", "Both selections retain exactly the true labels.",
                DescribeRole.Lemma),
            Result("finite-binary-tv-adapter", "tv_toList",
                "Finite-set total variation equals the enumerated half sum",
                "Convert the finite sum of absolute differences before multiplying by one half.",
                DescribeRole.Lemma))));
}
