using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Complementary;

internal sealed class PetzAffineRiskTransportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Complementary/PetzAffineRiskTransport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal squared-risk transport for affine tilts and its integrated lower bound.",
        H("Affine transport of optimal squared risk"),
        Blocks(
            Entry("optimal-risk-transport", "bayes_risk_affine_transport",
                "Comparison of optimal risks for the same experiment family",
                "Fix a finite label type and a nonempty family of experiments with finite outcomes. "
                + "The outcomes may depend on the experiment. Prior masses and conditional outcome "
                + "weights are nonnegative, and predictions take arbitrary real values. For scores "
                + "in [lower, upper] and t ≥ 0 with 1+t lower > 0, replace each mass p by p(1+t x) "
                + "and each score x by x/(1+t x). The new infimum is at least the original infimum "
                + "divided by (1+t upper)³. Clipping and pulling back each prediction keeps its "
                + "experiment fixed."),
            Entry("left-moment", "bayes_risk_affine_left_moment",
                "Integrated optimal-risk lower bound",
                "If lower > −1 and the tilted risk multiplied by t is interval integrable, its "
                + "integral from zero to one is at least the original optimal risk divided by "
                + "2(1+upper)². The proof evaluates the exact integral of t/(1+t upper)³. The "
                + "choice of experiment family and the relation to channel entropy remain separate "
                + "premises in the application."))));

    private static DocumentBlock Entry(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
