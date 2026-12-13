using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class BayesDecisionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/BayesDecision";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth decisions on sampled bilateral words.", H("Depth decisions on sampled bilateral words"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-word-success-transport"),
                DeclarationHandle.Create(Owner + ".wordSuccess_eq_classified"),
                H("Finite endpoint laws compute success on the sampled words"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With equal priors for the two depths, the class probabilities give the same success as the two uniform word experiments. This applies to every decision that acts on a function of the common endpoint."))),
                DescribeRole.Theorem))));
}
