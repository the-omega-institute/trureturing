using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class ComparisonEventDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEvent",
            "Probability convergence for the comparison event from spectral moment tails.",
            "evidence-not-specified-by-formal-manifest"),
        H("The spectral comparison event under the binomial graph law"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cliquebound-probability-tendsto-one-of-moments"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/ComparisonEvent.cliquebound_probability_tendsto_one_of_moments"),
                H("The spectral comparison event under the binomial graph law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For fixed interior p, the moment tail hypotheses and the clique estimate hold together on a set of probability tending to one under the actual binomial graph laws."))),
                DescribeRole.Theorem))));
}
