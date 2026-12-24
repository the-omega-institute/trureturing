using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance;

internal sealed class TraceProbabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceProbability",
            "Chebyshev transfers trace expectation limits to the spectral comparison.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.SpecificLimits.Basic")),
        H("From trace expectation limits to the clique comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cliquebound-probability-tendsto-one-of-trace-means"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/TraceProbability.cliquebound_probability_tendsto_one_of_trace_means"),
                H("From trace expectation limits to the clique comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a fixed interior p, convergence of the first four mean traces and the inverse-order variance bounds yield the two families of concentration statements by Chebyshev. They give the requisite moment tails for the exact graph comparison event."))),
                DescribeRole.Theorem))));
}
