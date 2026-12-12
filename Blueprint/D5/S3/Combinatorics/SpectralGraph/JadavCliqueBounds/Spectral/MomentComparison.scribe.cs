using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class MomentComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/MomentComparison",
            "Strict clique-bound comparisons from four trace moments and clique growth.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.SpecificLimits.Basic")),
        H("The moment limits imply the graph comparison along a filter"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eventually-spectral-comparison"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/MomentComparison.eventually_spectral_comparison"),
                H("The moment limits imply the graph comparison along a filter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix an interior edge probability and assume the relevant trace limits and the availability of sufficiently large cliques along the filter. The leading eigenvalue estimate and the separated squared spectral energies give the bound chain with positive denominators."))),
                DescribeRole.Theorem))));
}
