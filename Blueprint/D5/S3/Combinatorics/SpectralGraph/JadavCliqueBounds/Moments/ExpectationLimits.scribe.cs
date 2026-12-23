using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class ExpectationLimitsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExpectationLimits",
            "Limits of the first four trace expectations on the binomial graph law.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.SpecificLimits.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.Nat.Choose.Cast")),
        H("Limits of the exact trace expectations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("center-lap-four-expectation-limit"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/ExpectationLimits.centerLap_four_expectation_limit"),
                H("Limits of the exact trace expectations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first four limits are zero, one, zero, two for adjacency and zero, two, zero, nine for the Laplacian. The pair counts supply the nonvanishing part of each fourth moment."))),
                DescribeRole.Theorem))));
}
