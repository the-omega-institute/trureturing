using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class EdgeWordsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeWords",
            "Expected products and trace expansions for finite edge words.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.LinearAlgebra.Matrix.Trace"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Probability.Moments.Variance")),
        H("Cancellation of a singleton edge"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-word-coeff-singleton"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeWords.integral_wordCoeff_singleton"),
                H("Cancellation of a singleton edge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expand a matrix power as a sum over edge words. Independent standardized Bernoulli variables factor the expectation by edge multiplicity, and a coordinate used exactly once has mean zero."))),
                DescribeRole.Theorem))));
}
