using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance;

internal sealed class WordBoundsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordBounds",
            "Bounds for the scalar coefficients and matrix traces in the variance sum.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset")),
        H("A uniform bound on each covariance summand"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("abs-pair-covariance-le"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordBounds.abs_pair_covariance_le"),
                H("A uniform bound on each covariance summand"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For fixed p and order k, the standardized edge variables and the bounded supported matrix entries bound each individual coefficient and trace product uniformly over the graph sizes."))),
                DescribeRole.Theorem))));
}
