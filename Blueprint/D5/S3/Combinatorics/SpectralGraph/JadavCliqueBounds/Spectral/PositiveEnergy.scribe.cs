using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class PositiveEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/PositiveEnergy",
            "Polynomial bounds for the squared positive parts of real spectra.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.Order.Chebyshev"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.Matrix.Spectrum"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.Real.Sqrt"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Tactic.Linarith"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Tactic.Ring")),
        H("A polynomial bound for signed squares"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-square-certificate"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/PositiveEnergy.signedSquare_certificate"),
                H("A polynomial bound for signed squares"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The polynomial inequality compares the function x times its absolute value with a linear and cubic polynomial. Summing its bounds controls the squared positive and negative parts using the first four moments."))),
                DescribeRole.Theorem))));
}
