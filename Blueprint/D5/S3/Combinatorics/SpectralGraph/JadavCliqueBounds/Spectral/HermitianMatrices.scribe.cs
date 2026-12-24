using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class HermitianMatricesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/HermitianMatrices",
            "Ordered matrix spectra and positive energies under Hermitian perturbations.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.Matrix.PosDef")),
        H("Interlacing for a constant-entry perturbation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("matrix-ones-interlacing"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/HermitianMatrices.matrix_ones_interlacing"),
                H("Interlacing for a constant-entry perturbation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The all-ones matrix is the rank-one matrix of the constant vector. The resulting interlacing is expressed with the same antitone eigenvalue indexing as the graph spectra."))),
                DescribeRole.Theorem))));
}
