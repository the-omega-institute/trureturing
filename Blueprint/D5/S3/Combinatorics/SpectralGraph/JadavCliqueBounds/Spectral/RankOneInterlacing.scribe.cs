using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class RankOneInterlacingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RankOneInterlacing",
            "Rank-one interlacing of ordered Hermitian eigenvalues.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional")),
        H("Rank-one interlacing of Hermitian spectra"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rank-one-interlacing"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RankOneInterlacing.rankOne_interlacing"),
                H("Rank-one interlacing of Hermitian spectra"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the hyperplane orthogonal to the perturbing vector the Rayleigh quotients agree. Complementary spectral subspaces give the inequalities between successive ordered eigenvalues."))),
                DescribeRole.Theorem))));
}
