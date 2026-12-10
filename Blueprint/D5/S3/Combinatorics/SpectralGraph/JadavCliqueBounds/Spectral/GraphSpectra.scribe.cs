using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class GraphSpectraDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/GraphSpectra",
            "Adjacency and Laplacian spectra and the effect of centering.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.SimpleGraph.LapMatrix")),
        H("From the spectral estimates to the three bound quotients"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("graph-bound-chain"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/GraphSpectra.graph_bound_chain"),
                H("From the spectral estimates to the three bound quotients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the actual graph, strict separation between the three spectral quantities and an upper bound for the Laplacian energy give three positive denominators and a strict quotient chain below an available clique size."))),
                DescribeRole.Theorem))));
}
