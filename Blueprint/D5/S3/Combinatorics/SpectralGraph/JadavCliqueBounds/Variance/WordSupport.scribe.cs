using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Variance;

internal sealed class WordSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordSupport",
            "Connected edge support for words with nonzero matrix trace.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic")),
        H("The contributing pair has connected support"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pair-support-connected"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordSupport.pair_support_connected"),
                H("The contributing pair has connected support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonzero trace has a closed running sequence of matrix indices. For two such words sharing an edge, these sequences connect the endpoints of all edges in the union."))),
                DescribeRole.Theorem))));
}
