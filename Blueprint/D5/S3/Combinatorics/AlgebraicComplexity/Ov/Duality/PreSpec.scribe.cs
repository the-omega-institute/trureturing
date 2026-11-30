using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Duality;

internal sealed class PreSpecDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gauges", H("Gauges"),
        Blocks(
            Paragraph(Text("A gauge (in Lean: `PreSpec`) is what a spectral point becomes when \"multiplicative\" is weakened to \"submultiplicative\". Such a function is easy to write down, as an infimum over certificates; `Paper.prop_gauge` finds a spectral point below it. (Paper: the subsection \"Gauges\". The zero tensor is covered by the empty family, so a gauge is 0 at it.)")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Duality/PreSpec.mono"),
                H("mono"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A gauge is monotone under restriction.")))))));
}
