using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cross;

internal sealed class DataDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Estimates for the crossing inequality", H("Estimates for the crossing inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Data.lower_bound"),
                H("lower_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("For Paper.prop_crossing_class_size, prop_crossing_products and prop_crossing_tensors (Paper/Crossing.lean): logarithms are small against square roots, and the number of states of energy about p²n.")))))));
}
