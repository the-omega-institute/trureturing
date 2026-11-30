using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price;

internal sealed class BorderFewDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The choice among a few terms", H("The choice among a few terms"),
        Blocks(
            Paragraph(Text("A spectral point at a sum of |J| terms, exact or up to ε: the choice of the term costs |J| only to the exponent of the unit tensor on the parties that hold legs. Proof: tensor powers, types of words, N-th roots.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/BorderFew.of_sumRestr"),
                H("of_sumRestr"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("An exact sum of restrictions is a sum up to ε with denominators 1.")))))));
}
