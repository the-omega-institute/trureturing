using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class PricesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Tensors, prices and duality\": prices", H("The paper, section \"Tensors, prices and duality\": prices"),
        Blocks(
            Paragraph(Text("The subsection \"Prices\". The definitions are in Nc/Price/Basic.lean.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Prices.lem_hubs_further"),
                H("lem_hubs_further"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Lemma lem:hubs as printed, \"for two further parties o₁, o₂\": the parties are I₁ ⊔ I₂ and the two hubs.")))))));
}
