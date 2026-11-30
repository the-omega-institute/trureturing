using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price;

internal sealed class LawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Covers of wires as identities between functions of bits", H("Covers of wires as identities between functions of bits"),
        Blocks(
            Paragraph(Text("For the proof of Theorem thm:laws (`Paper/Laws.lean`): a cover of a product of wires by products of wires is an identity between functions of bits (`WireId`); powers and products of products of wires; their values at a spectral point.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/Law.F_wires_two"),
                H("F_wires_two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The price of wires of n e bits.")))))));
}
