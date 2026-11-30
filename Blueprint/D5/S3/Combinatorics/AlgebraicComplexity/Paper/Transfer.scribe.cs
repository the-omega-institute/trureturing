using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class TransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, appendices A and B: constants in KK", H("The paper, appendices A and B: constants in KK"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Transfer.lem_transfer_approx"),
                H("lem_transfer_approx"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Lemma lem:transfer-approx.** \"An approximating circuit for a polynomial with integer coefficients, over a field of characteristic p, gives one of the same size with constants in KK[ε,ε⁻¹] and output in f + εKK[ε][x]\": the constants are cut off, and the argument of Lemma lem:transfer is applied to their coefficients.")))))));
}
