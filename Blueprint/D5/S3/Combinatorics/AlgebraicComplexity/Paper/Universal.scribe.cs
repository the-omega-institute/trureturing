using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class UniversalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Cutting computations\": the universal automaton", H("The paper, section \"Cutting computations\": the universal automaton"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Universal.prop_universal"),
                H("prop_universal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Proposition prop:universal.** \"There are a tape automaton and a constant C such that its value, on the standard code of an instance z as a word, in t steps, is pv(z) whenever z is τ-plain and t ≥ C(|z|+τ) lg(|z|+τ)².\"")))))));
}
