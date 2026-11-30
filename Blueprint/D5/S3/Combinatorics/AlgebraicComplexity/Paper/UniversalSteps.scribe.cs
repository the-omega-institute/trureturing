using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class UniversalStepsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Cutting computations\": the universal automaton is exact", H("The paper, section \"Cutting computations\": the universal automaton is exact"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/UniversalSteps.prop_universal_series"),
                H("prop_universal_series"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: proof of Proposition prop:universal, exactness and time.** The series of the automaton has the value pv(z) in O((|z|+τ) lg(|z|+τ)²) letters.")))))));
}
