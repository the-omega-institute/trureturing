using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.End;

internal sealed class PermThmDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Roots and logarithms; substitutions at a code", H("Roots and logarithms; substitutions at a code"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/End/PermThm.lg_pow_transport"),
                H("lg_pow_transport"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("If `M ≤ v ^ b` and `(lg M) ^ (2 * b * E * a) ≤ M`, then `(lg v) ^ (E * (a + 1)) ≤ v` at large `v`.")))))));
}
