using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.CaseI;

internal sealed class HubDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two hubs for a balanced set", H("Two hubs for a balanced set"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/CaseI/Hub.inner_hubDir"),
                H("inner_hubDir"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The end of the pair {a, b}, a < b, at a stands at e_a / 2 and the end at b at -e_a / 2. For a balanced set A there is a point x of norm 2 / (9 √k) such that the sum of the distances from the ends in A to x and from the other ends to -x is at most k (k - 1) / 2 - 4 k / 81.")))))));
}
