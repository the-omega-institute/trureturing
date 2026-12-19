using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class OddRowCompletionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Completing a family by one row.",
        H("Odd positive multiplicities"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-insert-iff"),
                DeclarationHandle.Create(Prefix + "odd_insert_iff"),
                H("Which rows complete the family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Among the points already used, the additional row must contain exactly those of even multiplicity. Any newly used point occurs once, so the condition also suffices."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-completion-unique"),
                DeclarationHandle.Create(Prefix + "odd_completion_unique"),
                H("Uniqueness for nonempty biplane subfamilies"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a symmetric 2-(56,11,2) design two successful candidates agree on any selected row. Its two common points with one candidate would then lie in three rows if the candidates differed."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns"))]));
}
