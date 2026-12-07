using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.Cyclotomic;
internal sealed class TruncatedRotationCriterionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime-power rotation in a nilpotent chain ring",
        H("Prime-power rotation in a nilpotent chain ring"), Blocks(
            Describe.Lean(DescribeId.Create("prime-rotation-single-exceptional-factor"),
                DeclarationHandle.Create("D5/S3/Factorization/Cyclotomic/TruncatedRotationCriterion.primeRotationCriterion"),
                H("One exceptional shifted cyclotomic factor governs the full rotation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the depth of the prime equals the degree of one prime-power cyclotomic factor, the rotation equation is equivalent to one divisibility inequality for that actual evaluated factor. For every other factor the coefficient shape and its exact uniformizer depth are derived, then eliminated through the full product. The statement starts from a nilpotent chain-ring presentation; constructing that presentation from a WSS class group is not asserted here."))),
                DescribeRole.Theorem))));
}
