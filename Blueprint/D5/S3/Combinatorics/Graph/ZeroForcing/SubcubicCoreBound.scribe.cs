using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicCoreBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arithmetic incidence bounds restrict the core size in a strict rank-three failure.",
        H("Numerical bounds for the complement component"),
        Blocks(Describe.Lean(
            DescribeId.Create("subcubic-core-order-bound"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCoreBound.core_order_le"),
            H("Core order at most nine"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let n be the ambient order from 11 through 34, m the core order, q the number of eligible pairs, s the number of productive pairs, and t the number of productive triples, between one and n. Let x and y count successful triples and quadruples. The numerical hypotheses are 3t ≤ 2s, s ≤ q, (n−4)s + 3t ≤ 3x, (n−12)s + 13t ≤ x + (12−n)s with natural subtraction, (n−9)q + 4t ≤ x, y ≤ (n−4)t, and m + t ≤ q + 2 + floor(t/4). Under the strict inequality x squared less than n choose 2 times y, the core has at most nine vertices, and at most eight when n is at least 12. The proof eliminates s by its lower bound and the deletion inequality supplies a lower bound for q under the negated conclusion. It then checks only the finite ranges of n and t."))),
            DescribeRole.Theorem))));
}
