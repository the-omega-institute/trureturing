using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenTameTowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenTameTower", H("Exact finite golden tame tower growth arithmetic"), Blocks(
            Describe.Lean(DescribeId.Create("weighted-refinement"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.weighted_refinement"),
                H("Exact weighted finite refinement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying the prior signed residue weights by a coefficient constant on the refined cell preserves the exact sum law."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("recurrence-strict"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_strict"),
                H("Strict principal threshold recurrence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive rational input and multiplier greater than one, the min recurrence lower bound forces strict growth."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("recurrence-low"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_low"),
                H("Below-threshold recurrence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the linear threshold inequality holds, the min recurrence lower bound is the multiplicative lower bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("recurrence-positive"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.recurrence_positive"),
                H("Positive recurrence at every index"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive initial input stays positive under the stated min recurrence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("below-threshold-product"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.below_threshold_product"),
                H("Multiplicative lower bound below threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a sequence still lies below the threshold at index j, its value is at least the initial value multiplied by p to the power j."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rank-crossing"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.rank_crossing"),
                H("Explicit rank crossing bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive initial value with the stated rank lower bound must cross the threshold by any index R satisfying the strict rank inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("linear-after-threshold"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.linear_after_threshold"),
                H("Exact additive growth past threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A recurrence with unit increments above the threshold grows by exactly k after k further indices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("total-linear-growth"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenTameTower.total_linear_growth"),
                H("Finite total additive growth"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the prescribed additive increments over a finite index type gives exactly its cardinality times the increment."))), DescribeRole.Theorem))));
}
