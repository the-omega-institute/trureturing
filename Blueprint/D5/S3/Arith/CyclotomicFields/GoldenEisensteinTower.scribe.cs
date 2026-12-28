using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenEisensteinTowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenEisensteinTower", H("Exact Eisenstein tower grade and balanced Smith arithmetic"), Blocks(
            Describe.Lean(DescribeId.Create("grade-mod"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_mod"),
                H("Uniformizer grade residue"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For i strictly below e, the grade e times v plus i has remainder i modulo e."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("grade-separation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_separation"),
                H("Exact grade separation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two grades indexed by residues strictly below e can be equal only when their residue indices coincide."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("grade-floor"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor"),
                H("Positive coefficient grade floor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A coefficient valuation at least one yields an integral grade at least e."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("grade-floor-eq"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.grade_floor_eq"),
                H("Sharp grade floor equality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive ramification degree, a bounded residue index and valuation at least one, equality at the grade floor holds exactly at index zero and valuation one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("balanced-layer"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_layer"),
                H("Exact balanced filtration layer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For b=e times a plus r with r less than e, the truncated layer length min(e,b−j times e) has the exact three-case value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("balanced-exponent-sum"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.balanced_exponent_sum"),
                H("Balanced exponent sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two adjacent Smith exponents with the stated multiplicities sum exactly to the uniformizer quotient length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("below-lift-prefix"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.below_lift_prefix"),
                H("Exact multiplicative lift prefix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the below-threshold bounds and recurrence, the integer lift sequence equals p to the current index through the prescribed prefix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("above-lift-tail"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower.above_lift_tail"),
                H("Exact additive lift tail"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the above-threshold recurrence, the lift sequence grows exactly by e times the number of subsequent indices."))), DescribeRole.Theorem))));
}
