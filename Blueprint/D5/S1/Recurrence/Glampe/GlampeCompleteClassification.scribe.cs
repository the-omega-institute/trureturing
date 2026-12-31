using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Glampe;
internal sealed class GlampeCompleteClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Glampe/GlampeCompleteClassification.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete classification of the actual Glampe et al. gibonacci polynomial multiplier problem.",
        H("Glampe equation (9)-(10): complete classification"),
        Blocks(
            Paragraph(Text("Glampe, Joshi, Malla, Richey and Wright, Polynomial Identities for Generalized Fibonacci Sequences, arXiv:2610.15131v1, section 1 equations (9)-(10) and section 5. This exact native theorem enumerates every integer branch under the original nonzero seed and nonzero recurrence coefficients, arbitrary positive multiplier and characteristic-zero coefficient field. No assumed characteristic roots, multiplicative independence, approximate calculations or finite search replace any general proof. Actual suppliers cover geometric, repeated characteristic root, unit root, real reciprocal, periodic unit and nonunit torsion-ratio branches as well as both rational and irreducible residual obstructions. Direct Lean4.35 joint compilation of all exact supplier source and this final module passed; normal separate import and CI checks remain part of the repository workflow.")),
            Describe.Lean(DescribeId.Create("classified"),
                DeclarationHandle.Create(Prefix + "Classified"),
                H("Classified"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Explicit ordered integer-only predicate, including every affirmative branch and no root or independence premises."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("remaining-nonunit-product"),
                DeclarationHandle.Create(Prefix + "remaining_nonunit_product"),
                H("remaining_nonunit_product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Outside the reciprocal and unit-periodic branches, the actual nonzero integer characteristic product is nonunit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("remaining-nontorsion"),
                DeclarationHandle.Create(Prefix + "remaining_nontorsion"),
                H("remaining_nontorsion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The excluded torsion cases precisely cover all three possible ratio equations in the nonunit branch."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-eq10-complete-classification"),
                DeclarationHandle.Create(Prefix + "actual_eq10_complete_classification"),
                H("actual_eq10_complete_classification"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Complete original Eq9/10 gibonacci multiplier classification for every positive multiplier, all nonzero integer seeds and recurrence coefficients, and arbitrary characteristic-zero fields."))), DescribeRole.Theorem)
        )));
}
