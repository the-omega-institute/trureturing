using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PStability;

internal sealed class PaddingScaleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PStability/PaddingScale.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exponential upward ratios can be placed at polynomial scales that defeat any fixed degree bound.",
        H("Padding and polynomial scales"),
        Blocks(
            Paragraph(Text("For each degree bound d, choose lengths comparable to the (d + 7)-th root of the upward ratio. The Appendix inequalities give both a polynomial upper bound on the downward ratio and an eventual lower bound against every polynomial of degree at most d.")),
            Describe.Lean(
                DescribeId.Create("appendix-bounds"), DeclarationHandle.Create(Owner + "AppendixBounds"),
                H("Comparison hypotheses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The structure carries nonnegativity of the upward and downward quantities and both inequalities relating them to the mixed quantity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("half-graph-padding"), DeclarationHandle.Create(Owner + "HalfGraphPadding"),
                H("Padding data"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A two-parameter padding operation has length twice the source size plus the padding count, preserves the upward ratio, and satisfies the comparison bounds. The source ratios have an exponential lower bound."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("p-stable"), DeclarationHandle.Create(Owner + "PStable"),
                H("Polynomially bounded families"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real polynomial bounds the downward function at the length of each member of the family."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("universal-bound"), DeclarationHandle.Create(Owner + "UniversalBound"),
                H("One bound with finite exceptions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A single real polynomial is required to have a finite violating set in every polynomially bounded family."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stable-family-above-degree"), DeclarationHandle.Create(Owner + "stable_family_above_degree"),
                H("One family for each degree bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the supplied padding data and every natural degree bound, there is a polynomially bounded family with unbounded lengths. Each polynomial of at most that degree is exceeded by every sufficiently long member, with a threshold allowed to depend on the polynomial."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-universal-polynomial"), DeclarationHandle.Create(Owner + "no_universal_polynomial"),
                H("Failure of the universal bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the family selected by the proposed polynomial's degree. Its unbounded lengths force infinitely many exceptions."))),
                DescribeRole.Theorem))));
}
