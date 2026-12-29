using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class FixedAlphabetMarkovDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "FixedAlphabetMarkov",
        H("Fixed alphabet categorical Markov obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("fixed-alphabet-exact-fibre"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/FixedAlphabetMarkov.literal_incidence_exact_two_fibre"),
                H("Two tables in the literal marginal fibre"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "On disjoint even cycles the third marginal forces an integer recurrence with multiplier equal to the half-cycle length. The two signs on the first cycle force the remaining integer coefficient to be zero or one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-alphabet-exact-degree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/FixedAlphabetMarkov.primitive_degree"),
                H("Exact mass of the positive move"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The positive mass is the half-cycle length times the geometric sum of the signed block coefficients. The negative part has the same mass by the first marginal."))), DescribeRole.Theorem),
            Paragraph(Text("The general Steinitz upper bound and preservation in the zero-bottom controlled-meet completion are written proofs, not Lean claims of these declarations.")))));
}
