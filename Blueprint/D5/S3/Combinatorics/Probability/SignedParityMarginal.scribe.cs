using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class SignedParityMarginalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "SignedParityMarginal", H("Exact signed parity marginal defect"), Blocks(
            Describe.Lean(
                DescribeId.Create("sum-edge-mass"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SignedParityMarginal.sum_edgeMass"),
                H("Total expected cardinality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of marginal masses equals the signed expectation of pattern cardinality."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("odd-law-distance-lower"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SignedParityMarginal.odd_law_distance_lower"),
                H("Sharp negative-mass lower inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An odd-supported signed law of mass one can lower total expected Hamming weight only by its negative mass times the maximal odd-weight difference."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repair-neg-mass"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_negMass"),
                H("Exact negativity of the repair witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit singleton positive masses and maximal-pattern negative mass are disjoint and have prescribed total negativity."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repair-total"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_total"),
                H("Repair mass identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The total signed mass is exactly the sum of requested marginals plus the weight-difference correction."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repair-marginal"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_marginal"),
                H("Repair realizes every requested marginal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The maximal odd-pattern subtraction exactly cancels the added coordinate corrections."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repair-odd-support"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SignedParityMarginal.repair_odd_support"),
                H("Repair support retains odd parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Singletons and the chosen odd pattern are the only possible nonzero entries."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-negative-mass"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/SignedParityMarginal.exact_negative_mass"),
                H("Exact minimum negative mass in the forbidden simplex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative requested means summing at most one and a maximal odd pattern of size at least three, the minimum negative mass is the deficit divided by the maximal odd cardinality minus one; an explicit signed law attains it."))), DescribeRole.Theorem))));
}
