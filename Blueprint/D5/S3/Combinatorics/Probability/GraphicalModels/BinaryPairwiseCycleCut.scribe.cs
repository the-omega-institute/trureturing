using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.GraphicalModels;
internal sealed class BinaryPairwiseCycleCutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "BinaryPairwiseCycleCut", H("Exact cycle graphical cut characterization"), Blocks(
            Describe.Lean(DescribeId.Create("cycle-odd-pattern-cost-path"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleCut.closing_cut_iff_path"),
                H("Odd cut costs characterize the closing disagreement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an arbitrary finite path of disagreement margins in the interval [0,N], the minimal mismatch costs over even and odd edge-mark patterns satisfy an exact two-state recurrence. Requiring every odd pattern on the path with its closing edge to have mismatch cost at least N is equivalent to membership of the closing disagreement in the parity-path interval. The proof covers all marks recursively, including empty paths."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-interval-parity-endpoint-box"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleCut.range_disagreement_endpoints"),
                H("Path parity and singleton endpoint-box intersection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under actual adjacent binary edge-box constraints, the reachable endpoint disagreement interval is exactly the parity-cost interval clipped only by the two endpoint singleton margins. The proof converts the native integer overlap recurrence into disagreement coordinates and removes all redundant intermediate endpoint boxes by exact inequalities."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-integer-cut-sufficiency"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleCut.integer_cycle_cut_sufficiency"),
                H("Native cut sufficiency for integer cycle margins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every assignment of integer singleton and adjacent 11 masses satisfying the binary edge boxes and all odd cycle cut inequalities admits a literal nonnegative integer full cycle table. The proof closes the native path endpoint interval at the final edge, constructs actual integer incidence columns and sums the rows. No cut-polytope or semigroup-normality premise is used."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-integer-cut-characterization"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleCut.actual_cycle_integer_cut_characterization"),
                H("Exact cycle cut characterization at arbitrary integer margins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary integer total, vertex and edge margins on the actual cycle, local binary edge boxes and all odd pattern inequalities are equivalent to existence of a nonnegative real table; the sufficiency direction actually constructs an integer table. Necessity follows by deriving path endpoint overlaps from arbitrary real assignments. This closes the integer-margin cycle cut bridge by direct path construction. Rational target-cell scaling and the explicit real cap minimum are separate further steps."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-cuts-signed-form"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleCut.signed_cut_iff"),
                H("Equivalence of odd mismatch costs and signed cut inequalities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every list of edge disagreements, the inductively defined odd pattern cost equals the mark-count multiple of N minus its signed disagreement sum. The odd cost inequalities are exactly the signed inequalities whose right-hand coefficient is mark count minus one. Exact finite list membership and scaling lemmas identify all patterns, independently of the value of N."))),
                DescribeRole.Theorem)
        )));
}
