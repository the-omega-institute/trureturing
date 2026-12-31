using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Orthostochastic;
internal sealed class OrthostochasticComplementaryDefectSoundnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "OrthostochasticComplementaryDefectSoundness", H("Soundness of complementary defect graph filters"), Blocks(
            Describe.Lean(DescribeId.Create("complementary-edge-values-of-vertex-zero"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_edge_values_of_vertex_zero"),
                H("Complementary matching values from zero vertex sums"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a literal six-edge weighted complete graph on four vertices, zero sums incident to every vertex force equal values on complementary edges and a zero sum of the three matching values."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchor-defect-zero-implies-balance"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.anchor_defect_zero_implies_balance"),
                H("Zero anchored defect yields an actual signed balance"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an actual positive anchor product and a genuine row balance, the signed weighted defect factors exactly as the difference of the two inner products. If this defect sum vanishes, the column-derived signs give another genuine balance."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unique-row-witness-zero-defect-agreement"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.unique_row_witness_zero_defect_agreement"),
                H("Unique normalized row witness forces local agreement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an actual positive four-by-four magnitude matrix, zero anchored signed defect on a uniquely normalized row pair forces equality of the column-derived signs with its row witness. This supplies the unique-witness support implication used in the finite classification."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("complementary-support-mismatch-forces-second-witness"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_support_mismatch_forces_second_witness"),
                H("Complementary support mismatch forces a second genuine local witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the complementary edge has no incident sign defect at the anchor and the actual matching signed sums coincide, a remaining sign discrepancy on the other row pair constructs two distinct normalized real sign vectors satisfying its actual finite radical balance. This is the soundness statement for forcing a multiply-balanced graph edge from a support mismatch."))), DescribeRole.Theorem)
        )));
}
