using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Binomial;

internal sealed class ShiftedBinomialMersenneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact literal binary weight obstruction and all interior Mersenne half-slope signed-digit states.",
        H("Mersenne binary weight obstruction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weight"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight"),
                H("weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual number of one bits in the fixed-width binary expansion."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weight-le"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_le"),
                H("weight le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Binary Hamming weight is bounded by word width."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-low"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_low"),
                H("weight low"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A leading zero preserves binary Hamming weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-top"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_top"),
                H("weight top"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A leading one increases Hamming weight by exactly one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-all-ones"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_all_ones"),
                H("weight all ones"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The all-ones binary word has full Hamming weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-max-eq"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_max_eq"),
                H("weight max eq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Full binary Hamming weight forces the all-ones word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-single-zero"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.weight_single_zero"),
                H("weight single zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Weight one below full width is exactly one missing bit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-weight-step"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.binary_weight_step"),
                H("binary weight step"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each literal Mersenne binary digit transition cannot increase Hamming weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("upper"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.upper"),
                H("upper"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual Mersenne upper slope 2^(r+2)-1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lower"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.lower"),
                H("lower"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual Mersenne half-slope 2^(r+1)-1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("slopes-pos"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.slopes_pos"),
                H("slopes pos"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal Mersenne slopes are positive and strictly ordered."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-binary-step"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.actual_binary_step"),
                H("actual binary step"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual signed-digit core Step has exactly the three binary update possibilities used by the weight proof."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reach-weight-lower"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.reach_weight_lower"),
                H("reach weight lower"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every actual reachable interior word must have at least the target Hamming weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("missing-bit-reach"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.missing_bit_reach"),
                H("missing bit reach"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every single-zero word reaches the actual Mersenne target through literal rotations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mersenne-interior-iff-weight"),
                DeclarationHandle.Create("D5/S3/Arith/Binomial/ShiftedBinomialMersenne.mersenne_interior_iff_weight"),
                H("mersenne interior iff weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unconditional exact actual reachability iff Hamming weight is one below full width in the entire strict interior."))),
                DescribeRole.Theorem)
        )));
}
