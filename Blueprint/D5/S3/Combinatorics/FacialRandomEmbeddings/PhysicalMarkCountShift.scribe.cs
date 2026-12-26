using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class PhysicalMarkCountShiftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical mark count transport", H("Physical mark count transport"), Blocks(
            Describe.Lean(DescribeId.Create("count-mass-factorial"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.countMass_factorial"),
                H("Existing physical histogram count in factorial form"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing exact physical count-mass factorial lemma is exposed without changing its statement or proof, so the reversed high-excess inventory can consume the same physical weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-count-shift"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.double_count_shift"),
                H("Existing physical two-one-mark count transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing count transport proof is unchanged. Its reverse-deficit interpretation supplies the mixed deficit-three and deficit-five moment of the high-excess histogram."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-double-mark-moment"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_double_mark_moment"),
                H("Exact double-mark count shift in the fixed-excess inventory"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Replacing two excess-one marks by one excess-two and one zero mark gives an exact rational transport identity. Summing over the literal inventory count classes yields the expectation of the excess-two count as 7/2 times the indicated one-mark falling-product moment divided by the shifted zero count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-quintuple-mark-moment"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_quintuple_mark_moment"),
                H("Exact quintuple-mark count shift in the fixed-excess inventory"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Replacing five excess-one marks by one excess-five and four zero marks transports the physical count weight by the exact factor (7/4)^4. The finite expectation identity includes zero contributions at the histogram boundary."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-missing-ratio-correction"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift.actual_missing_ratio_correction"),
                H("Exact physical missing-site coefficient correction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a through carrier of size s+1 and fixed excess at most s, the exact distinguished-site zero-mark ratio 14 Z_s/Z_(s+1) is resolved by the two physical transport moments. Normalization and changing the carrier size use the protected inventory expansion and multinomial coefficient step. The growing-carrier asymptotic window and numerical remainder bounds remain separate written mathematics."))), DescribeRole.Theorem))));
}
