using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class CayleyGapSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Cayley valuation and trace-square coordinates",
        H("Exact Cayley valuation and trace-square coordinates"), Blocks(
            Describe.Lean(DescribeId.Create("cayley-gap-valuations"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.normalized_p_step"),
                H("The normalized p-fold step adds exactly one p-power digit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The odd binomial coordinate is p times the input, times a factor congruent to one modulo p. The even coordinate is also congruent to one modulo p. The theorem uses the normalized modular relation and cancels its unit denominator, with the stated restriction at p equal to three."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cayley-gap-coordinate"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.secondCayley_normalized_dvd"),
                H("The second normalized Cayley chart preserves divisibility of differences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The matched modular coordinates have the same difference divisibility at every p-power precision. The cross product factors as the original difference times a unit, so no square-root choice is used."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cayley-gap-trace-square"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.doubled_trace_square"),
                H("The normalized doubled trace is an exact square readout"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The doubled trace is congruent to four times the Cayley coefficient times the square of the second normalized coordinate. The orbit permutation, gap multiplicities, and paired ideal-class construction are separate arithmetic steps."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cayley-gap-three-square-side"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.three_square_side_step"),
                H("The square unit class still has the valuation step at p equal to three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At valuation one, the square unit class makes the remaining odd factor coprime to three. The nonsquare example with coefficient negative three has zero odd part at input one, so the broader statement would be false."))), DescribeRole.Theorem))));
}
