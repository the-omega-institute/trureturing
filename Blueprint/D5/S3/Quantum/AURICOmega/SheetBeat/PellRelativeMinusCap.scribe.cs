using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellRelativeMinusCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The frozen comoving pinch and normalized square give an exact coefficient update with a row-dependent cap.",
        H("The relative-minus cap for one Pell pinch and square"),
        Blocks(Describe.Lean(
            DescribeId.Create("frame-dephase-normalized-square-relative-minus-cap"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap.frameDephase_normalizedSquare_relativeMinusCap"),
            H("The matrix update preserves the positive chart with a row-dependent cap"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "For rational retention 0 < c ≤ 1 and input cap M < 1, the hypotheses give positive plus coordinates, "
                + "0 ≤ t ≤ M and |h| ≤ M, where t = (w − z)/(w + z) and h = (a − b)/(a + b). "
                + "The theorem assumes w > 0 and z ≥ 0 to control the chart denominators through the pinch. "
                + "The actual normalized square is represented by the updated coefficients, and the same coefficients "
                + "satisfy the positive-chart cap. For e = (1 − c)/(1 + c), the cap is ((e + M)/(1 + eM))² "
                + "on Book rows 1 and 2 and M² on Book row 3. Lean indexes the rows from zero. "
                + "Appendix J.5 uses the frozen transport theorem to identify the comoving row before applying this update."))),
            DescribeRole.Theorem))));
}
