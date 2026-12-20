using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellRelativeMinusCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The frozen comoving pinch and normalized square give a row-dependent cap and an exact finite chart fold.",
        H("Relative-minus caps and the finite Pell chart fold"),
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
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-side-pair-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap.ordered_side_pair_bound"),
                H("Opposite side rows preserve the correlation of the pinched chart coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use one rational retention 0 < c < 1 for Book rows 1 and 2 in that order. "
                    + "Their Lean indices are 0 and 1. Write e = (1 − c)/(1 + c), "
                    + "P = (e + M)/(1 + eM), and L = (e − M)/(1 − eM). "
                    + "The first pinched minus coordinates are A and B. If L ≤ 0, set m = P. "
                    + "If L > 0, set m = max(A, B). The theorem identifies the two actual "
                    + "matrix steps and bounds the final relative-minus magnitude by "
                    + "the product of the Möbius images of m² and −mL."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-side-pair-threshold-is-lub"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap.ordered_side_pair_threshold_isLUB"),
                H("The native parameter interval has a sharp ordered side-pair cap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At the fixed-strength Pell threshold, take 46767/453233 ≤ e ≤ 3743/36257 "
                    + "and M = 137/10000. The real least upper bound over admissible rational "
                    + "coefficient tuples is the product of the Möbius images of P² and −PL. "
                    + "The proof constructs actual rational coefficient tuples that approach it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-chart-fold"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap.chart_foldl"),
                H("Taking the chart commutes with the chronological coefficient fold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take any finite list of comoving rows in Fin 3 at one rational retention c > 0. "
                    + "The coefficient induction starts with w, x, a, b > 0 and z ≥ 0. "
                    + "In particular w + z and a + b are positive, and every row preserves the hypotheses. "
                    + "Taking the chart after the coefficient fold gives the same four coordinates as folding "
                    + "the chart updates from the initial chart. "
                    + "At c = 9/10 the fixed seed has h = 0. Lean rows 0 and 1, applied individually, "
                    + "give h = 1/361 and h = −1/361, respectively."))),
                DescribeRole.Theorem))));
}
