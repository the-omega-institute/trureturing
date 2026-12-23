using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFourthGapLatticeCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed first cutoff coefficient of the zero-spectrum four-rate lattice sum.",
        H("First cutoff correction of the fourth-gap lattice"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fourth-gap-lattice-first-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection.fourthGap_lattice_first_correction"),
                H("Signed coefficient with a bound in the scaled gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/guilleminsternberg2007riemann")),
                Blocks(
                    Paragraph(Text(
                        "Fix real face exponents α, β and γ. Put A equal to "
                        + "the coordinate integral of the exponential on the unit triangle, "
                        + "so A is half the triangular probability average. Let L(a,b) be "
                        + "the unit-segment integral of exp(at+b(1−t)). Put S = L(α,β) "
                        + "+ L(β,γ) + L(γ,α) and D = L(α,β) + γA.")),
                    Paragraph(Text(
                        "For k ≥ 1 and 0 ≤ r < 1, the weighted zero-spectrum lattice sum "
                        + "is (1−r) times the order-k homogeneous sum divided by k². "
                        + "It differs from A + (S/2 − rD/(1−r))/k by at most C/[k²(1−r)²], "
                        + "with one nonnegative C for the fixed exponents. For zero face "
                        + "exponents, the coefficient is 3/2 − r/(1−r).")),
                    Paragraph(Text(
                        "For fourth count j the triangular mesh has side 1−j/k. "
                        + "Two applications of Mathlib's trapezoidal error bound give "
                        + "the three edge integrals of that slice in lattice coordinates with half weight. "
                        + "Their unit-triangle values give S/2 and the difference enters the remainder. "
                        + "The derivative at side length one of the exponential integral over the triangle is D. "
                        + "Summing its linear shift using the first moment of the geometric weights gives "
                        + "−rD/(1−r). Keeping the factor 1−r in the second moment controls the slice "
                        + "errors and the omitted tail. The result covers coincident exponents and r = 0.")),
                    Paragraph(Text(
                        "At fixed r, the continuous tetrahedral comparison contributes "
                        + "−D/(1−r) at order 1/k in the same normalization. "
                        + "The weighted lattice sum minus the continuum has correction (S/2 + D)/k with the same gap-dependent error order. "
                        + "The spectral, fixed-tail and depth corrections of the integrated "
                        + "mass require their own estimates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth"))
        ]));
}
