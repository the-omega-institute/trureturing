using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanPrescribedUpperBlockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite Nyman grids below a prescribed upper block",
        H("A fixed upper block and free lower nodes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prescribed-upper-block-singularity"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock.prescribed_upper_block"),
                H("The sharp infimum and singularity criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a lie strictly between zero and one, and fix a finite set B of depths "
                        + "strictly above a and at most one. Choose k positive, with |B| + k even. "
                        + "Admissible lower sets T consist of k distinct points between zero and a. "
                        + "Write D(T) for the coefficient of degree |B| + k of the interpolant of "
                        + "the Nyman kernel H on B ∪ {a} ∪ T.")),
                    Paragraph(Text(
                        "Let P be the interpolant of H on B and Q the monic node polynomial of B. "
                        + "Write g = (H − P)/Q near a and C = g⁽ᵏ⁾(a)/k!. Then C < D(T) for every "
                        + "admissible T, and for each ε > 0 an admissible T attains D(T) < C + ε. "
                        + "There exists an admissible T with D(T) = 0 exactly when C < 0.")),
                    Paragraph(Text(
                        "The full interpolant is P plus Q times the interpolant of g on {a} ∪ T. "
                        + "Monicity reduces its top coefficient to the corresponding coefficient "
                        + "on the lower cluster. The same factorization on one additional local "
                        + "node transfers the odd coefficient bound to g⁽ᵏ⁺¹⁾/(k+1)!, by coalescence "
                        + "and the coefficient mean-value theorem. The k-th derivative is therefore "
                        + "strictly decreasing up to a.")),
                    Paragraph(Text(
                        "The mean-value theorem bounds D(T) below by C. Increasing the first "
                        + "node without passing the second strictly lowers D(T), making the bound "
                        + "strict. Moving all lower nodes sufficiently close to a gives the "
                        + "sharp infimum. A negative trial coefficient gives a zero by the "
                        + "fixed-tail criterion applied to that trial's remaining nodes. All "
                        + "differentiation occurs below depth one, so B may include depth one."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/Interpolation/UniformCoefficientBudget")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/TranslatedSamplingCoefficient"))
        ]));
}
