using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanEndpointSingularDesignDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSingularDesign";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every odd finite Nyman sampling size at least three has a singular design with deepest node one.",
        H("Singular right endpoints for odd Nyman sampling sizes"),
        Blocks(Describe.Lean(
            DescribeId.Create("nyman-singular-right-endpoint-exists"),
            DeclarationHandle.Create(Module + ".singular_right_endpoint_exists"),
            H("A singular right endpoint exists at every odd size"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
            Blocks(
                Paragraph(Text(
                    "For each odd M at least three, there are M strictly increasing positive depths "
                    + "with last depth one. The coefficient of degree M minus one in the Lagrange "
                    + "interpolant of H(r) = (1 + √(1 − r))²/r² at these depths is zero.")),
                Paragraph(Text(
                    "Start with a singular interior grid and translate it until its last depth is one. "
                    + "Strict decrease makes the coefficient negative there. Keep the tail fixed and vary "
                    + "the first depth t down toward zero. The gaps in the barycentric denominators stay "
                    + "nonzero, so t² times the coefficient extends continuously to t = 0. The first "
                    + "summand at zero is four divided by the product of the negatives of the fixed "
                    + "depths. This quantity is positive because M minus one is even. All other "
                    + "summands vanish there. The intermediate value theorem gives a zero at a "
                    + "positive first depth while the last depth stays one.")),
                Paragraph(Text(
                    "Subtracting the first depth gives a fixed-offset grid whose admissible right "
                    + "endpoint is singular. Thus the conditions of the separate inverse square-root "
                    + "law are attained at every odd size. The witness depends on the finite size "
                    + "and gives existence of a sampling design."))),
            DescribeRole.Theorem)),
        []));
}
