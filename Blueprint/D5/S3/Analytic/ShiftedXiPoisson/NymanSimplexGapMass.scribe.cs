using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanSimplexGapMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact defect mass for arbitrary real gaps",
        H("The simplex integral for the finite-gap mass"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mass-eq-simplex-integral"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexGapMass.mass_eq_simplex_integral"),
                H("The confluent simplex formula"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "For n + 1 real gaps p, integrate the n-th derivative of the clamped "
                        + "power with exponent n + 1/2 at the barycentric average of the squared "
                        + "gaps. The simplex uses coordinate volume of total mass 1/n!. The "
                        + "derivative equals 2Γ(n + 3/2)/√π times the square root of the nonnegative "
                        + "argument, including at zero.")),
                    Paragraph(Text(
                        "The rational product is the Laplace transform of a weighted sum of "
                        + "independent rate-one exponentials. The half-line integral of the "
                        + "Laplace deficit gives its square-root moment. Radial factorization "
                        + "separates the Gamma moment from the simplex average. The cancellation "
                        + "of the factorial in these two factors gives the stated volume convention.")),
                    Paragraph(Text(
                        "The formula applies to the zero-depth mass for any fixed finite "
                        + "family. Coincident squared gaps and any number of zero gaps are allowed."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Quantum/Measurement/ConditionalSubentropyGuessingBound"))
        ]));
}
