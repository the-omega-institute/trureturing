using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class CenteredMasslessCflDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict-CFL massless shell triples for a centered finite-difference equation.",
        H("Massless three-wave compatibility under a strict step-size bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("strict-centered-massless-triad"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/CenteredMasslessCFL.strict_massless_centered_triad"),
                H("One centered covector in every massless triad vanishes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take two real temporal angles and two three-component spatial angles. Give the spatial coordinates positive weights whose sum is strictly below one. Suppose each of the two input modes and their sum obeys the same centered massless dispersion equation. At least one of these three modes has vanishing sine in every temporal and spatial component.")),
                    Paragraph(Text("The shell equations equate the temporal phase Gram quadratic form with a weighted sum of the spatial phase forms and one positive constant-coordinate term. An explicit dependence of the three doubled temporal phases makes this sum zero. Its coefficient sum is four times the product of the three temporal sines. Positivity of the weights then makes every spatial sine of the selected zero-temporal mode vanish."))),
                DescribeRole.Theorem)
        ), []));
}
