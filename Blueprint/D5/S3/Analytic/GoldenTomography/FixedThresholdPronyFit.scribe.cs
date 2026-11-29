using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class FixedThresholdPronyFitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can the total residue and a fixed threshold determine the scalar pole count?",
        H("A mass-preserving fit to a threshold crossing"),
        Blocks(Describe.Lean(DescribeId.Create("fixed-threshold-prony-fit"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/FixedThresholdPronyFit.fixed_threshold_prony_fit"),
            H("The signed error of a mass-preserving one-pole fit"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("At a crossing frequency x above the poles, divide each residue by "
                    + "its distance from x. The sum of the new weights is the threshold. Their "
                    + "weighted mean pole gives a one-pole fit with the original total residue.")),
                Paragraph(Text("At each exterior probe z, both responses reach the threshold "
                    + "exactly when z is at or below x. Subtracting the two numerical readings "
                    + "gives x minus z times the weighted squared-deviation transform divided by "
                    + "the squared distance from z to the mean pole. The proof cancels the linear "
                    + "term using the centered weighted sum.")),
                Paragraph(Text("The exact Hankel rank and recurrence-window results in the "
                    + "neighboring modules use numerical moments. The fixed-threshold sweep "
                    + "in Omega Unification, Chapter 14, retains the crossing alone."))),
            DescribeRole.Theorem)),
        []));
}
