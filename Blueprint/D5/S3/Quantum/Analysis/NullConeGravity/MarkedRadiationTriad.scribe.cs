using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class MarkedRadiationTriadDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized marked radiation trace and momentum row gives an explicit ordered collinear cubic symbol.",
        H("The ordered marked radiation triad"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("marked-radiation-triad"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/MarkedRadiationTriad.marked_radiation_triad"),
                H("The trace-row coefficient and its signed Fourier symbol"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The polynomial is the denominator-cleared coefficient of the cubic row in the fixed linear curvature coordinates. The signed input multipliers are the two daughter multipliers and the negative of their sum. The raw coefficient retains the second trace term, its derivative, and both momentum terms.")),
                    Paragraph(Text("The ordered coefficient is one half of the signed coefficient obtained by polarizing three labeled amplitudes. The labels remain independent at repeated daughter momenta. Expanding the six labeled products cancels dilation degrees seven and six, leaving degrees five through two. The multiplier can be specialized to the imaginary unit times the sound speed.")),
                    Paragraph(Text("The statement concerns the finite polynomial symbol. The chart construction, interval evolution, and operator domain require separate dynamical analysis."))),
                DescribeRole.Theorem)
        ), []));
}
