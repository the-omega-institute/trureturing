using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class MarkedAcousticCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The scalar chart in the marked log-volume clock preserves the canonical form and gives the comoving-curvature oscillator.",
        H("The marked acoustic chart to comoving curvature"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("marked-acoustic-curvature"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/MarkedAcousticCurvature.marked_acoustic_curvature"),
                H("Preservation of the canonical form and oscillator transport"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The input pair is a real oscillator in conformal time. The conformal Friedmann law sets the expansion derivative to minus a fixed coefficient times the expansion squared. That coefficient exceeds one half, and the fixed reference sound frequency squared is positive. A scale and two momentum coefficients define the new position and momentum.")),
                    Paragraph(Text("The denominator relating the two oscillator charts makes the map preserve the real canonical form. Differentiation includes the expansion dependence of both rows. The first row gives the transformed momentum, and the second row gives the curvature frequency, including the change in its expansion term.")),
                    Paragraph(Text("For the flat single-barotrope comparison, the curvature oscillator agrees with the normalization in Garriga and Mukhanov, Perturbations in k-inflation, equations 25–28. The marked chart also requires the independently derived fluid-orthogonal slicing relation. The result here concerns one oscillator and its local derivatives."))),
                DescribeRole.Theorem)
        ), []));
}
