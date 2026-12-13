using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier.Asymptotics.Torus;

internal sealed class TorusFrequencyConvergenceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weak convergence of torus sampling laws and phase bins.",
        H("From Fourier coefficients to phase frequencies"),
        Blocks(
            Describe.Lean(DescribeId.Create("torus-weak-convergence-from-fourier"),
                DeclarationHandle.Create(Owner + ".tendsto_of_fourier"),
                H("Vanishing frequencies give the Haar limit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "A family of probability measures on a finite-dimensional unit torus "
                    + "converges weakly to Haar probability when every nonconstant character "
                    + "integral tends to zero. Trigonometric polynomials are dense in continuous "
                    + "observables. Integrals against probability measures have operator norm at most one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("torus-eighth-arc-floor-label"),
                DeclarationHandle.Create(Owner + ".eighthArc_iff_floor"),
                H("The half-open arcs implement the floor label"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The image of the half-open interval from b/8 through (b+1)/8 "
                    + "contains exactly the phases with integer label floor(8 fract(x)) equal to b."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("torus-eighth-rectangles-limit"),
                DeclarationHandle.Create(Owner + ".tendsto_pairedArc"),
                H("Joint eighth-circle bin frequencies"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The two-coordinate rectangles have Haar mass 1/64. Their boundaries "
                    + "have Haar measure zero, so weak convergence implies convergence of the bin masses."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("torus-eighth-marginal-limit"),
                DeclarationHandle.Create(Owner + ".tendsto_firstArc"),
                H("First-clock marginal frequencies"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Measuring only the first coordinate gives the eight marginal frequencies 1/8."))),
                DescribeRole.Theorem))));
}
