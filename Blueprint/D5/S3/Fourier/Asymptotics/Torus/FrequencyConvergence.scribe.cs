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
                    + "observables. Integrals against probability measures have operator norm at most one. "
                    + "This is the classical Weyl argument used in the [book's phase calibration]"
                    + "(https://github.com/the-omega-institute/trureturing-books/blob/"
                    + "8d58c18025a3d00244cc01287ca124d46f75f2d6/books/omega-unification/en/"
                    + "appendix-g-octant-path-clock-readouts.md#L324-L339)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("torus-eighth-arc-floor-label"),
                DeclarationHandle.Create(Owner + ".eighthArc_iff_floor"),
                H("The half-open arcs implement the floor label"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The image of the half-open interval [b/8, (b+1)/8) "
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
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("torus-floor-label-laws"),
                DeclarationHandle.Create(Owner + ".tendsto_floor_label_laws"),
                H("Limits for floor labels on real phase samples"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Project a law of real phases modulo one and apply the Weyl criterion. "
                    + "The floor labels of the two coordinates tend to the uniform law on 64 bins. "
                    + "Reading the first label twice gives probability 1/8 on each of the eight diagonal pairs. "
                    + "See the [author's phase-calibration argument]"
                    + "(https://github.com/the-omega-institute/trureturing-books/"
                    + "issues/6142#issuecomment-7437976266)."))),
                DescribeRole.Theorem))));
}
