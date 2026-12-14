using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier.Asymptotics.Torus;

internal sealed class TorusFrequencyConvergenceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence";

    private static readonly LibraryNoteRef LevyCriterion =
        LibraryNoteRef.Create("D5/L/Fourier/sobothnik2020schrodinger");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weak convergence of torus sampling laws and phase bins.",
        H("From Fourier coefficients to phase frequencies"),
        Blocks(
            Describe.Lean(DescribeId.Create("torus-weak-convergence-from-fourier"),
                DeclarationHandle.Create(Owner + ".tendsto_iff_fourier"),
                H("The Fourier criterion for the Haar limit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LevyCriterion), Blocks(Paragraph(Text(
                    "A family of probability measures on a finite-dimensional unit torus "
                    + "converges weakly to Haar probability exactly when every nonconstant character "
                    + "integral tends to zero. Trigonometric polynomials are dense in continuous "
                    + "observables. The probability integrals are uniformly bounded. Weak convergence tests the continuous characters directly. "
                    + "The source states the sequence criterion for compact abelian groups. "
                    + "The Lean proof gives its finite-torus form along arbitrary filters. "
                    + "The [book's phase calibration]"
                    + "(https://github.com/the-omega-institute/trureturing-books/blob/"
                    + "8d58c18025a3d00244cc01287ca124d46f75f2d6/books/omega-unification/en/"
                    + "appendix-g-octant-path-clock-readouts.md#L324-L339) uses these limits."))),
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
                    "If the first-coordinate probability laws converge weakly to circle Haar, the first coordinate has limiting bin mass 1/8 in each half-open arc."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("torus-floor-label-laws"),
                DeclarationHandle.Create(Owner + ".tendsto_floor_label_laws"),
                H("Limits for floor labels on real phase samples"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Project the real phase law modulo one. Suppose each nonconstant Fourier mode of the projected laws has integral limit zero. "
                    + "The floor labels of the two coordinates tend to the uniform law on 64 bins. "
                    + "Reading the first label twice gives limiting probability 1/8 on each diagonal pair and zero on every off-diagonal pair. "
                    + "See the [author's phase-calibration argument]"
                    + "(https://github.com/the-omega-institute/trureturing-books/"
                    + "issues/6142#issuecomment-7437976266)."))),
                DescribeRole.Theorem))));
}
