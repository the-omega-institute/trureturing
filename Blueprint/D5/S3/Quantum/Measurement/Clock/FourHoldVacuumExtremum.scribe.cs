using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Clock;

internal sealed class FourHoldVacuumExtremumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What phase difference must a resolved vacuum source leave after four holds of geometric loss?",
        H("A sharp four-hold vacuum phase bound"),
        Blocks(
            Node("spectrum", "Spectrum", "Resolved positive-frequency modes",
                "A finite nonnegative spectrum records the relative mode weights seen by one common loss and phase coupling. The half-angle coordinate r=cot(u/2) runs over r≥0 for u=ωΔ in (0,π]. Normalize by the measured mass C₀>0. Each line then has cosine t=(r²−1)/(1+r²) and sine 2r/(1+r²). Frequency-dependent changes of the relative coupling sign would change the cross-phase record.",
                DescribeRole.Definition),
            Node("constraints", "Geometric", "Three measured cosine moments",
                "Loss Lₖ=−log Vₖ linear in k=0,…,4 gives zero real curvature moments at lags 1, 2 and 3. The cosine double- and triple-angle identities turn this into normalized expectations of t, t² and t³ equal to 0, 1/2 and 0.",
                DescribeRole.Definition),
            Node("phase", "imbalance", "Measured conditional phase",
                "For a vacuum line, the difference of the first two sine moments is sin u−sin(2u)=(1−2t) sin u. Its normalized spectral average is Im(C₁−C₂)/C₀, where Im Cₖ is one half the centered second difference of the unwrapped conditional phase. A direct phase linear in hold time cancels. Realizing a normalized weight w at an angle u>0 uses raw vacuum weight proportional to w/(1−cos u).",
                DescribeRole.Definition),
            Node("optimizer", "optimizer", "Three positive line weights",
                "Let p be the root in [4,4.1] of p³−p²−9p−15=0, s=√(p²+2p+5), and let a<b be the roots of r²−sr+p=0. The optimal half-angle coordinates are 0,a,b. Their cosine values are approximately −1, −0.111369251 and 0.908918178. The corresponding normalized weights are approximately 0.235081628, 0.451016618 and 0.313901754. Quadratic interpolation gives these from the first two moments, and the cubic equation makes the third moment match.",
                DescribeRole.Definition),
            Node("result", "sharp", "Least discrepancy and all equality cases",
                "The minimum is approximately 0.4409988995. Equality holds precisely when every function of the half-angle coordinate has the same expectation as in the displayed three-frequency spectrum. Splitting a line into repeated modes preserves its aggregated weight. For the lower bound use a cubic minorant P of (1−2t) sin u. Multiplying the gap by (1+r²)³ gives r(r²−sr+p)²(cr+h), with h=6/p² and c=(h+2)/(2s). Matching odd coefficients determines this certificate. Its even coefficients determine P, whose mean is fixed by the measured moments. Positivity forces every active optimal line onto a contact root. The proof covers arbitrary finite vacuum spectra on the calibrated half-band. For a common positive Gibbs inverse temperature the written pointwise inequality g(t)f(t)≥g(1/2)f(t), with g(t)=tanh(βℏ arccos(t)/(2Δ)), gives a scaled lower bound. The verified sharpness concerns vacuum. The pointwise certificate also integrates against Borel probability measures on the band as a written extension.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005momentbounds"))))));

    private static DocumentBlock Node(string id, string name, string title, string text, DescribeRole role,
        AssessedProvenance? source = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), source ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);
}
