using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class GroverBandMinimaxDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/GroverBandMinimax";
    private static readonly LibraryNoteRef AmplitudeAmplification =
        LibraryNoteRef.Create("D5/L/Computability/brassardhoyermoscatapp2002amplification");
    private static readonly LibraryNoteRef Boyer =
        LibraryNoteRef.Create("D5/L/Computability/boyerbrassardhoyertapp1998grover");
    private static readonly LibraryNoteRef Diao =
        LibraryNoteRef.Create("D5/L/Computability/diao2010groverexactness");
    private static readonly LibraryNoteRef Zhu =
        LibraryNoteRef.Create("D5/L/Computability/zhuwangyanwei2021robustgrover");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact worst-case success and rational schedule selection for a fixed Grover iteration count.",
        H("Fixed-count Grover rotation on an angle band"),
        Blocks(
            Paragraph(Text("Chapter 15.1 chooses a single natural iteration count n for every real angle in the closed band centered at theta0 with half-width h. The band has positive half-width and lies strictly between zero and pi/2. The phase multiplier d is 2n+1.")),
            Paragraph(Text("For the chapter's source operators U=CJ and good projection P, uniform_operator_rotation in CoherentUniformAmplification supplies the good coefficient sin(d theta) at theta=arcsin(sqrt(p)), where p is the scalar success Gram coefficient of PU. The good projection fixes W and annihilates B. Since W is an isometry, the success Gram after n iterations has scalar coefficient sin(d theta)^2. Boyer et al. give this pointwise law in Section 3 and study randomized counts in Section 4. Diao studies exactness at a known rational marked fraction. Zhu et al. choose matching phases for Grover–Long search under marked-fraction uncertainty.")),
            Describe.Lean(
                DescribeId.Create("attained-band-minimum"),
                DeclarationHandle.Create(Module + ".attained_band_minimum"),
                H("The clipped radius and an attaining angle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(AmplitudeAmplification, Boyer, Diao, Zhu),
                Blocks(Paragraph(Text("For any positive natural d and any nonnegative half-width, round d theta0 / pi - 1/2 to select the nearest peak a of the form pi/2 + k pi. Its angular distance from d theta0 is delta. Every angle in the band has success at least cos(min(pi/2, delta + d h))^2. The witness moves from theta0 away from a, to the right if d theta0 is at or above a. Its displacement has magnitude min(h, (pi/2 - delta)/d). This gives the farther endpoint whenever the enlarged radius is at most pi/2 and the outward adjacent zero whenever the enlarged radius is at least pi/2. The choices coincide at the clipping seam."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rational-deviation"),
                DeclarationHandle.Create(Module + ".rational_deviation"),
                H("Least absolute residues give the peak deviations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At theta0=p pi/(2q) with p odd and q positive, write d=q-2m with 2m at most q. The deviation is pi R_m/q, where R_m is the smaller of mp modulo q and q minus that residue. The nominal multiplier q has zero deviation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("optimal-affine-minimizer"),
                DeclarationHandle.Create(Module + ".optimal_iff_affine_minimizer"),
                H("All optimal schedules come from a finite affine comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For odd p and q and an admissible band, every maximizing odd d equals q-2m for some m between zero and M=(q-1)/2. If qh is below pi/2, q strictly beats every larger multiplier. If qh reaches pi/2, each larger multiplier reaches zero and d=1 has a positive guarantee. Over the remaining schedules the exact maximizers minimize R_m - 2qhm/pi. The positive guarantee for d=1 ensures that an optimum has radius strictly below the clip."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("critical-denominator"),
                DeclarationHandle.Create(Module + ".critical_denominator"),
                H("The signed modular inverse gives the critical width"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For odd q at least three and p coprime to q, there is a unique b in [1,M] with bp congruent to 1 or -1 modulo q. For every m between zero and M, m is at most b R_m, with equality exactly when b divides m. The width pi/(2qb) is pi/2 times the minimum absolute difference between p/q and k/m over all integer k and positive denominators m at most M. Rounding bp/q supplies an attaining numerator at denominator b."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("critical-schedule"),
                DeclarationHandle.Create(Module + ".critical_schedule"),
                H("Unique optimum below the threshold and all ties at equality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an admissible band below pi/(2qb), the only maximizer is q. At equality the maximizers are all q-2jb with 0 <= j <= floor(M/b). Above equality q loses. With p=1, b=1 and the critical width is the excluded lower-endpoint boundary. With p=3 and q=5, b=2 and the crossover is pi/20. The sole maximizers below and above are 5 and 1 respectively, and both maximize at the seam."))),
                DescribeRole.Theorem))));
}
