using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Clock;

internal sealed class ThreeOuterPhaseEnergyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How different can the two dark Fourier ports be for three classical path phases?",
        H("A sharp bound on dark-port energy imbalance"),
        Blocks(
            Node("phases", "Triple", "Three outer paths",
                "A single realization assigns a complex phase to each labeled outer path. The theorem requires all three magnitudes to be one."),
            Node("mean", "mean", "Bright Fourier amplitude",
                "The coherent mean m is the sum of the three complex phases divided by three."),
            Node("dark", "dark", "Conjugate Fourier ports",
                "The parameters +1 and −1 select the two conjugate characters of the cyclic group of order three. Each transform uses the factor one third, so the squared moduli of all three coefficients sum to one for unit phases."),
            Node("rms", "rms", "Root-mean-square port amplitude",
                "With finite nonnegative shot weights, the square of the reported value is the weighted sum of the port intensities. For probability weights these are ensemble averages. The bound also holds at other total weights."),
            Describe.Lean(DescribeId.Create("sharp"), DeclarationHandle.Create(Module+"sharp"),
                H("Optimal single realization and the finite-ensemble energy test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Quantum/omega2026thermalfourpath")),
                Blocks(
                    Paragraph(Text("For unit phases let s and t be the dark amplitudes. The absolute difference between their magnitudes is at most 1−|m|. Their Fourier cofactor m²−st equals the product of the three phases times the conjugate of m. Its magnitude and Parseval give the bound.")),
                    Paragraph(Text("Every radius x between zero and one is attained. Use the phases 1, c+id and c−id with c=(3x−1)/2 and d=√(1−c²). Their bright amplitude is x, and the two real dark amplitudes have opposite weak signs.")),
                    Paragraph(Text("Let U and V be the weighted dark intensities and A the weighted squared mismatch between the mean and a fourth unit reference phase. The reverse triangle inequality in the weighted Euclidean space gives |√U−√V|≤√A. The four phases can be correlated within a shot. A single shot from the attaining family with reference one gives equality.")),
                    Paragraph(Text("The four-path thermal experiment uses this as a necessary test for any classical ensemble. Its written cyclically symmetric endpoint construction also proves sufficiency under calibration of the reference phase. That reconstruction and the oscillator dynamics belong to the experiment."))), DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module+declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(body))), DescribeRole.Definition);
}
