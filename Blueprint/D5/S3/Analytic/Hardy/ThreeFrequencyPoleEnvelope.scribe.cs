using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Hardy;

internal sealed class ThreeFrequencyPoleEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Hardy/ThreeFrequencyPoleEnvelope.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many calibrated poles can match three logarithmic phase slopes?",
        H("Three-frequency bounds for constrained all-pass poles"),
        Blocks(
            Node("pole", "Pole", "Allowed resonances",
                "Each factor carries a pole at −t+ip with t≥0 and p>0. A list counts poles with multiplicity. The reference frequency is one. A physical application needs independent calibration of these pole positions, total pole count and any direct delay. The ordinary finite Blaschke factorization supplies the analytic background.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/AnalyticClosure/garnett2007boundedanalytic"))),
            Node("delay", "delay", "Single-factor phase slope",
                "For positive frequency x, differentiating the phase of (x+t+ip)/(x+t−ip) gives the negative log-frequency slope 2px/((x+t)²+p²). The Lean input is this real rational observable. The complex factor interpretation is the written logarithmic derivative.",
                DescribeRole.Definition),
            Node("reading", "reading", "Three readings of one pole list",
                "Sum the same individual slopes at 4/5, 1 and 5/4. Independent poles at the same position contribute with multiplicity.",
                DescribeRole.Definition),
            Node("envelope", "envelope", "Envelope for the outer average",
                "Let a be the central reading per pole. The outer mean per pole is at most f(a)=(41/40)a/(1+81a²/1600). Normalize the single pole by D=(1+t)²+p², b=2t/D and m=(1−t²−p²)/D. Then m²=1−a²−2b. The single-pole rational gap is nonnegative because b≥0. Summing the tangent majorant at the actual central mean yields the bound. Four pairs of axial inverse-radius poles can attain it with identical readings at the two outer frequencies.",
                DescribeRole.Definition),
            Node("fits", "Fits", "Absolute three-reading accuracy",
                "A list fits within e when each of its three readings individually lies within e of six. The measurement units are radians per unit natural logarithm of frequency. An experiment must independently bound systematic and sampling errors on all three readings.",
                DescribeRole.Definition),
            Node("sharp", "sharp", "Attainable envelope and exact minimum pole counts",
                "Every finite list obeys the upper envelope at its central reading. Every positive central mean through one is attainable with equal outer readings and any positive even pole count by pairing p=(1+√(1−a²))/a with 1/p on the imaginary axis. The least count achieving (6,6,6) is nine. Eight axial poles plus a unit-radius ninth pole with central reading z give central total six for pair mean (6−z)/8. The two equal outer totals cross six for z between 1/2 and 3/4. For at most eight poles the least uniform error e lies in [0.01044,0.01045] and satisfies 8f((6+e)/8)=6−e. The proof constructs a simultaneous three-frequency optimizer and bounds every competing list. Repeated poles are allowed. The written sensitivity check for positive real-part poles is given in the experimental companion. This classification concerns finite scalar pole products and calibrated logarithmic group delays.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string text, DescribeRole role,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);
}
