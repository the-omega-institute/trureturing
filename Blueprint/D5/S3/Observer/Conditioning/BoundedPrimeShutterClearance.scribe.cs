using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class BoundedPrimeShutterClearanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which two-shutter separation minimizes the worst amplification of a linear readout error through a bounded spacing horizon?",
        H("An optimal finite-horizon shutter separation"),
        Blocks(
            Paragraph(Text("Let Q be the maximum positive spacing. The paired experiment uses orders q and 2q at every spacing through Q. The two measurements at order n are the projections of a planar coefficient vector onto unit rows separated by 2πnΔ radians, with Δ measured in turns. The error in the two channels and in the coefficient vector is measured in the Euclidean norm.")),
            Describe.Lean(DescribeId.Create("bounded-prime-shutter-clearance"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/BoundedPrimeShutterClearance.bounded_prime_shutter_clearance"),
                H("The first larger odd denominator gives the sharp amplification"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("windowLaw"), Open, F.Id("Q"), Comma, Sp, F.Id("measured"), Open, F.Id("Q"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Write D for the least odd integer strictly larger than Q. The separation 1/(2D) turns maximizes the smallest distance of a tested pair of rows from collinearity. In half-turn units this clearance is 1/D. The tested orders contain every integer from 1 through D−1, so finite Dirichlet approximation bounds every design. At the chosen separation, every tested order has a nonzero residue modulo D and order one attains the bound.")),
                    Paragraph(Text("For an angular separation a the exact squared lower gain is 1−|cos(a)|, including zero at a singular frame. The formal energy inequality has an attaining nonzero coefficient vector for every frame. At the optimal physical design the worst amplification from the readout error to the planar coefficient error is 1/(√2 sin(π/(2D))). The first tested order attains it. This concerns linear reconstruction at a given harmonic and includes the signal amplitude in the reconstructed vector."))),
                DescribeRole.Theorem))));
}
