using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class CubeEdgePhaseRatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What can the twelve edges of a cube determine about the decay of a body diagonal?",
        H("Independent phase noise on the twelve cube edges"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cube-edge-phase-rate-projection"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/CubeEdgePhaseRates.edge_power_iff"),
                H("The exact interval for the nonedge rate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take arbitrary real directional rates a, b, c and a proposed common nonedge rate r. For each direction take a pair of nonnegative powers, common first and differential second. Their total over all three directions must equal r. Each edge rate equals r minus its own common power plus its own differential power. Such powers exist exactly when the three edge rates satisfy the triangle inequalities and r lies between max(S/4, S/2 − min(a,b,c)) and S/2 inclusive, where S is their sum.")),
                    Paragraph(Text("Each pair needs at least the absolute difference between r and its edge rate. Expanding the eight possible signs shows that these three costs fit into r exactly under the stated conditions. Give the second and third pairs their minimum costs. Assign the balance to the first pair and split each budget using its prescribed signed difference. This realizes both endpoints even when they coincide.")),
                    Paragraph(Text("For the physical interpretation use independent real diagonal jumps, each supported on one cube edge. Absorb the normalization so the decay rate for a pair of vertices is the sum of squared amplitude differences. A class mean averages four unordered pairs. A jump with endpoint amplitudes A and B contributes (A²+B²)/4 to every nonedge class and (A−B)²/4 in its own direction. Its two powers are (A+B)²/8 and (A−B)²/8. Conversely distribute each power equally over the four parallel edges using equal or opposite endpoint amplitudes. This reduction uses mean rates and does not require homogeneous edges. The interval determines neither a time unit nor microscopic jump operators."))),
                DescribeRole.Theorem)
        ), []));
}
