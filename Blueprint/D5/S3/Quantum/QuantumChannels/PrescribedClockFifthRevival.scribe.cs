using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels;

internal sealed class PrescribedClockFifthRevivalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/PrescribedClockFifthRevival.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three complex clock-coherence observations at the boundary force unit fringe visibility at a fifth elapsed-time step.",
        H("A clock revival forced by three prescribed times"),
        Blocks(
            Node("moment", "moment", "Stationary clock moments", "One step of proper time s multiplies each of three energy levels by a unit complex phase u. A level with angular frequency ω has u = exp(−iωs). The kth normalized path coherence μk is the weighted sum of the kth powers of these phases. Its modulus gives the balanced two-path fringe visibility. Zych, Costa, Pikovski and Brukner derive the clock overlap in equations (3)–(5) of arXiv:1105.4531.", DescribeRole.Definition),
            Node("claim", "claim", "Imperfect visibility at the fifth step", "The paths have proper times 0, s and 3s. Let c be the positive value satisfying 5c²=1. Matching scalar pinching up to path phases gives |μ₁|=|μ₂|=c and μ₁μ₂=cμ₃. The last relation retains the triangle phase. The proposed counterexample is a clock with three positive populations summing to one that meets these conditions and has |μ₅| different from one.", DescribeRole.Definition),
            Node("result", "result", "Full fifth-step visibility", "With only three energies the four-time moment matrix is singular. Shift the common energy origin so μ₁=c. The triangle relation then gives μ₂=μ₃=q. The determinant and |q|=c force q=−c. For φ=(1+√5)/2 the nonnegative weighted average of the squared modulus of u³−φu²+φu−1 vanishes, so this cubic vanishes at every occupied phase. Multiplying by u²+φu+1 gives u⁵−1. All normalized phases therefore revive at the fifth step. Undoing the energy shift preserves visibility.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
