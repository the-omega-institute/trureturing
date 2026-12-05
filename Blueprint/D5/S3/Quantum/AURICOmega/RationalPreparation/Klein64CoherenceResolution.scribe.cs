using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class Klein64CoherenceResolutionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The horizontal coherence of a reachable rational two-sheet output cannot survive below matrix resolution eight.",
        H("Resolution of physical Klein64 coherence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-physical-coherence-resolution"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceResolution.physical_output_resolution"),
                H("Zero coherence and horizontal boundary tips"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a positive iterate n+1 of the channel on a positive semidefinite rational input of trace one. " +
                        "Its effective retention is m = r^(n+1) > 0. Let a positive integer M clear every entry of the output, " +
                        "with M ≤ H and Hm ≤ 8. If Hm < 8, its horizontal coordinate X vanishes. " +
                        "If X is nonzero, Hm = 8, X = ±m and Z = 0. The output is on the closed ellipse, " +
                        "M = H, eight divides H, and H is its least positive matrix clearer. " +
                        "For every natural K, including zero, K clears this same matrix exactly when H divides K.")),
                    Paragraph(Text("The actual cross-sheet entry is X/8. A nonzero integer MX/8 has absolute value at least one. " +
                        "Positive depth and the physical input supply (X/m)²+Z² ≤ 1, and m > 0 gives |X| ≤ m. " +
                        "Thus 8 ≤ M|X| ≤ Mm ≤ Hm ≤ 8 forces the tip and M = H. Its diagonal 1/8 forces H = 8q. " +
                        "At that tip m = 1/q and the signed primitive coordinates give the full clearing law.")),
                    Paragraph(Text("At the unit horizontal tip the least clearer is 8. Allowing M = 0 or a cap H = 7 below a valid M = 8 " +
                        "would incorrectly predict zero coherence. Taking M = H = 16 at retention one shows why the bound Hm ≤ 8 is needed. " +
                        "At zero effective retention the reachable set is a vertical segment. At depth zero the input can be an arbitrary rational density matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-physical-coherence-sharp-tips"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64CoherenceResolution.physical_horizontal_tips_sharp"),
                H("Attainment at both signs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix any positive integer H and choose either X = 8/H or X = −8/H. At retention 8/H, " +
                        "the output (X,0) is reachable in one step from a positive semidefinite input of trace one and has least " +
                        "positive clearing multiplier H if and only if eight divides H.")),
                    Paragraph(Text("Necessity follows from its diagonal entry 1/8. For H = 8q, both tips are in the reachable " +
                        "closed ellipse. Their primitive triples (1,0,q) and (−1,0,q) give the same least height 8q. " +
                        "Thus at H = 24 both outputs (±1/3,0) attain the threshold Hm = 8."))),
                DescribeRole.Theorem))));
}
