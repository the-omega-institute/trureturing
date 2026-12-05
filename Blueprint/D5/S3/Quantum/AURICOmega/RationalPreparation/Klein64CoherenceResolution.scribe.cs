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
                    Paragraph(Text("At r = 1 the map fixes the trace-one matrix output(2,0). Its same-axis block has diagonal 1/8 and off-diagonal 1/4, " +
                        "so it has a negative eigenvalue. With M = H = 8 it violates the ellipse, explaining the PSD hypothesis. " +
                        "The zero input is PSD and gives the zero matrix, whereas every output(X,Z) has trace one. " +
                        "At depth zero a coordinate projector is a trace-one PSD input with clearer 1 and nonuniform diagonal entries within the same sheet.")),
                    Paragraph(Text("At r = −1 in one step, the input at the negative unit tip reaches the positive unit tip. At M = H = 8, " +
                        "the product Hm = −8 would predict X = 0. At m = 0 the reachable set is the vertical segment. " +
                        "At r = 1 the unit tip requires a multiple of 8 to clear. Dropping the clearing premise would admit M = H = 7. " +
                        "Allowing M = 0 or taking H = 7 below a valid M = 8 would also incorrectly predict zero coherence. " +
                        "At the same tip, M = H = 16 gives Hm = 16, so the equality classification requires Hm ≤ 8."))),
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
                        "Thus at H = 24 both outputs (±1/3,0) attain the threshold Hm = 8. " +
                        "At H = 0 rational division in Lean gives 8/0 = 0, and eight divides zero. The left side would require zero " +
                        "to belong to the set of strictly positive clearers, which is impossible. " +
                        "The signed-tip hypothesis fixes X. At H = 16 the center X = 0 is reachable and clears first at 8."))),
                DescribeRole.Theorem))));
}
